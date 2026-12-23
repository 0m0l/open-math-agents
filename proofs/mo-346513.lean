import OMAStatements.S_mo_346513

open OMA.S_mo_346513
open scoped Topology NNReal

namespace MO346513Proof

private abbrev M3 : Type := Matrix (Fin 3) (Fin 3) ℂ

/-! ### Part 1: Entrywise matrix calculus, power series, and local holomorphic fundamental matrices -/

private def HasMatDerivAt (A : ℂ → M3) (A' : M3) (z : ℂ) : Prop :=
  ∀ i j : Fin 3, HasDerivAt (fun w => A w i j) (A' i j) z

private def MatDiffOn (A : ℂ → M3) (s : Set ℂ) : Prop :=
  ∀ i j : Fin 3, DifferentiableOn ℂ (fun w => A w i j) s

private noncomputable def matNorm (A : M3) : ℝ :=
  ‖(fun i j => A i j : Fin 3 → Fin 3 → ℂ)‖

private lemma matNorm_nonneg (A : M3) : 0 ≤ matNorm A := norm_nonneg _

private lemma norm_entry_le_matNorm (A : M3) (i j : Fin 3) : ‖A i j‖ ≤ matNorm A :=
  (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm (fun i j => A i j) i)

private lemma matNorm_le_iff {A : M3} {r : ℝ} (hr : 0 ≤ r) :
    matNorm A ≤ r ↔ ∀ i j : Fin 3, ‖A i j‖ ≤ r := by
  simp only [matNorm, pi_norm_le_iff_of_nonneg hr]

private lemma matNorm_one_le : matNorm (1 : M3) ≤ 1 := by
  rw [matNorm_le_iff zero_le_one]
  intro i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

private lemma matNorm_neg (A : M3) : matNorm (-A) = matNorm A := by
  change ‖-(fun i j => A i j : Fin 3 → Fin 3 → ℂ)‖ = _
  exact norm_neg _

private lemma matNorm_smul (c : ℂ) (A : M3) : matNorm (c • A) = ‖c‖ * matNorm A := by
  change ‖c • (fun i j => A i j : Fin 3 → Fin 3 → ℂ)‖ = _
  exact norm_smul c _

private lemma matNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → M3) :
    matNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, matNorm (f k) := by
  rw [matNorm_le_iff (Finset.sum_nonneg fun k _ => matNorm_nonneg (f k))]
  intro i j
  rw [Matrix.sum_apply]
  calc ‖∑ k ∈ s, f k i j‖ ≤ ∑ k ∈ s, ‖f k i j‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ s, matNorm (f k) := Finset.sum_le_sum fun k _ => norm_entry_le_matNorm (f k) i j

private lemma matNorm_mul_le (A B : M3) : matNorm (A * B) ≤ 3 * matNorm A * matNorm B := by
  rw [matNorm_le_iff (by have := matNorm_nonneg A; have := matNorm_nonneg B; positivity)]
  intro i j
  change ‖∑ k : Fin 3, A i k * B k j‖ ≤ 3 * matNorm A * matNorm B
  calc ‖∑ k : Fin 3, A i k * B k j‖
      ≤ ∑ k : Fin 3, ‖A i k * B k j‖ := norm_sum_le _ _
    _ = ∑ k : Fin 3, ‖A i k‖ * ‖B k j‖ := by simp_rw [norm_mul]
    _ ≤ ∑ _k : Fin 3, matNorm A * matNorm B := by
        refine Finset.sum_le_sum fun k _ =>
          mul_le_mul (norm_entry_le_matNorm A i k) (norm_entry_le_matNorm B k j)
            (norm_nonneg _) (matNorm_nonneg A)
    _ = 3 * matNorm A * matNorm B := by simp [mul_assoc]

private lemma mul_eq_one_swap {A B : M3} (h : A * B = 1) : B * A = 1 := by
  have hdet : A.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det h
    simp [Matrix.det_mul, h0] at h1
  have hA : IsUnit A.det := IsUnit.mk0 A.det hdet
  have hB : A⁻¹ = B := by
    rw [← Matrix.mul_one A⁻¹, ← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.one_mul]
  rw [← hB]
  exact Matrix.nonsing_inv_mul A hA

private lemma row0_eq (A : M3) (j : Fin 3) :
    A.transpose.mulVec (Pi.single 0 1) j = A 0 j := by
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]

private lemma hasDerivAt_pow_nat (n : ℕ) (x : ℂ) :
    HasDerivAt (fun t : ℂ => t ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * x ^ n) x := by
  simpa [Nat.add_sub_cancel] using hasDerivAt_pow (n + 1) x

private lemma eqDeriv {f : ℂ → ℂ} {a b x : ℂ}
    (h : HasDerivAt f a x) (hab : a = b) : HasDerivAt f b x := hab ▸ h

private lemma compDeriv {g f : ℂ → ℂ} {g' f' x : ℂ}
    (hg : HasDerivAt g g' (f x)) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => g (f t)) (g' * f') x := hg.comp x hf

private lemma hasDerivAt_cube (x : ℂ) :
    HasDerivAt (fun t : ℂ => t ^ 3) (3 * x ^ 2) x :=
  eqDeriv (hasDerivAt_pow_nat 2 x) (by norm_num)

private lemma hasMatDerivAt_const (A : M3) (z : ℂ) :
    HasMatDerivAt (fun _ => A) 0 z := fun i j => hasDerivAt_const z (A i j)

private lemma hasMatDerivAt_mul {A B : ℂ → M3} {A' B' : M3} {z : ℂ}
    (hA : HasMatDerivAt A A' z) (hB : HasMatDerivAt B B' z) :
    HasMatDerivAt (fun w => A w * B w) (A' * B z + A z * B') z := by
  intro i j
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3)))
    (fun k _ => (hA i k).mul (hB k j))
  simpa [Matrix.mul_apply, Finset.sum_add_distrib] using hsum

private lemma nat_succ_le_two_mul_pow (n : ℕ) : (n + 1 : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    push_cast at ih ⊢
    rcases k with _ | m
    · norm_num
    · push_cast at ih ⊢
      nlinarith

private lemma summable_scalar_series {c : ℕ → ℂ} {K A : ℝ}
    (hK : 0 ≤ K) (hA : 0 < A) (hc : ∀ n, ‖c n‖ ≤ K * A ^ n)
    {z₀ z : ℂ} (hz : z ∈ Metric.ball z₀ (1 / (2 * A))) :
    Summable (fun n : ℕ => ‖(z - z₀) ^ n * c n‖) := by
  have hdist : ‖z - z₀‖ < 1 / (2 * A) := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hmul : ‖z - z₀‖ * A ≤ 1 / 2 := by
    have := mul_lt_mul_of_pos_right hdist hA
    have heq : 1 / (2 * A) * A = 1 / 2 := by field_simp [hA.ne']
    linarith
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left K)
  rw [norm_mul, norm_pow]
  calc ‖z - z₀‖ ^ n * ‖c n‖
      ≤ ‖z - z₀‖ ^ n * (K * A ^ n) := mul_le_mul_of_nonneg_left (hc n) (pow_nonneg (norm_nonneg _) _)
    _ = K * (‖z - z₀‖ * A) ^ n := by rw [mul_pow]; ring
    _ ≤ K * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hA.le) hmul n) hK

private lemma hasDerivAt_scalar_series {c : ℕ → ℂ} {K A : ℝ}
    (hK : 0 ≤ K) (hA : 0 < A) (hc : ∀ n, ‖c n‖ ≤ K * A ^ n)
    {z₀ z : ℂ} (hz : z ∈ Metric.ball z₀ (1 / (2 * A))) :
    HasDerivAt (fun w : ℂ => ∑' n : ℕ, (w - z₀) ^ n * c n)
      (∑' n : ℕ, ((n + 1 : ℂ) * (z - z₀) ^ n) * c (n + 1)) z := by
  let g : ℕ → ℂ → ℂ := fun n w => (w - z₀) ^ n * c n
  let g' : ℕ → ℂ → ℂ := fun n w => ((n : ℂ) * (w - z₀) ^ (n - 1)) * c n
  let u : ℕ → ℝ := fun n => (8 / 3 * K * A) * (3 / 4 : ℝ) ^ n
  have hu : Summable u :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)).mul_left _
  have hg : ∀ n w, w ∈ Metric.ball z₀ (1 / (2 * A)) → HasDerivAt (g n) (g' n w) w := by
    intro n w _
    cases n with
    | zero =>
      simpa [g, g'] using hasDerivAt_const w (c 0)
    | succ m =>
      have h1 : HasDerivAt (fun w : ℂ => (w - z₀) ^ (m + 1))
          (((m + 1 : ℕ) : ℂ) * (w - z₀) ^ m) w := by
        simpa using ((hasDerivAt_id w).sub_const z₀).fun_pow (m + 1)
      simpa [g, g'] using h1.mul_const (c (m + 1))
  have hg' : ∀ n w, w ∈ Metric.ball z₀ (1 / (2 * A)) → ‖g' n w‖ ≤ u n := by
    intro n w hw
    have hdist : ‖w - z₀‖ < 1 / (2 * A) := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hmul : ‖w - z₀‖ * A ≤ 1 / 2 := by
      have := mul_lt_mul_of_pos_right hdist hA
      have heq : 1 / (2 * A) * A = 1 / 2 := by field_simp [hA.ne']
      linarith
    cases n with
    | zero =>
      simp only [g', Nat.cast_zero, zero_mul, norm_zero, u]
      positivity
    | succ m =>
      simp only [g', Nat.add_sub_cancel]
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      have hcm := hc (m + 1)
      calc ((m + 1 : ℕ) : ℝ) * ‖w - z₀‖ ^ m * ‖c (m + 1)‖
          = ((m : ℝ) + 1) * ‖w - z₀‖ ^ m * ‖c (m + 1)‖ := by push_cast; rfl
        _ ≤ ((m : ℝ) + 1) * ‖w - z₀‖ ^ m * (K * A ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left hcm (by positivity)
        _ = (K * A) * (((m : ℝ) + 1) * (‖w - z₀‖ * A) ^ m) := by
            rw [pow_succ, mul_pow]; ring
        _ ≤ (K * A) * ((2 * (3 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ m) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK hA.le)
            exact mul_le_mul (nat_succ_le_two_mul_pow m)
              (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hA.le) hmul m)
              (pow_nonneg (mul_nonneg (norm_nonneg _) hA.le) m) (by positivity)
        _ = (8 / 3 * K * A) * (3 / 4 : ℝ) ^ (m + 1) := by
            have hpow : (3 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = (3 / 4 : ℝ) ^ m := by
              rw [← mul_pow]; norm_num
            rw [pow_succ, mul_assoc (2 : ℝ), hpow]; ring
  have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball z₀ (1 / (2 * A))).isPreconnected hg hg'
    (Metric.mem_ball_self (by positivity))
    ((summable_scalar_series hK hA hc (Metric.mem_ball_self (by positivity))).of_norm) hz
  have hshift : ∑' n : ℕ, g' n z = ∑' n : ℕ, ((n + 1 : ℂ) * (z - z₀) ^ n) * c (n + 1) := by
    have hsum' : Summable (fun n => g' n z) :=
      Summable.of_norm_bounded hu (fun n => hg' n z hz)
    rw [hsum'.tsum_eq_zero_add]
    simp [g']
  simpa [g, hshift] using htsum

private noncomputable def matSeries (c : ℕ → M3) (z₀ z : ℂ) : M3 :=
  Matrix.of fun i j => ∑' n : ℕ, (z - z₀) ^ n * c n i j

private lemma hasMatDerivAt_matSeries {c : ℕ → M3} {K A : ℝ}
    (hK : 0 ≤ K) (hA : 0 < A) (hc : ∀ n, matNorm (c n) ≤ K * A ^ n)
    {z₀ z : ℂ} (hz : z ∈ Metric.ball z₀ (1 / (2 * A))) :
    HasMatDerivAt (matSeries c z₀)
      (Matrix.of fun i j => ∑' n : ℕ, ((n + 1 : ℂ) * (z - z₀) ^ n) * c (n + 1) i j) z := by
  intro i j
  exact hasDerivAt_scalar_series hK hA (fun n => (norm_entry_le_matNorm (c n) i j).trans (hc n)) hz

private lemma cauchy_product_matSeries {M_c F_c : ℕ → M3} {CM CF A : ℝ}
    (hCM : 0 ≤ CM) (hCF : 0 ≤ CF) (hA : 0 < A)
    (hM : ∀ n, matNorm (M_c n) ≤ CM * A ^ n) (hF : ∀ n, matNorm (F_c n) ≤ CF * A ^ n)
    {z₀ z : ℂ} (hz : z ∈ Metric.ball z₀ (1 / (2 * A))) :
    matSeries M_c z₀ z * matSeries F_c z₀ z =
      matSeries (fun n => ∑ k ∈ Finset.range (n + 1), M_c k * F_c (n - k)) z₀ z := by
  ext i j
  simp only [matSeries, Matrix.mul_apply, Matrix.of_apply]
  have hSM : ∀ k : Fin 3, Summable (fun n : ℕ => ‖(z - z₀) ^ n * M_c n i k‖) := fun k =>
    summable_scalar_series hCM hA (fun n => (norm_entry_le_matNorm (M_c n) i k).trans (hM n)) hz
  have hSF : ∀ k : Fin 3, Summable (fun n : ℕ => ‖(z - z₀) ^ n * F_c n k j‖) := fun k =>
    summable_scalar_series hCF hA (fun n => (norm_entry_le_matNorm (F_c n) k j).trans (hF n)) hz
  have hprod : ∀ k : Fin 3,
      (∑' n : ℕ, (z - z₀) ^ n * M_c n i k) * (∑' n : ℕ, (z - z₀) ^ n * F_c n k j) =
        ∑' n : ℕ, ∑ m ∈ Finset.range (n + 1),
          ((z - z₀) ^ m * M_c m i k) * ((z - z₀) ^ (n - m) * F_c (n - m) k j) :=
    fun k => tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hSM k) (hSF k)
  simp_rw [hprod]
  have hsum_k : ∀ k : Fin 3,
      Summable (fun n => ∑ m ∈ Finset.range (n + 1),
        ((z - z₀) ^ m * M_c m i k) * ((z - z₀) ^ (n - m) * F_c (n - m) k j)) := fun k =>
    (summable_norm_sum_mul_range_of_summable_norm (hSM k) (hSF k)).of_norm
  rw [← Summable.tsum_finsetSum (fun k _ => hsum_k k)]
  congr 1; ext n
  simp only [Matrix.sum_apply, Matrix.mul_apply]
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpow : (z - z₀) ^ m * (z - z₀) ^ (n - m) = (z - z₀) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  calc (z - z₀) ^ m * M_c m i k * ((z - z₀) ^ (n - m) * F_c (n - m) k j)
      = ((z - z₀) ^ m * (z - z₀) ^ (n - m)) * (M_c m i k * F_c (n - m) k j) := by ring
    _ = (z - z₀) ^ n * (M_c m i k * F_c (n - m) k j) := by rw [hpow]

private noncomputable def fundCoeff (M_c : ℕ → M3) : ℕ → M3
  | 0 => 1
  | n + 1 => ((n + 1 : ℂ)⁻¹) • ∑ k ∈ Finset.range (n + 1), M_c k * fundCoeff M_c (n - k)

private noncomputable def invFundCoeff (M_c : ℕ → M3) : ℕ → M3
  | 0 => 1
  | n + 1 => -(((n + 1 : ℂ)⁻¹) • ∑ k : Fin (n + 1), invFundCoeff M_c k.1 * M_c (n - k.1))

private lemma norm_fundCoeff_le {M_c : ℕ → M3} {C B : ℝ}
    (hC : 0 ≤ C) (hB : 0 < B) (hM : ∀ n, matNorm (M_c n) ≤ C * B ^ n) :
    ∀ n, matNorm (fundCoeff M_c n) ≤ (3 * C + B) ^ n := by
  set A : ℝ := 3 * C + B
  have hA : 0 < A := by positivity
  have hBA : B / A ≤ 1 := (div_le_one hA).mpr (by linarith)
  intro n
  induction n using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      simp only [fundCoeff, pow_zero]
      exact matNorm_one_le
    | succ k =>
      simp only [fundCoeff, matNorm_smul, norm_inv]
      have hnorm_k : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
        have : ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℂ)) := by push_cast; rfl
        rw [this, Complex.norm_natCast]; push_cast; rfl
      rw [hnorm_k]
      have hsum : matNorm (∑ j ∈ Finset.range (k + 1), M_c j * fundCoeff M_c (k - j)) ≤
          ((k : ℝ) + 1) * (3 * C * A ^ k) := by
        calc matNorm (∑ j ∈ Finset.range (k + 1), M_c j * fundCoeff M_c (k - j))
            ≤ ∑ j ∈ Finset.range (k + 1), matNorm (M_c j * fundCoeff M_c (k - j)) := matNorm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range (k + 1), (3 * C * A ^ k) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hlt : k - j < k + 1 := Nat.lt_succ_of_le (Nat.sub_le k j)
              calc matNorm (M_c j * fundCoeff M_c (k - j))
                  ≤ 3 * matNorm (M_c j) * matNorm (fundCoeff M_c (k - j)) := matNorm_mul_le _ _
                _ ≤ 3 * (C * B ^ j) * A ^ (k - j) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left (hM j) (by norm_num))
                      (ih (k - j) hlt) (matNorm_nonneg _) (by positivity)
                _ = 3 * C * (B / A) ^ j * A ^ k := by
                    have hAp : A ^ j * A ^ (k - j) = A ^ k := by rw [← pow_add, Nat.add_sub_of_le hjk]
                    have hAj : A ^ j ≠ 0 := pow_ne_zero j hA.ne'
                    rw [div_pow, ← hAp]
                    field_simp [hAj]
                _ ≤ 3 * C * 1 * A ^ k := by
                    have hp : (B / A) ^ j ≤ 1 := pow_le_one₀ (by positivity) hBA
                    have : 3 * C * (B / A) ^ j ≤ 3 * C * 1 :=
                      mul_le_mul_of_nonneg_left hp (by positivity)
                    exact mul_le_mul_of_nonneg_right this (pow_nonneg hA.le k)
                _ = 3 * C * A ^ k := by ring
          _ = ((k : ℝ) + 1) * (3 * C * A ^ k) := by simp
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      calc ((k : ℝ) + 1)⁻¹ * matNorm (∑ j ∈ Finset.range (k + 1), M_c j * fundCoeff M_c (k - j))
          ≤ ((k : ℝ) + 1)⁻¹ * (((k : ℝ) + 1) * (3 * C * A ^ k)) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hkpos.le)
        _ = 3 * C * A ^ k := by field_simp [hkpos.ne']
        _ ≤ A * A ^ k := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hA.le k)
        _ = A ^ (k + 1) := by rw [pow_succ']

private lemma norm_invFundCoeff_le {M_c : ℕ → M3} {C B : ℝ}
    (hC : 0 ≤ C) (hB : 0 < B) (hM : ∀ n, matNorm (M_c n) ≤ C * B ^ n) :
    ∀ n, matNorm (invFundCoeff M_c n) ≤ (3 * C + B) ^ n := by
  set A : ℝ := 3 * C + B
  have hA : 0 < A := by positivity
  have hBA : B / A ≤ 1 := (div_le_one hA).mpr (by linarith)
  intro n
  induction n using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      simp only [invFundCoeff, pow_zero]
      exact matNorm_one_le
    | succ k =>
      simp only [invFundCoeff, matNorm_neg, matNorm_smul, norm_inv]
      rw [Fin.sum_univ_eq_sum_range (fun j => invFundCoeff M_c j * M_c (k - j))]
      have hnorm_k : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
        have : ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℂ)) := by push_cast; rfl
        rw [this, Complex.norm_natCast]; push_cast; rfl
      rw [hnorm_k]
      have hsum : matNorm (∑ j ∈ Finset.range (k + 1), invFundCoeff M_c j * M_c (k - j)) ≤
          ((k : ℝ) + 1) * (3 * C * A ^ k) := by
        calc matNorm (∑ j ∈ Finset.range (k + 1), invFundCoeff M_c j * M_c (k - j))
            ≤ ∑ j ∈ Finset.range (k + 1), matNorm (invFundCoeff M_c j * M_c (k - j)) := matNorm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range (k + 1), (3 * C * A ^ k) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hlt : j < k + 1 := Finset.mem_range.mp hj
              calc matNorm (invFundCoeff M_c j * M_c (k - j))
                  ≤ 3 * matNorm (invFundCoeff M_c j) * matNorm (M_c (k - j)) := matNorm_mul_le _ _
                _ ≤ 3 * A ^ j * (C * B ^ (k - j)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left (ih j hlt) (by norm_num))
                      (hM (k - j)) (matNorm_nonneg _) (by positivity)
                _ = 3 * C * (B / A) ^ (k - j) * A ^ k := by
                    have hAp : A ^ j * A ^ (k - j) = A ^ k := by rw [← pow_add, Nat.add_sub_of_le hjk]
                    have hAj : A ^ (k - j) ≠ 0 := pow_ne_zero (k - j) hA.ne'
                    rw [div_pow, ← hAp]
                    field_simp [hAj]
                _ ≤ 3 * C * 1 * A ^ k := by
                    have hp : (B / A) ^ (k - j) ≤ 1 := pow_le_one₀ (by positivity) hBA
                    have : 3 * C * (B / A) ^ (k - j) ≤ 3 * C * 1 :=
                      mul_le_mul_of_nonneg_left hp (by positivity)
                    exact mul_le_mul_of_nonneg_right this (pow_nonneg hA.le k)
                _ = 3 * C * A ^ k := by ring
          _ = ((k : ℝ) + 1) * (3 * C * A ^ k) := by simp
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      calc ((k : ℝ) + 1)⁻¹ * matNorm (∑ j ∈ Finset.range (k + 1), invFundCoeff M_c j * M_c (k - j))
          ≤ ((k : ℝ) + 1)⁻¹ * (((k : ℝ) + 1) * (3 * C * A ^ k)) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hkpos.le)
        _ = 3 * C * A ^ k := by field_simp [hkpos.ne']
        _ ≤ A * A ^ k := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hA.le k)
        _ = A ^ (k + 1) := by rw [pow_succ']

private lemma scalar_power_series_bound {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball z₀ R)) :
    ∃ (c : ℕ → ℂ) (C : ℝ), 0 < C ∧
      (∀ n, ‖c n‖ ≤ C * (4 / R) ^ n) ∧
      (∀ z ∈ Metric.ball z₀ (R / 2), f z = ∑' n : ℕ, (z - z₀) ^ n * c n) := by
  let R1 : ℝ≥0 := ⟨R / 2, by positivity⟩
  have hR1 : (0 : ℝ≥0) < R1 := by exact_mod_cast half_pos hR
  have hcl_sub : Metric.closedBall z₀ (R1 : ℝ) ⊆ Metric.ball z₀ R :=
    Metric.closedBall_subset_ball (show (R1 : ℝ) < R by change R / 2 < R; linarith)
  have hfps := (hf.mono hcl_sub).hasFPowerSeriesOnBall hR1
  let p := cauchyPowerSeries f z₀ R1
  let R2 : ℝ≥0 := ⟨R / 4, by positivity⟩
  have hR2_pos : (0 : ℝ) < (R2 : ℝ) := by change 0 < R / 4; linarith
  have hR2_lt : (R2 : ENNReal) < p.radius := by
    have hlt : (R2 : ENNReal) < (R1 : ENNReal) := by
      exact_mod_cast (show (R / 4 : ℝ) < R / 2 by linarith)
    exact lt_of_lt_of_le hlt hfps.r_le
  obtain ⟨a, ha, C, hC, hp_bound⟩ := p.norm_mul_pow_le_mul_pow_of_lt_radius hR2_lt
  let c : ℕ → ℂ := fun n => p n (fun _ => 1)
  refine ⟨c, C, hC, fun n => ?_, fun z hz => ?_⟩
  · have h1 : ‖c n‖ ≤ ‖p n‖ := by
      calc ‖c n‖ ≤ ‖p n‖ * ∏ _i : Fin n, ‖(1 : ℂ)‖ := (p n).le_opNorm (fun _ : Fin n => (1 : ℂ))
        _ = ‖p n‖ := by simp
    have h2 : ‖p n‖ * (R2 : ℝ) ^ n ≤ C := by
      calc ‖p n‖ * (R2 : ℝ) ^ n ≤ C * a ^ n := hp_bound n
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ha.1.le ha.2.le) hC.le
        _ = C := mul_one C
    have hpow_pos : 0 < (R2 : ℝ) ^ n := pow_pos hR2_pos n
    have hR2_eq : (R2 : ℝ)⁻¹ = 4 / R := by change (R / 4)⁻¹ = 4 / R; field_simp [hR.ne']
    calc ‖c n‖ ≤ ‖p n‖ := h1
      _ = (‖p n‖ * (R2 : ℝ) ^ n) * ((R2 : ℝ)⁻¹) ^ n := by
          rw [inv_pow]; field_simp [hpow_pos.ne']
      _ ≤ C * ((R2 : ℝ)⁻¹) ^ n := mul_le_mul_of_nonneg_right h2 (pow_nonneg (inv_nonneg.mpr hR2_pos.le) n)
      _ = C * (4 / R) ^ n := by rw [hR2_eq]
  · have hz1 : z - z₀ ∈ Metric.eball (0 : ℂ) (R1 : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      have hzn : ‖z - z₀‖ < (R1 : ℝ) := by
        change ‖z - z₀‖ < R / 2
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      exact (ENNReal.ofReal_lt_coe_iff (norm_nonneg _)).mpr hzn
    have hsum := hfps.hasSum hz1
    have hrew : (fun n : ℕ => p n (fun _ => z - z₀)) = fun n => (z - z₀) ^ n * c n := by
      ext n
      have h1 : (fun _ : Fin n => z - z₀) = fun _ : Fin n => (z - z₀) • (1 : ℂ) := by ext _; simp
      rw [h1, (p n).map_smul_univ]
      simp [c]
    rw [hrew] at hsum
    have heq := hsum.tsum_eq.symm
    simpa [add_sub_cancel] using heq

private lemma exists_holomorphic_fund_mat (M : ℂ → M3) (z₀ : ℂ) (R : ℝ)
    (hR : 0 < R) (hM : MatDiffOn M (Metric.ball z₀ R)) :
    ∃ (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ R) (F G : ℂ → M3),
      F z₀ = 1 ∧ G z₀ = 1 ∧
      (∀ z ∈ Metric.ball z₀ δ, HasMatDerivAt F (M z * F z) z) ∧
      (∀ z ∈ Metric.ball z₀ δ, HasMatDerivAt G (-(G z * M z)) z) ∧
      (∀ z ∈ Metric.ball z₀ δ, G z * F z = 1 ∧ F z * G z = 1) := by
  have hex : ∀ i j : Fin 3, ∃ (c : ℕ → ℂ) (C : ℝ), 0 < C ∧
      (∀ n, ‖c n‖ ≤ C * (4 / R) ^ n) ∧
      (∀ z ∈ Metric.ball z₀ (R / 2), M z i j = ∑' n : ℕ, (z - z₀) ^ n * c n) :=
    fun i j => scalar_power_series_bound hR (hM i j)
  let c_ij : Fin 3 → Fin 3 → ℕ → ℂ := fun i j => Classical.choose (hex i j)
  let C_ij : Fin 3 → Fin 3 → ℝ := fun i j => Classical.choose (Classical.choose_spec (hex i j))
  have hC_spec : ∀ i j : Fin 3, 0 < C_ij i j ∧
      (∀ n, ‖c_ij i j n‖ ≤ C_ij i j * (4 / R) ^ n) ∧
      (∀ z ∈ Metric.ball z₀ (R / 2), M z i j = ∑' n : ℕ, (z - z₀) ^ n * c_ij i j n) :=
    fun i j => Classical.choose_spec (Classical.choose_spec (hex i j))
  let M_c : ℕ → M3 := fun n => Matrix.of fun i j => c_ij i j n
  let C : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, C_ij i j
  have hC : 0 < C := by
    have hpos : ∀ i j : Fin 3, 0 < C_ij i j := fun i j => (hC_spec i j).1
    have h00 : 0 < C_ij 0 0 := hpos 0 0
    have hle : C_ij 0 0 ≤ C := by
      have h1 : C_ij 0 0 ≤ ∑ j : Fin 3, C_ij 0 j :=
        Finset.single_le_sum (fun j _ => (hpos 0 j).le) (Finset.mem_univ 0)
      have h2 : (∑ j : Fin 3, C_ij 0 j) ≤ C :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => (hpos i j).le) (Finset.mem_univ 0)
      exact h1.trans h2
    linarith
  set B : ℝ := 4 / R
  have hB : 0 < B := by positivity
  have hM_bound : ∀ n, matNorm (M_c n) ≤ C * B ^ n := by
    intro n
    rw [matNorm_le_iff (by positivity)]
    intro i j
    have hle_C : C_ij i j ≤ C := by
      have h1 : C_ij i j ≤ ∑ j' : Fin 3, C_ij i j' :=
        Finset.single_le_sum (fun j' _ => (hC_spec i j').1.le) (Finset.mem_univ j)
      have h2 : (∑ j' : Fin 3, C_ij i j') ≤ C :=
        Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => (hC_spec i' j').1.le) (Finset.mem_univ i)
      exact h1.trans h2
    calc ‖M_c n i j‖ = ‖c_ij i j n‖ := rfl
      _ ≤ C_ij i j * B ^ n := (hC_spec i j).2.1 n
      _ ≤ C * B ^ n := mul_le_mul_of_nonneg_right hle_C (pow_nonneg hB.le n)
  set A : ℝ := 3 * C + B
  have hA : 0 < A := by positivity
  have hM_boundA : ∀ n, matNorm (M_c n) ≤ C * A ^ n := fun n =>
    (hM_bound n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB.le (by linarith) n) hC.le)
  have hF_bound : ∀ n, matNorm (fundCoeff M_c n) ≤ 1 * A ^ n := by
    intro n; simpa using norm_fundCoeff_le hC.le hB hM_bound n
  have hG_bound : ∀ n, matNorm (invFundCoeff M_c n) ≤ 1 * A ^ n := by
    intro n; simpa using norm_invFundCoeff_le hC.le hB hM_bound n
  set δ : ℝ := 1 / (2 * A)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_half : δ < R / 2 := by
    have h1 : B ≤ A := by linarith
    have h2 : 1 / (2 * A) ≤ 1 / (2 * B) := by
      rw [one_div_le_one_div (by positivity) (by positivity)]; linarith
    have h3 : 1 / (2 * B) = R / 8 := by simp only [B]; field_simp [hR.ne']; ring
    linarith
  have hδ_le_R : δ ≤ R := by linarith
  have hM_eq : ∀ z ∈ Metric.ball z₀ δ, M z = matSeries M_c z₀ z := by
    intro z hz
    ext i j
    exact (hC_spec i j).2.2 z (Metric.ball_subset_ball hδ_lt_half.le hz)
  let F : ℂ → M3 := matSeries (fundCoeff M_c) z₀
  let G : ℂ → M3 := matSeries (invFundCoeff M_c) z₀
  have hF0 : F z₀ = 1 := by
    ext i j
    simp only [F, matSeries, Matrix.of_apply, sub_self]
    rw [tsum_eq_single 0]
    · simp [fundCoeff]
    · intro n hn; simp [zero_pow hn]
  have hG0 : G z₀ = 1 := by
    ext i j
    simp only [G, matSeries, Matrix.of_apply, sub_self]
    rw [tsum_eq_single 0]
    · simp [invFundCoeff]
    · intro n hn; simp [zero_pow hn]
  have hFd : ∀ z ∈ Metric.ball z₀ δ, HasMatDerivAt F (M z * F z) z := by
    intro z hz
    have hd := hasMatDerivAt_matSeries zero_le_one hA hF_bound hz
    have hprod := cauchy_product_matSeries hC.le zero_le_one hA hM_boundA hF_bound hz
    rw [← hM_eq z hz] at hprod
    have heq : (Matrix.of fun i j => ∑' n : ℕ, ((n + 1 : ℂ) * (z - z₀) ^ n) * fundCoeff M_c (n + 1) i j) =
        M z * F z := by
      rw [hprod]
      ext i j
      simp only [matSeries, Matrix.of_apply]
      congr 1; ext n
      simp only [fundCoeff, Matrix.smul_apply, smul_eq_mul]
      have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hcomm : ((n : ℂ) + 1) * (z - z₀) ^ n * ((n : ℂ) + 1)⁻¹ = (z - z₀) ^ n := by
        field_simp [hn]
      calc ((n : ℂ) + 1) * (z - z₀) ^ n * (((n : ℂ) + 1)⁻¹ * (∑ k ∈ Finset.range (n + 1), M_c k * fundCoeff M_c (n - k)) i j)
          = (((n : ℂ) + 1) * (z - z₀) ^ n * ((n : ℂ) + 1)⁻¹) * (∑ k ∈ Finset.range (n + 1), M_c k * fundCoeff M_c (n - k)) i j := by ring
        _ = (z - z₀) ^ n * (∑ k ∈ Finset.range (n + 1), M_c k * fundCoeff M_c (n - k)) i j := by rw [hcomm]
    rwa [heq] at hd
  have hGd : ∀ z ∈ Metric.ball z₀ δ, HasMatDerivAt G (-(G z * M z)) z := by
    intro z hz
    have hd := hasMatDerivAt_matSeries zero_le_one hA hG_bound hz
    have hprod := cauchy_product_matSeries zero_le_one hC.le hA hG_bound hM_boundA hz
    rw [← hM_eq z hz] at hprod
    have heq : (Matrix.of fun i j => ∑' n : ℕ, ((n + 1 : ℂ) * (z - z₀) ^ n) * invFundCoeff M_c (n + 1) i j) =
        -(G z * M z) := by
      rw [hprod]
      ext i j
      simp only [matSeries, Matrix.of_apply, Matrix.neg_apply, ← tsum_neg]
      congr 1; ext n
      simp only [invFundCoeff, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Fin.sum_univ_eq_sum_range (fun k => invFundCoeff M_c k * M_c (n - k))]
      have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hcomm : ((n : ℂ) + 1) * (z - z₀) ^ n * ((n : ℂ) + 1)⁻¹ = (z - z₀) ^ n := by
        field_simp [hn]
      calc ((n : ℂ) + 1) * (z - z₀) ^ n * -(((n : ℂ) + 1)⁻¹ * (∑ k ∈ Finset.range (n + 1), invFundCoeff M_c k * M_c (n - k)) i j)
          = -((((n : ℂ) + 1) * (z - z₀) ^ n * ((n : ℂ) + 1)⁻¹) * (∑ k ∈ Finset.range (n + 1), invFundCoeff M_c k * M_c (n - k)) i j) := by ring
        _ = -((z - z₀) ^ n * (∑ k ∈ Finset.range (n + 1), invFundCoeff M_c k * M_c (n - k)) i j) := by rw [hcomm]
    rwa [heq] at hd
  have hGF : ∀ z ∈ Metric.ball z₀ δ, G z * F z = 1 ∧ F z * G z = 1 := by
    have hconst : ∀ z ∈ Metric.ball z₀ δ, G z * F z = G z₀ * F z₀ := by
      intro z hz
      ext i j
      refine Metric.isOpen_ball.is_const_of_deriv_eq_zero (f := fun w => (G w * F w) i j)
        (convex_ball z₀ δ).isPreconnected ?_ ?_ hz (Metric.mem_ball_self hδ_pos)
      · intro w hw
        exact ((hasMatDerivAt_mul (hGd w hw) (hFd w hw)) i j).differentiableAt.differentiableWithinAt
      · intro w hw
        have hd0 := hasMatDerivAt_mul (hGd w hw) (hFd w hw) i j
        have h0 : (-(G w * M w) * F w + G w * (M w * F w)) i j = 0 := by
          have : -(G w * M w) * F w + G w * (M w * F w) = 0 := by
            rw [neg_mul, Matrix.mul_assoc, neg_add_cancel]
          rw [this]; rfl
        rw [h0] at hd0
        exact hd0.deriv
    intro z hz
    have h1 : G z * F z = 1 := by
      rw [hconst z hz, hG0, hF0, Matrix.one_mul]
    exact ⟨h1, mul_eq_one_swap h1⟩
  exact ⟨δ, hδ_pos, hδ_le_R, F, G, hF0, hG0, hFd, hGd, hGF⟩

/-! ### Part 2: The explicit 3rd-order Fuchsian ODE on `ℂℙ¹ \ {ζ₆^0, ..., ζ₆^5}` -/

private noncomputable def u6 (j : Fin 6) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / 6)

private lemma u6_pow_six (j : Fin 6) : u6 j ^ 6 = 1 := by
  simp only [u6, ← Complex.exp_nat_mul]
  have h : ((6 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / 6) =
      ((j : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

private lemma u6_norm (j : Fin 6) : ‖u6 j‖ = 1 := by
  have h : 2 * Real.pi * Complex.I * (j : ℂ) / 6 =
      (((2 * Real.pi * (j : ℝ) / 6 : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [u6, h, Complex.norm_exp_ofReal_mul_I]

private lemma u6_injective : Function.Injective u6 := by
  intro i j hij
  rw [u6, u6, Complex.exp_eq_exp_iff_exists_int] at hij
  obtain ⟨m, hm⟩ := hij
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hrew : (2 * Real.pi * Complex.I) * ((i : ℂ) / 6 - (j : ℂ) / 6 - (m : ℂ)) = 0 := by
    linear_combination hm
  have h0 : (i : ℂ) / 6 - (j : ℂ) / 6 - (m : ℂ) = 0 := (mul_eq_zero.mp hrew).resolve_left hpi
  have h1 : ((i : ℤ) - (j : ℤ) : ℂ) = (6 * m : ℂ) := by
    push_cast; linear_combination 6 * h0
  have hint : (i : ℤ) - (j : ℤ) = 6 * m := by exact_mod_cast h1
  have hi : (i : ℤ) < 6 := by exact_mod_cast i.isLt
  have hj : (j : ℤ) < 6 := by exact_mod_cast j.isLt
  have hi0 : (0 : ℤ) ≤ i := Int.natCast_nonneg _
  have hj0 : (0 : ℤ) ≤ j := Int.natCast_nonneg _
  have hm0 : m = 0 := by omega
  subst hm0
  exact Fin.ext (by omega)

private lemma pow_six_eq_one_iff (z : ℂ) : z ^ 6 = 1 ↔ ∃ j : Fin 6, z = u6 j := by
  constructor
  · intro hz
    by_contra hnot
    push Not at hnot
    let P : Polynomial ℂ := Polynomial.X ^ 6 - 1
    have hPne : P ≠ 0 := by
      intro h0
      have hv := congrArg (Polynomial.eval 0) h0
      simp [P] at hv
    have hPdeg : P.natDegree ≤ 6 := by
      calc P.natDegree ≤ max (Polynomial.X ^ 6 : Polynomial ℂ).natDegree (1 : Polynomial ℂ).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ 6 := by simp
    let S : Finset ℂ := insert z (Finset.univ.image u6)
    have hznot : z ∉ Finset.univ.image u6 := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun j hj => hnot j hj.symm
    have hScard : S.card = 7 := by
      rw [Finset.card_insert_of_notMem hznot, Finset.card_image_of_injective _ u6_injective]
      simp
    have hsub : S ⊆ P.roots.toFinset := by
      intro w hw
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hw
      rcases hw with rfl | ⟨j, rfl⟩
      · simp [P, hz]
      · simp [P, u6_pow_six j]
    have hle : S.card ≤ 6 := by
      calc S.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ 6 := hPdeg
    omega
  · rintro ⟨j, rfl⟩
    exact u6_pow_six j

private abbrev U6 : Type := PuncturedSphere u6

private lemma mem_U6_coe_iff (z : ℂ) :
    (∀ j : Fin 6, (z : OnePoint ℂ) ≠ (u6 j : OnePoint ℂ)) ↔ z ^ 6 ≠ 1 := by
  simp only [ne_eq, OnePoint.coe_eq_coe, pow_six_eq_one_iff, not_exists]

private noncomputable def z0_U6 : U6 :=
  ⟨(0 : ℂ), (mem_U6_coe_iff 0).mpr (by norm_num)⟩

private noncomputable def infty_U6 : U6 :=
  ⟨OnePoint.infty, fun j h => OnePoint.coe_ne_infty (u6 j) h.symm⟩

private noncomputable def p1 (z : ℂ) : ℂ := 6 * z ^ 5 / (z ^ 6 - 1)
private noncomputable def p2 (z : ℂ) : ℂ := z ^ 4 * (6 * z ^ 6 + 2) / (z ^ 6 - 1) ^ 2
private noncomputable def p3 (z : ℂ) : ℂ := -48 * z ^ 9 / (z ^ 6 - 1) ^ 3

private noncomputable def q1 (w : ℂ) : ℂ := 6 * w ^ 5 / (w ^ 6 - 1)
private noncomputable def q2 (w : ℂ) : ℂ := w ^ 4 * (6 * w ^ 6 + 2) / (w ^ 6 - 1) ^ 2
private noncomputable def q3 (w : ℂ) : ℂ := -48 * w ^ 3 / (w ^ 6 - 1) ^ 3

private noncomputable def M_mat (z : ℂ) : M3 :=
  Matrix.of fun i j => match i.1, j.1 with
    | 0, 1 => 1
    | 1, 2 => 1
    | 2, 0 => -p3 z
    | 2, 1 => -p2 z
    | 2, 2 => -p1 z
    | _, _ => 0

private noncomputable def N_mat (w : ℂ) : M3 :=
  Matrix.of fun i j => match i.1, j.1 with
    | 0, 1 => 1
    | 1, 2 => 1
    | 2, 0 => -q3 w
    | 2, 1 => -q2 w
    | 2, 2 => -q1 w
    | _, _ => 0

private noncomputable def H_gauge (w : ℂ) : M3 :=
  Matrix.of fun i j => match i.1, j.1 with
    | 0, 0 => 1
    | 1, 1 => -w ^ 2
    | 2, 1 => 2 * w ^ 3
    | 2, 2 => w ^ 4
    | _, _ => 0

private noncomputable def H_gauge_deriv (w : ℂ) : M3 :=
  Matrix.of fun i j => match i.1, j.1 with
    | 1, 1 => -2 * w
    | 2, 1 => 6 * w ^ 2
    | 2, 2 => 4 * w ^ 3
    | _, _ => 0

private noncomputable def H_gauge_inv (w : ℂ) : M3 :=
  Matrix.of fun i j => match i.1, j.1 with
    | 0, 0 => 1
    | 1, 1 => -(w⁻¹) ^ 2
    | 2, 1 => 2 * (w⁻¹) ^ 3
    | 2, 2 => (w⁻¹) ^ 4
    | _, _ => 0

private lemma differentiableAt_M_mat_entry {z : ℂ} (hz : z ^ 6 ≠ 1) (i j : Fin 3) :
    DifferentiableAt ℂ (fun w => M_mat w i j) z := by
  have hd : z ^ 6 - 1 ≠ 0 := sub_ne_zero.mpr hz
  fin_cases i <;> fin_cases j <;> dsimp [M_mat, p1, p2, p3]
  all_goals first
    | exact differentiableAt_const _
    | fun_prop (disch := simp [hd])

private lemma differentiableAt_N_mat_entry {w : ℂ} (hw : w ^ 6 ≠ 1) (i j : Fin 3) :
    DifferentiableAt ℂ (fun t => N_mat t i j) w := by
  have hd : w ^ 6 - 1 ≠ 0 := sub_ne_zero.mpr hw
  fin_cases i <;> fin_cases j <;> dsimp [N_mat, q1, q2, q3]
  all_goals first
    | exact differentiableAt_const _
    | fun_prop (disch := simp [hd])

private lemma hasMatDerivAt_H_gauge (w : ℂ) : HasMatDerivAt H_gauge (H_gauge_deriv w) w := by
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp [H_gauge, H_gauge_deriv]
  · exact hasDerivAt_const w 1
  · exact hasDerivAt_const w 0
  · exact hasDerivAt_const w 0
  · exact hasDerivAt_const w 0
  · exact eqDeriv ((hasDerivAt_pow_nat 1 w).neg) (by change -(((2 : ℕ) : ℂ) * w ^ 1) = -2 * w; simp)
  · exact hasDerivAt_const w 0
  · exact hasDerivAt_const w 0
  · exact eqDeriv ((hasDerivAt_pow_nat 2 w).const_mul 2) (by change (2 : ℂ) * (((3 : ℕ) : ℂ) * w ^ 2) = 6 * w ^ 2; norm_num; ring)
  · exact eqDeriv (hasDerivAt_pow_nat 3 w) (by change ((4 : ℕ) : ℂ) * w ^ 3 = 4 * w ^ 3; norm_num)

private lemma H_gauge_inv_mul {w : ℂ} (hw : w ≠ 0) : H_gauge_inv w * H_gauge w = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [H_gauge_inv, H_gauge, Matrix.mul_apply, Fin.sum_univ_three, hw]; try (field_simp [hw]; ring))

private lemma H_gauge_mul_inv {w : ℂ} (hw : w ≠ 0) : H_gauge w * H_gauge_inv w = 1 :=
  mul_eq_one_swap (H_gauge_inv_mul hw)

private lemma H_gauge_row0 (w : ℂ) (A : M3) (j : Fin 3) : (H_gauge w * A) 0 j = A 0 j := by
  simp [H_gauge, Matrix.mul_apply, Fin.sum_univ_three]

private lemma gauge_ode_identity {w : ℂ} (hw : w ≠ 0) (hw6 : w ^ 6 ≠ 1) :
    (-(w ^ 2)) • (H_gauge_deriv w + H_gauge w * N_mat w) = M_mat w⁻¹ * H_gauge w := by
  have hd : w ^ 6 - 1 ≠ 0 := sub_ne_zero.mpr hw6
  have hd' : (w⁻¹) ^ 6 - 1 ≠ 0 := by
    intro h
    have h1 : (w⁻¹) ^ 6 = 1 := sub_eq_zero.mp h
    rw [inv_pow] at h1
    exact hw6 (inv_eq_one.mp h1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [H_gauge_deriv, H_gauge, N_mat, M_mat, p1, p2, p3, q1, q2, q3,
      Matrix.mul_apply, Fin.sum_univ_three]; try field_simp [hw, hd, hd']; try ring)

private lemma hasMatDerivAt_H_gauge_comp_inv_mul {F : ℂ → M3} {z : ℂ}
    (hz : z ≠ 0) (hz6 : z ^ 6 ≠ 1)
    (hF : HasMatDerivAt F (N_mat z⁻¹ * F z⁻¹) z⁻¹) :
    HasMatDerivAt (fun t => H_gauge t⁻¹ * F t⁻¹) (M_mat z * (H_gauge z⁻¹ * F z⁻¹)) z := by
  have hprod : HasMatDerivAt (fun w => H_gauge w * F w)
      (H_gauge_deriv z⁻¹ * F z⁻¹ + H_gauge z⁻¹ * (N_mat z⁻¹ * F z⁻¹)) z⁻¹ :=
    hasMatDerivAt_mul (hasMatDerivAt_H_gauge z⁻¹) hF
  have hw : z⁻¹ ≠ 0 := inv_ne_zero hz
  have hw6 : (z⁻¹) ^ 6 ≠ 1 := by
    rw [inv_pow]; intro h; exact hz6 (inv_eq_one.mp h)
  have heq : (-(z ^ 2)⁻¹) • (H_gauge_deriv z⁻¹ * F z⁻¹ + H_gauge z⁻¹ * (N_mat z⁻¹ * F z⁻¹)) =
      M_mat z * (H_gauge z⁻¹ * F z⁻¹) := by
    have hg := gauge_ode_identity hw hw6
    rw [inv_inv] at hg
    calc (-(z ^ 2)⁻¹) • (H_gauge_deriv z⁻¹ * F z⁻¹ + H_gauge z⁻¹ * (N_mat z⁻¹ * F z⁻¹))
        = (-(z⁻¹) ^ 2) • ((H_gauge_deriv z⁻¹ + H_gauge z⁻¹ * N_mat z⁻¹) * F z⁻¹) := by
            rw [inv_pow, Matrix.add_mul, Matrix.mul_assoc]
      _ = ((-(z⁻¹) ^ 2) • (H_gauge_deriv z⁻¹ + H_gauge z⁻¹ * N_mat z⁻¹)) * F z⁻¹ := by
            rw [Matrix.smul_mul]
      _ = (M_mat z * H_gauge z⁻¹) * F z⁻¹ := by rw [hg]
      _ = M_mat z * (H_gauge z⁻¹ * F z⁻¹) := Matrix.mul_assoc _ _ _
  intro i j
  have hcomp : HasDerivAt (fun t => (H_gauge t⁻¹ * F t⁻¹) i j)
      ((H_gauge_deriv z⁻¹ * F z⁻¹ + H_gauge z⁻¹ * (N_mat z⁻¹ * F z⁻¹)) i j * (-(z ^ 2)⁻¹)) z :=
    (hprod i j).comp z (hasDerivAt_inv hz)
  have hentry : (H_gauge_deriv z⁻¹ * F z⁻¹ + H_gauge z⁻¹ * (N_mat z⁻¹ * F z⁻¹)) i j * (-(z ^ 2)⁻¹) =
      (M_mat z * (H_gauge z⁻¹ * F z⁻¹)) i j := by
    have h := congrFun (congrFun heq i) j
    simpa [Matrix.smul_apply, smul_eq_mul, mul_comm] using h
  rwa [hentry] at hcomp

/-! ### Part 3: Abstract flat cocycle parallel transport & homotopy invariance -/

private lemma const_on_Icc_of_locally_const {f : ℝ → M3} {a b : ℝ} (hab : a ≤ b)
    (hloc : ∀ t ∈ Set.Icc a b, ∃ ε > 0, ∀ s ∈ Set.Icc a b, |s - t| < ε → f s = f t) :
    ∀ t ∈ Set.Icc a b, f t = f a := by
  let U : Set ℝ := {t : ℝ | ∃ ε > 0, ∀ s ∈ Set.Icc a b, |s - t| < ε → f s = f a}
  let V : Set ℝ := {t : ℝ | ∃ ε > 0, ∀ s ∈ Set.Icc a b, |s - t| < ε → f s ≠ f a}
  have hU : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro t ⟨ε, hε, ht⟩
    refine ⟨ε / 2, half_pos hε, fun s hs => ⟨ε / 2, half_pos hε, fun r hr hrs => ?_⟩⟩
    have hst : |s - t| < ε / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have hrt : |r - t| < ε := by
      have : r - t = (r - s) + (s - t) := by ring
      rw [this]
      calc |(r - s) + (s - t)| ≤ |r - s| + |s - t| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hrs hst
        _ = ε := add_halves ε
    exact ht r hr hrt
  have hV : IsOpen V := by
    rw [Metric.isOpen_iff]
    rintro t ⟨ε, hε, ht⟩
    refine ⟨ε / 2, half_pos hε, fun s hs => ⟨ε / 2, half_pos hε, fun r hr hrs => ?_⟩⟩
    have hst : |s - t| < ε / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have hrt : |r - t| < ε := by
      have : r - t = (r - s) + (s - t) := by ring
      rw [this]
      calc |(r - s) + (s - t)| ≤ |r - s| + |s - t| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hrs hst
        _ = ε := add_halves ε
    exact ht r hr hrt
  have hcov : Set.Icc a b ⊆ U ∪ V := by
    intro t ht
    obtain ⟨ε, hε, hft⟩ := hloc t ht
    by_cases hfa : f t = f a
    · left; exact ⟨ε, hε, fun s hs hst => (hft s hs hst).trans hfa⟩
    · right; exact ⟨ε, hε, fun s hs hst => by rw [hft s hs hst]; exact hfa⟩
  have hdisj : ¬ (Set.Icc a b ∩ (U ∩ V)).Nonempty := by
    rintro ⟨t, ht, ⟨ε₁, hε₁, h1⟩, ⟨ε₂, hε₂, h2⟩⟩
    exact h2 t ht (by simpa using hε₂) (h1 t ht (by simpa using hε₁))
  have haU : (Set.Icc a b ∩ U).Nonempty := by
    obtain ⟨ε, hε, hfa⟩ := hloc a ⟨le_rfl, hab⟩
    exact ⟨a, ⟨le_rfl, hab⟩, ε, hε, hfa⟩
  intro t ht
  by_contra hne
  have htV : (Set.Icc a b ∩ V).Nonempty := by
    obtain ⟨ε, hε, hft⟩ := hloc t ht
    exact ⟨t, ht, ε, hε, fun s hs hst => by rw [hft s hs hst]; exact hne⟩
  exact hdisj (isPreconnected_Icc U V hU hV hcov haU htV)

private structure FlatCocycle (X : Type*) [TopologicalSpace X] where
  V : X → Set X
  isOpen_V : ∀ x, IsOpen (V x)
  mem_V : ∀ x, x ∈ V x
  Φ : X → X → M3
  Ψ : X → X → M3
  mul_inv : ∀ x p, p ∈ V x → Φ x p * Ψ x p = 1
  inv_mul : ∀ x p, p ∈ V x → Ψ x p * Φ x p = 1
  loc_const : ∀ x y p, p ∈ V x ∩ V y →
    ∃ U, IsOpen U ∧ p ∈ U ∧ U ⊆ V x ∩ V y ∧ ∀ q ∈ U, Ψ y q * Φ x q = Ψ y p * Φ x p

namespace FlatCocycle

variable {X : Type*} [TopologicalSpace X] (C : FlatCocycle X)

private def step (x p q : X) : M3 := C.Φ x q * C.Ψ x p

private lemma step_self {x p : X} (hp : p ∈ C.V x) : C.step x p p = 1 :=
  C.mul_inv x p hp

private lemma step_mul {x p q r : X} (hq : q ∈ C.V x) :
    C.step x q r * C.step x p q = C.step x p r := by
  simp only [step, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (C.Ψ x q) (C.Φ x q), C.inv_mul x q hq, Matrix.one_mul]

private lemma step_eq_of_Icc {f : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) {x y : X}
    (hxy : ∀ t ∈ Set.Icc a b, f t ∈ C.V x ∩ C.V y) :
    C.step x (f a) (f b) = C.step y (f a) (f b) := by
  have hconst : C.Ψ y (f b) * C.Φ x (f b) = C.Ψ y (f a) * C.Φ x (f a) := by
    refine const_on_Icc_of_locally_const (f := fun r => C.Ψ y (f r) * C.Φ x (f r)) hab
      (fun t ht => ?_) b ⟨hab, le_rfl⟩
    obtain ⟨U, hUopen, hftU, _, hUconst⟩ := C.loc_const x y (f t) (hxy t ht)
    have hmem : f ⁻¹' U ∈ 𝓝[Set.Icc a b] t := hf t ht (hUopen.mem_nhds hftU)
    rw [Metric.mem_nhdsWithin_iff] at hmem
    obtain ⟨ε, hε, hsub⟩ := hmem
    refine ⟨ε, hε, fun s hs hst =>
      hUconst (f s) (hsub ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hst, hs⟩)⟩
  have hfb : f b ∈ C.V y := (hxy b ⟨hab, le_rfl⟩).2
  have hfa : f a ∈ C.V x := (hxy a ⟨le_rfl, hab⟩).1
  calc C.step x (f a) (f b)
      = (C.Φ y (f b) * C.Ψ y (f b)) * (C.Φ x (f b) * C.Ψ x (f a)) := by
          rw [C.mul_inv y (f b) hfb, Matrix.one_mul]; rfl
    _ = C.Φ y (f b) * (C.Ψ y (f b) * C.Φ x (f b)) * C.Ψ x (f a) := by
          simp only [Matrix.mul_assoc]
    _ = C.Φ y (f b) * (C.Ψ y (f a) * C.Φ x (f a)) * C.Ψ x (f a) := by rw [hconst]
    _ = C.Φ y (f b) * C.Ψ y (f a) * (C.Φ x (f a) * C.Ψ x (f a)) := by
          simp only [Matrix.mul_assoc]
    _ = C.step y (f a) (f b) := by rw [C.mul_inv x (f a) hfa, Matrix.mul_one]; rfl

private noncomputable def mkI (k n : ℕ) (hk : k ≤ n) (hn : 0 < n) : unitInterval :=
  ⟨(k : ℝ) / (n : ℝ),
    div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n),
    (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hk)⟩

private def IsFine (γ : unitInterval → X) (n : ℕ) : Prop :=
  0 < n ∧ ∀ k : ℕ, k < n → ∃ x : X, ∀ t : unitInterval,
    (k : ℝ) / n ≤ (t : ℝ) → (t : ℝ) ≤ (k + 1 : ℝ) / n → γ t ∈ C.V x

private lemma exists_fine (γ : unitInterval → X) (hγ : Continuous γ) :
    ∃ n : ℕ, C.IsFine γ n := by
  have hcov : (Set.univ : Set unitInterval) ⊆ ⋃ x : X, γ ⁻¹' C.V x := by
    intro t _
    exact Set.mem_iUnion.mpr ⟨γ t, C.mem_V (γ t)⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun x => (C.isOpen_V x).preimage hγ) hcov
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hpos : (0 : ℝ) < 1 / δ := div_pos one_pos hδ
    simp only [Nat.cast_zero] at hn
    linarith
  have hinv_lt : (1 : ℝ) / (n : ℝ) < δ := by
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    rw [div_lt_iff₀ hn_r]
    have h1 := (div_lt_iff₀ hδ).mp hn
    linarith
  refine ⟨n, hn_pos, fun k hk => ?_⟩
  let t₀ : unitInterval := mkI k n (Nat.le_of_lt hk) hn_pos
  obtain ⟨x, hx⟩ := hleb t₀ (Set.mem_univ t₀)
  refine ⟨x, fun t hlo hhi => ?_⟩
  apply hx
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  change |(t : ℝ) - (k : ℝ) / (n : ℝ)| < δ
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  have hsub : (k + 1 : ℝ) / n - (k : ℝ) / n = 1 / n := by ring
  linarith

private noncomputable def segStep (γ : unitInterval → X) (n k : ℕ)
    (hfine : C.IsFine γ n) (hk : k < n) : M3 :=
  let x := Classical.choose (hfine.2 k hk)
  C.step x (γ (mkI k n (Nat.le_of_lt hk) hfine.1)) (γ (mkI (k + 1) n hk hfine.1))

private lemma segStep_eq_step {γ : unitInterval → X} (hγ : Continuous γ)
    {n k : ℕ} (hfine : C.IsFine γ n) (hk : k < n) {y : X}
    (hy : ∀ t : unitInterval, (k : ℝ) / n ≤ (t : ℝ) → (t : ℝ) ≤ (k + 1 : ℝ) / n → γ t ∈ C.V y) :
    C.segStep γ n k hfine hk =
      C.step y (γ (mkI k n (Nat.le_of_lt hk) hfine.1)) (γ (mkI (k + 1) n hk hfine.1)) := by
  let x := Classical.choose (hfine.2 k hk)
  have hx := Classical.choose_spec (hfine.2 k hk)
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hfine.1
  let a : ℝ := (k : ℝ) / n
  let b : ℝ := (k + 1 : ℝ) / n
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hn_r.le
  have h0a : 0 ≤ a := div_nonneg (Nat.cast_nonneg k) hn_r.le
  have hb1 : b ≤ 1 := (div_le_one hn_r).mpr (by exact_mod_cast hk)
  let f : ℝ → X := fun r => γ (Set.projIcc (0 : ℝ) 1 zero_le_one r)
  have hf_cont : Continuous f := hγ.comp continuous_projIcc
  have hfa : f a = γ (mkI k n (Nat.le_of_lt hk) hfine.1) := by
    simp only [f]
    congr 1
    rw [Set.projIcc_of_mem zero_le_one ⟨h0a, hab.trans hb1⟩]
    ext; rfl
  have hfb : f b = γ (mkI (k + 1) n hk hfine.1) := by
    simp only [f]
    congr 1
    rw [Set.projIcc_of_mem zero_le_one ⟨h0a.trans hab, hb1⟩]
    ext; simp [b, mkI]
  have hxy : ∀ r ∈ Set.Icc a b, f r ∈ C.V x ∩ C.V y := by
    intro r hr
    have hrmem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨h0a.trans hr.1, hr.2.trans hb1⟩
    have hval : (Set.projIcc (0 : ℝ) 1 zero_le_one r : ℝ) = r :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hrmem)
    exact ⟨hx _ (hval.symm ▸ hr.1) (hval.symm ▸ hr.2),
           hy _ (hval.symm ▸ hr.1) (hval.symm ▸ hr.2)⟩
  simpa only [segStep, hfa, hfb] using C.step_eq_of_Icc hab hf_cont.continuousOn hxy

private noncomputable def prodStep (γ : unitInterval → X) (n : ℕ)
    (hfine : C.IsFine γ n) : ℕ → M3
  | 0 => 1
  | k + 1 => (if hk : k < n then C.segStep γ n k hfine hk else 1) * prodStep γ n hfine k

private lemma prodStep_zero (γ : unitInterval → X) (n : ℕ) (hfine : C.IsFine γ n) :
    C.prodStep γ n hfine 0 = 1 := rfl

private lemma prodStep_succ {γ : unitInterval → X} {n k : ℕ} (hfine : C.IsFine γ n) (hk : k < n) :
    C.prodStep γ n hfine (k + 1) = C.segStep γ n k hfine hk * C.prodStep γ n hfine k := by
  simp [prodStep, hk]

private noncomputable def prodTransport (γ : unitInterval → X) (n : ℕ)
    (hfine : C.IsFine γ n) : M3 :=
  C.prodStep γ n hfine n

private lemma prodTransport_congr {γ : unitInterval → X} {n₁ n₂ : ℕ}
    (h : n₁ = n₂) (h1 : C.IsFine γ n₁) (h2 : C.IsFine γ n₂) :
    C.prodTransport γ n₁ h1 = C.prodTransport γ n₂ h2 := by
  subst h; rfl

private lemma isFine_mul {γ : unitInterval → X} {n m : ℕ}
    (hfine : C.IsFine γ n) (hm : 0 < m) : C.IsFine γ (m * n) := by
  refine ⟨Nat.mul_pos hm hfine.1, fun j hj => ?_⟩
  have hq : j / m < n := Nat.div_lt_of_lt_mul hj
  obtain ⟨x, hx⟩ := hfine.2 (j / m) hq
  refine ⟨x, fun t hlo hhi => hx t ?_ ?_⟩
  · have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hfine.1
    have hmul : (j / m : ℕ) * m ≤ j := Nat.div_mul_le_self j m
    have h1 : ((j / m : ℕ) : ℝ) / n ≤ (j : ℝ) / ((m * n : ℕ) : ℝ) := by
      push_cast
      rw [div_le_div_iff₀ hn_r (mul_pos hm_r hn_r)]
      have : ((j / m : ℕ) : ℝ) * m ≤ j := by exact_mod_cast hmul
      nlinarith
    exact h1.trans hlo
  · have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hfine.1
    have hmul : j + 1 ≤ (j / m + 1) * m := by
      have hlt : j < (j / m + 1) * m := by
        rw [add_mul, one_mul, mul_comm (j / m)]
        exact Nat.lt_mul_div_succ j hm
      exact hlt
    have h2 : (j + 1 : ℝ) / ((m * n : ℕ) : ℝ) ≤ (((j / m : ℕ) : ℝ) + 1) / n := by
      push_cast
      rw [div_le_div_iff₀ (mul_pos hm_r hn_r) hn_r]
      have : (j : ℝ) + 1 ≤ (((j / m : ℕ) : ℝ) + 1) * m := by exact_mod_cast hmul
      nlinarith
    exact hhi.trans h2

private lemma prodStep_refine {γ : unitInterval → X} (hγ : Continuous γ) {n m : ℕ}
    (hfine : C.IsFine γ n) (hm : 0 < m) :
    ∀ k, k ≤ n →
      C.prodStep γ (m * n) (C.isFine_mul hfine hm) (k * m) =
        C.prodStep γ n hfine k := by
  intro k hk
  induction k with
  | zero => simp [prodStep_zero]
  | succ k ih =>
    have hfine_mn := C.isFine_mul hfine hm
    obtain ⟨x, hx⟩ := hfine.2 k hk
    have hinner : ∀ j (hj : j ≤ m),
        C.prodStep γ (m * n) hfine_mn (k * m + j) =
          C.step x (γ (mkI (k * m) (m * n) (by nlinarith) hfine_mn.1))
                   (γ (mkI (k * m + j) (m * n) (by nlinarith) hfine_mn.1)) *
            C.prodStep γ (m * n) hfine_mn (k * m) := by
      intro j hj
      induction j with
      | zero =>
        simp only [Nat.add_zero]
        have hmem : γ (mkI (k * m) (m * n) (by nlinarith) hfine_mn.1) ∈ C.V x := by
          apply hx
          · change (k : ℝ) / n ≤ ((k * m : ℕ) : ℝ) / ((m * n : ℕ) : ℝ)
            push_cast
            have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hfine.1.ne'
            field_simp [hm0, hn0]; exact le_rfl
          · change ((k * m : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) ≤ (k + 1 : ℝ) / n
            push_cast
            have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hfine.1.ne'
            have hle : (k : ℝ) / n ≤ (k + 1 : ℝ) / n :=
              div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
            convert hle using 1; field_simp [hm0, hn0]
        rw [C.step_self hmem, Matrix.one_mul]
      | succ j ihj =>
        have hkmj_lt : k * m + j < m * n := by nlinarith
        have hstep_j : C.segStep γ (m * n) (k * m + j) hfine_mn hkmj_lt =
            C.step x (γ (mkI (k * m + j) (m * n) (Nat.le_of_lt hkmj_lt) hfine_mn.1))
                     (γ (mkI (k * m + j + 1) (m * n) hkmj_lt hfine_mn.1)) := by
          refine C.segStep_eq_step hγ hfine_mn hkmj_lt (fun t hlo hhi => hx t ?_ ?_)
          · have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
            have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hfine.1
            have h1 : (k : ℝ) / n ≤ ((k * m + j : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) := by
              push_cast
              rw [div_le_div_iff₀ hn_r (mul_pos hm_r hn_r)]
              have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
              nlinarith
            exact h1.trans hlo
          · have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
            have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hfine.1
            have h2 : (((k * m + j : ℕ) : ℝ) + 1) / ((m * n : ℕ) : ℝ) ≤ (k + 1 : ℝ) / n := by
              push_cast
              rw [div_le_div_iff₀ (mul_pos hm_r hn_r) hn_r]
              have : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
              nlinarith
            exact hhi.trans h2
        have hmid_mem : γ (mkI (k * m + j) (m * n) (Nat.le_of_lt hkmj_lt) hfine_mn.1) ∈ C.V x := by
          apply hx
          · change (k : ℝ) / n ≤ ((k * m + j : ℕ) : ℝ) / ((m * n : ℕ) : ℝ)
            have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
            have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hfine.1
            push_cast
            rw [div_le_div_iff₀ hn_r (mul_pos hm_r hn_r)]
            have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
            nlinarith
          · change ((k * m + j : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) ≤ (k + 1 : ℝ) / n
            have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
            have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hfine.1
            push_cast
            rw [div_le_div_iff₀ (mul_pos hm_r hn_r) hn_r]
            have : (j : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt hj
            nlinarith
        have hstep_eq : C.prodStep γ (m * n) hfine_mn (k * m + (j + 1)) =
            C.prodStep γ (m * n) hfine_mn ((k * m + j) + 1) := rfl
        have hmk_eq : mkI (k * m + j + 1) (m * n) hkmj_lt hfine_mn.1 =
            mkI (k * m + (j + 1)) (m * n) (by nlinarith) hfine_mn.1 := by
          ext; change ((k * m + j + 1 : ℕ) : ℝ) / _ = ((k * m + (j + 1) : ℕ) : ℝ) / _; push_cast; ring
        rw [hstep_eq, C.prodStep_succ hfine_mn hkmj_lt, hstep_j, hmk_eq, ihj (Nat.le_of_lt hj),
            ← Matrix.mul_assoc, C.step_mul hmid_mem]
    have h0 : mkI (k * m) (m * n) (by nlinarith) hfine_mn.1 = mkI k n (Nat.le_of_lt hk) hfine.1 := by
      ext; change ((k * m : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) = (k : ℝ) / n
      push_cast; field_simp [Nat.cast_ne_zero.mpr hm.ne', Nat.cast_ne_zero.mpr hfine.1.ne']
    have h1 : mkI (k * m + m) (m * n) (by nlinarith) hfine_mn.1 = mkI (k + 1) n hk hfine.1 := by
      ext; change ((k * m + m : ℕ) : ℝ) / ((m * n : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) / n
      push_cast; field_simp [Nat.cast_ne_zero.mpr hm.ne', Nat.cast_ne_zero.mpr hfine.1.ne']
    have hseg : C.segStep γ n k hfine hk =
        C.step x (γ (mkI k n (Nat.le_of_lt hk) hfine.1)) (γ (mkI (k + 1) n hk hfine.1)) :=
      C.segStep_eq_step hγ hfine hk hx
    rw [show (k + 1) * m = k * m + m by ring, hinner m le_rfl, h0, h1, ← hseg,
        ih (Nat.le_of_lt hk), C.prodStep_succ hfine hk]

private lemma prodTransport_mul {γ : unitInterval → X} (hγ : Continuous γ) {n m : ℕ}
    (hfine : C.IsFine γ n) (hm : 0 < m) :
    C.prodTransport γ (m * n) (C.isFine_mul hfine hm) = C.prodTransport γ n hfine := by
  have h := C.prodStep_refine hγ hfine hm n le_rfl
  simpa only [prodTransport, mul_comm n m] using h

private lemma prodTransport_eq {γ : unitInterval → X} (hγ : Continuous γ) {n₁ n₂ : ℕ}
    (h1 : C.IsFine γ n₁) (h2 : C.IsFine γ n₂) :
    C.prodTransport γ n₁ h1 = C.prodTransport γ n₂ h2 := by
  rw [← C.prodTransport_mul hγ h1 h2.1, ← C.prodTransport_mul hγ h2 h1.1]
  exact C.prodTransport_congr (mul_comm n₂ n₁) _ _

private noncomputable def transport {a b : X} (γ : Path a b) : M3 :=
  let h := C.exists_fine γ γ.continuous
  C.prodTransport γ (Classical.choose h) (Classical.choose_spec h)

private lemma transport_eq_prodTransport {a b : X} (γ : Path a b) {n : ℕ}
    (hfine : C.IsFine γ n) : C.transport γ = C.prodTransport γ n hfine :=
  C.prodTransport_eq γ.continuous _ hfine

private lemma transport_of_mem_V {a b : X} (γ : Path a b) {x : X}
    (hmem : ∀ t : unitInterval, γ t ∈ C.V x) : C.transport γ = C.step x a b := by
  have hfine : C.IsFine γ 1 := ⟨one_pos, fun _ _ => ⟨x, fun t _ _ => hmem t⟩⟩
  rw [C.transport_eq_prodTransport γ hfine, prodTransport, C.prodStep_succ hfine zero_lt_one,
      prodStep_zero, Matrix.mul_one]
  rw [C.segStep_eq_step γ.continuous hfine zero_lt_one (fun t _ _ => hmem t)]
  have h0 : mkI 0 1 (Nat.zero_le 1) one_pos = 0 := by ext; simp [mkI]
  have h1 : mkI 1 1 le_rfl one_pos = 1 := by ext; simp [mkI]
  rw [h0, h1, γ.source, γ.target]

private lemma transport_refl (a : X) : C.transport (Path.refl a) = 1 := by
  rw [C.transport_of_mem_V (Path.refl a) (x := a) (fun _ => C.mem_V a)]
  exact C.step_self (C.mem_V a)

private lemma transport_trans {a b c : X} (γ₁ : Path a b) (γ₂ : Path b c) :
    C.transport (γ₁.trans γ₂) = C.transport γ₂ * C.transport γ₁ := by
  obtain ⟨n₁, hf₁⟩ := C.exists_fine γ₁ γ₁.continuous
  obtain ⟨n₂, hf₂⟩ := C.exists_fine γ₂ γ₂.continuous
  let n := n₂ * n₁
  have h1 : C.IsFine γ₁ n := C.isFine_mul hf₁ hf₂.1
  have h2 : C.IsFine γ₂ n := by
    have := C.isFine_mul hf₂ hf₁.1
    rwa [mul_comm n₁ n₂] at this
  have h12 : C.IsFine (γ₁.trans γ₂) (2 * n) := by
    refine ⟨Nat.mul_pos two_pos h1.1, fun k hk => ?_⟩
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr h1.1
    by_cases hkn : k < n
    · obtain ⟨x, hx⟩ := h1.2 k hkn
      refine ⟨x, fun t hlo hhi => ?_⟩
      have ht_le : (t : ℝ) ≤ 1 / 2 := by
        have hk1 : (k + 1 : ℝ) ≤ n := by exact_mod_cast hkn
        have : (k + 1 : ℝ) / ((2 * n : ℕ) : ℝ) ≤ 1 / 2 := by
          push_cast; rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
        exact hhi.trans this
      rw [Path.trans_apply, dif_pos ht_le]
      apply hx
      · change (k : ℝ) / n ≤ 2 * (t : ℝ)
        have hrew : (k : ℝ) / ((2 * n : ℕ) : ℝ) = ((k : ℝ) / n) / 2 := by push_cast; ring
        rw [hrew] at hlo; linarith
      · change 2 * (t : ℝ) ≤ (k + 1 : ℝ) / n
        have hrew : (k + 1 : ℝ) / ((2 * n : ℕ) : ℝ) = ((k + 1 : ℝ) / n) / 2 := by push_cast; ring
        rw [hrew] at hhi; linarith
    · have hge : n ≤ k := Nat.le_of_not_lt hkn
      have hkn2 : k - n < n := by omega
      obtain ⟨x, hx⟩ := h2.2 (k - n) hkn2
      refine ⟨x, fun t hlo hhi => ?_⟩
      have ht_ge : 1 / 2 ≤ (t : ℝ) := by
        have hnk : (n : ℝ) ≤ k := by exact_mod_cast hge
        have : 1 / 2 ≤ (k : ℝ) / ((2 * n : ℕ) : ℝ) := by
          push_cast; rw [div_le_div_iff₀ two_pos (by positivity)]; linarith
        exact this.trans hlo
      by_cases hteq : (t : ℝ) ≤ 1 / 2
      · have ht_half : (t : ℝ) = 1 / 2 := le_antisymm hteq ht_ge
        rw [Path.trans_apply, dif_pos hteq]
        have h1eq : (⟨2 * (t : ℝ), by constructor <;> linarith⟩ : unitInterval) = 1 := by
          ext; change 2 * (t : ℝ) = 1; linarith
        rw [h1eq, γ₁.target, ← γ₂.source]
        apply hx
        · change ((k - n : ℕ) : ℝ) / n ≤ 0
          have hk_eq : k = n := by
            have hk_le : (k : ℝ) / ((2 * n : ℕ) : ℝ) ≤ 1 / 2 := by linarith
            push_cast at hk_le
            have : (k : ℝ) ≤ n := by
              have := (div_le_div_iff₀ (by positivity) two_pos).mp hk_le
              linarith
            have : k ≤ n := by exact_mod_cast this
            omega
          simp [hk_eq]
        · change (0 : ℝ) ≤ ((k - n : ℕ) + 1 : ℝ) / n; positivity
      · rw [Path.trans_apply, dif_neg hteq]
        apply hx
        · change ((k - n : ℕ) : ℝ) / n ≤ 2 * (t : ℝ) - 1
          have hsub : ((k - n : ℕ) : ℝ) = (k : ℝ) - n := Nat.cast_sub hge
          have hrew : (k : ℝ) / ((2 * n : ℕ) : ℝ) = (((k : ℝ) - n) / n + 1) / 2 := by
            push_cast; field_simp [hn_r.ne']; ring
          rw [hrew] at hlo; rw [hsub]; linarith
        · change 2 * (t : ℝ) - 1 ≤ ((k - n : ℕ) + 1 : ℝ) / n
          have hsub : ((k - n : ℕ) : ℝ) = (k : ℝ) - n := Nat.cast_sub hge
          have hrew : (k + 1 : ℝ) / ((2 * n : ℕ) : ℝ) = (((k : ℝ) - n + 1) / n + 1) / 2 := by
            push_cast; field_simp [hn_r.ne']; ring
          rw [hrew] at hhi; rw [hsub]; linarith
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr h1.1
  have hval_left : ∀ k (hk : k ≤ n),
      (γ₁.trans γ₂) (mkI k (2 * n) (by omega) h12.1) = γ₁ (mkI k n hk h1.1) := by
    intro k hk
    have hle : (mkI k (2 * n) (by omega) h12.1 : ℝ) ≤ 1 / 2 := by
      change (k : ℝ) / ((2 * n : ℕ) : ℝ) ≤ 1 / 2
      push_cast; rw [div_le_div_iff₀ (by positivity) two_pos]
      have : (k : ℝ) ≤ n := by exact_mod_cast hk
      linarith
    rw [Path.trans_apply, dif_pos hle]
    congr 1; ext
    change 2 * ((k : ℝ) / ((2 * n : ℕ) : ℝ)) = (k : ℝ) / n
    push_cast; field_simp [hn_r.ne']
  have hval_right : ∀ j (hj : j ≤ n),
      (γ₁.trans γ₂) (mkI (n + j) (2 * n) (by omega) h12.1) = γ₂ (mkI j n hj h2.1) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      have hhalf : (mkI (n + 0) (2 * n) (by omega) h12.1 : ℝ) = 1 / 2 := by
        change ((n + 0 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) = 1 / 2
        push_cast; field_simp [hn_r.ne']; ring
      rw [Path.trans_apply, dif_pos hhalf.le]
      have h1e : (⟨2 * (mkI (n + 0) (2 * n) (by omega) h12.1 : ℝ),
          by constructor <;> linarith⟩ : unitInterval) = 1 := by
        ext; change 2 * _ = 1; rw [hhalf]; ring
      have h0e : mkI 0 n (Nat.zero_le n) h2.1 = 0 := by ext; simp [mkI]
      rw [h1e, γ₁.target, h0e, γ₂.source]
    · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      have hgt : ¬ ((mkI (n + j) (2 * n) (by omega) h12.1 : ℝ) ≤ 1 / 2) := by
        change ¬ (((n + j : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) ≤ 1 / 2)
        push_cast; rw [div_le_div_iff₀ (by positivity) two_pos]
        have : (0 : ℝ) < j := Nat.cast_pos.mpr hjpos
        linarith
      rw [Path.trans_apply, dif_neg hgt]
      congr 1; ext
      change 2 * (((n + j : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)) - 1 = (j : ℝ) / n
      push_cast; field_simp [hn_r.ne']; ring
  have hpart1 : ∀ k, k ≤ n →
      C.prodStep (γ₁.trans γ₂) (2 * n) h12 k = C.prodStep γ₁ n h1 k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨x, hx⟩ := h1.2 k hk
      have hseg1 := C.segStep_eq_step γ₁.continuous h1 hk hx
      have hseg12 : C.segStep (γ₁.trans γ₂) (2 * n) k h12 (by omega) =
          C.step x ((γ₁.trans γ₂) (mkI k (2 * n) (by omega) h12.1))
                   ((γ₁.trans γ₂) (mkI (k + 1) (2 * n) (by omega) h12.1)) := by
        refine C.segStep_eq_step (γ₁.trans γ₂).continuous h12 (by omega) (fun t hlo hhi => ?_)
        have ht_le : (t : ℝ) ≤ 1 / 2 := by
          have hk1 : (k + 1 : ℝ) ≤ n := by exact_mod_cast hk
          have : (k + 1 : ℝ) / ((2 * n : ℕ) : ℝ) ≤ 1 / 2 := by
            push_cast; rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
          exact hhi.trans this
        rw [Path.trans_apply, dif_pos ht_le]
        apply hx
        · change (k : ℝ) / n ≤ 2 * (t : ℝ)
          have hrew : (k : ℝ) / ((2 * n : ℕ) : ℝ) = ((k : ℝ) / n) / 2 := by push_cast; ring
          rw [hrew] at hlo; linarith
        · change 2 * (t : ℝ) ≤ (k + 1 : ℝ) / n
          have hrew : (k + 1 : ℝ) / ((2 * n : ℕ) : ℝ) = ((k + 1 : ℝ) / n) / 2 := by push_cast; ring
          rw [hrew] at hhi; linarith
      rw [C.prodStep_succ h12 (by omega), C.prodStep_succ h1 hk,
          hseg12, hval_left k (Nat.le_of_lt hk), hval_left (k + 1) hk, ← hseg1, ih (Nat.le_of_lt hk)]
  have hpart2 : ∀ j, j ≤ n →
      C.prodStep (γ₁.trans γ₂) (2 * n) h12 (n + j) =
        C.prodStep γ₂ n h2 j * C.prodStep γ₁ n h1 n := by
    intro j hj
    induction j with
    | zero =>
      simp only [Nat.add_zero, prodStep_zero, Matrix.one_mul]
      exact hpart1 n le_rfl
    | succ j ih =>
      obtain ⟨x, hx⟩ := h2.2 j hj
      have hseg2 := C.segStep_eq_step γ₂.continuous h2 hj hx
      have hseg12 : C.segStep (γ₁.trans γ₂) (2 * n) (n + j) h12 (by omega) =
          C.step x ((γ₁.trans γ₂) (mkI (n + j) (2 * n) (by omega) h12.1))
                   ((γ₁.trans γ₂) (mkI (n + j + 1) (2 * n) (by omega) h12.1)) := by
        refine C.segStep_eq_step (γ₁.trans γ₂).continuous h12 (by omega) (fun t hlo hhi => ?_)
        have ht_ge : 1 / 2 ≤ (t : ℝ) := by
          have : 1 / 2 ≤ ((n + j : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) := by
            push_cast; rw [div_le_div_iff₀ two_pos (by positivity)]
            have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
            linarith
          exact this.trans hlo
        by_cases hteq : (t : ℝ) ≤ 1 / 2
        · have ht_half : (t : ℝ) = 1 / 2 := le_antisymm hteq ht_ge
          rw [Path.trans_apply, dif_pos hteq]
          have h1e : (⟨2 * (t : ℝ), by constructor <;> linarith⟩ : unitInterval) = 1 := by
            ext; change 2 * (t : ℝ) = 1; linarith
          rw [h1e, γ₁.target, ← γ₂.source]
          apply hx
          · change (j : ℝ) / n ≤ 0
            have hj0 : j = 0 := by
              have hle' : ((n + j : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) ≤ 1 / 2 := by linarith
              push_cast at hle'
              have := (div_le_div_iff₀ (by positivity) two_pos).mp hle'
              have : (j : ℝ) ≤ 0 := by linarith
              exact_mod_cast le_antisymm this (Nat.cast_nonneg j)
            simp [hj0]
          · change (0 : ℝ) ≤ (j + 1 : ℝ) / n; positivity
        · rw [Path.trans_apply, dif_neg hteq]
          apply hx
          · change (j : ℝ) / n ≤ 2 * (t : ℝ) - 1
            have hrew : ((n + j : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) = ((j : ℝ) / n + 1) / 2 := by
              push_cast; field_simp [hn_r.ne']; ring
            rw [hrew] at hlo; linarith
          · change 2 * (t : ℝ) - 1 ≤ (j + 1 : ℝ) / n
            have hrew : (((n + j : ℕ) : ℝ) + 1) / ((2 * n : ℕ) : ℝ) = (((j : ℝ) + 1) / n + 1) / 2 := by
              push_cast; field_simp [hn_r.ne']; ring
            rw [hrew] at hhi; linarith
      have hmk : mkI (n + j + 1) (2 * n) (by omega) h12.1 =
          mkI (n + (j + 1)) (2 * n) (by omega) h12.1 := by
        ext; change ((n + j + 1 : ℕ) : ℝ) / _ = ((n + (j + 1) : ℕ) : ℝ) / _; push_cast; ring
      rw [show n + (j + 1) = (n + j) + 1 by omega,
          C.prodStep_succ h12 (by omega), C.prodStep_succ h2 hj,
          hseg12, hval_right j (Nat.le_of_lt hj), hmk, hval_right (j + 1) hj, ← hseg2,
          ih (Nat.le_of_lt hj), Matrix.mul_assoc]
  rw [C.transport_eq_prodTransport (γ₁.trans γ₂) h12,
      C.transport_eq_prodTransport γ₂ h2,
      C.transport_eq_prodTransport γ₁ h1, prodTransport, prodTransport, prodTransport]
  have h2n : C.prodStep (γ₁.trans γ₂) (2 * n) h12 (2 * n) =
      C.prodStep (γ₁.trans γ₂) (2 * n) h12 (n + n) := by congr 1; omega
  rw [h2n]
  exact hpart2 n le_rfl

private lemma transport_homotopic {a b : X} {γ₁ γ₂ : Path a b}
    (hhom : γ₁.Homotopic γ₂) : C.transport γ₁ = C.transport γ₂ := by
  obtain ⟨H⟩ := hhom
  have hcov : (Set.univ : Set (unitInterval × unitInterval)) ⊆ ⋃ x : X, H ⁻¹' C.V x := by
    intro p _; exact Set.mem_iUnion.mpr ⟨H p, C.mem_V (H p)⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun x => (C.isOpen_V x).preimage H.continuous) hcov
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hpos : (0 : ℝ) < 1 / δ := div_pos one_pos hδ
    simp only [Nat.cast_zero] at hn
    linarith
  have hinv_lt : (1 : ℝ) / (n : ℝ) < δ := by
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    rw [div_lt_iff₀ hn_r]; have := (div_lt_iff₀ hδ).mp hn; linarith
  have hcell : ∀ i j : ℕ, i < n → j < n →
      ∃ x : X, ∀ s t : unitInterval,
        (i : ℝ) / n ≤ (s : ℝ) → (s : ℝ) ≤ (i + 1 : ℝ) / n →
        (j : ℝ) / n ≤ (t : ℝ) → (t : ℝ) ≤ (j + 1 : ℝ) / n →
        H (s, t) ∈ C.V x := by
    intro i j hi hj
    let p₀ : unitInterval × unitInterval :=
      (mkI i n (Nat.le_of_lt hi) hn_pos, mkI j n (Nat.le_of_lt hj) hn_pos)
    obtain ⟨x, hx⟩ := hleb p₀ (Set.mem_univ p₀)
    refine ⟨x, fun s t hslo hshi htlo hthi => ?_⟩
    apply hx
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Subtype.dist_eq, Real.dist_eq]
      change |(s : ℝ) - (i : ℝ) / n| < δ
      rw [abs_of_nonneg (sub_nonneg.mpr hslo)]
      have : (i + 1 : ℝ) / n - (i : ℝ) / n = 1 / n := by ring
      linarith
    · rw [Subtype.dist_eq, Real.dist_eq]
      change |(t : ℝ) - (j : ℝ) / n| < δ
      rw [abs_of_nonneg (sub_nonneg.mpr htlo)]
      have : (j + 1 : ℝ) / n - (j : ℝ) / n = 1 / n := by ring
      linarith
  have hrow_fine : ∀ i (hi : i ≤ n), C.IsFine (H.eval (mkI i n hi hn_pos)) n := by
    intro i hi
    refine ⟨hn_pos, fun j hj => ?_⟩
    by_cases hilt : i < n
    · obtain ⟨x, hx⟩ := hcell i j hilt hj
      exact ⟨x, fun t htlo hthi => hx (mkI i n hi hn_pos) t le_rfl
        (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)) htlo hthi⟩
    · have hi_eq : i = n := by omega
      have hpred : n - 1 < n := Nat.sub_lt hn_pos one_pos
      obtain ⟨x, hx⟩ := hcell (n - 1) j hpred hj
      refine ⟨x, fun t htlo hthi => hx (mkI i n hi hn_pos) t ?_ ?_ htlo hthi⟩
      · change ((n - 1 : ℕ) : ℝ) / n ≤ (i : ℝ) / n
        exact div_le_div_of_nonneg_right (by exact_mod_cast (show n - 1 ≤ i by omega)) (Nat.cast_nonneg n)
      · change (i : ℝ) / n ≤ (((n - 1 : ℕ) : ℝ) + 1) / n
        have : ((n - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by rw [hi_eq, Nat.cast_sub hn_pos]; simp
        rw [this]
  have hstep_row : ∀ i (hi : i < n),
      C.prodTransport (H.eval (mkI (i + 1) n hi hn_pos)) n (hrow_fine (i + 1) hi) =
        C.prodTransport (H.eval (mkI i n (Nat.le_of_lt hi) hn_pos)) n (hrow_fine i (Nat.le_of_lt hi)) := by
    intro i hi
    let s₀ := mkI i n (Nat.le_of_lt hi) hn_pos
    let s₁ := mkI (i + 1) n hi hn_pos
    let xcell : ∀ j (hj : j < n), X := fun j hj => Classical.choose (hcell i j hi hj)
    have hxcell : ∀ j (hj : j < n) (s t : unitInterval),
        (i : ℝ) / n ≤ (s : ℝ) → (s : ℝ) ≤ (i + 1 : ℝ) / n →
        (j : ℝ) / n ≤ (t : ℝ) → (t : ℝ) ≤ (j + 1 : ℝ) / n →
        H (s, t) ∈ C.V (xcell j hj) := fun j hj => Classical.choose_spec (hcell i j hi hj)
    have hvert_indep : ∀ j (hj : j < n) (y : X),
        (∀ s : unitInterval, (i : ℝ) / n ≤ (s : ℝ) → (s : ℝ) ≤ (i + 1 : ℝ) / n →
          H (s, mkI j n (Nat.le_of_lt hj) hn_pos) ∈ C.V y) →
        C.step (xcell j hj) (H (s₀, mkI j n (Nat.le_of_lt hj) hn_pos))
                            (H (s₁, mkI j n (Nat.le_of_lt hj) hn_pos)) =
        C.step y (H (s₀, mkI j n (Nat.le_of_lt hj) hn_pos))
                 (H (s₁, mkI j n (Nat.le_of_lt hj) hn_pos)) := by
      intro j hj y hy
      have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      let a' : ℝ := (i : ℝ) / n
      let b' : ℝ := (i + 1 : ℝ) / n
      have hab : a' ≤ b' := div_le_div_of_nonneg_right (by linarith) hn_r.le
      have h0a : 0 ≤ a' := div_nonneg (Nat.cast_nonneg i) hn_r.le
      have hb1 : b' ≤ 1 := (div_le_one hn_r).mpr (by exact_mod_cast hi)
      let tj := mkI j n (Nat.le_of_lt hj) hn_pos
      let f : ℝ → X := fun r => H (Set.projIcc (0 : ℝ) 1 zero_le_one r, tj)
      have hf_cont : Continuous f := H.continuous.comp (continuous_projIcc.prodMk continuous_const)
      have hfa : f a' = H (s₀, tj) := by
        simp only [f]
        congr 2
        rw [Set.projIcc_of_mem zero_le_one ⟨h0a, hab.trans hb1⟩]
        ext; rfl
      have hfb : f b' = H (s₁, tj) := by
        simp only [f]
        congr 2
        rw [Set.projIcc_of_mem zero_le_one ⟨h0a.trans hab, hb1⟩]
        ext; simp [b', s₁, mkI]
      have hxy : ∀ r ∈ Set.Icc a' b', f r ∈ C.V (xcell j hj) ∩ C.V y := by
        intro r hr
        have hrmem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨h0a.trans hr.1, hr.2.trans hb1⟩
        have hval : (Set.projIcc (0 : ℝ) 1 zero_le_one r : ℝ) = r :=
          congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hrmem)
        exact ⟨hxcell j hj _ tj (hval.symm ▸ hr.1) (hval.symm ▸ hr.2) le_rfl
                 (div_le_div_of_nonneg_right (by linarith) hn_r.le),
               hy _ (hval.symm ▸ hr.1) (hval.symm ▸ hr.2)⟩
      simpa only [hfa, hfb] using C.step_eq_of_Icc hab hf_cont.continuousOn hxy
    have hind : ∀ j, j ≤ n →
        ∃ v : M3,
          (∀ hjn : j < n, v = C.step (xcell j hjn) (H (s₀, mkI j n (Nat.le_of_lt hjn) hn_pos))
                                                    (H (s₁, mkI j n (Nat.le_of_lt hjn) hn_pos))) ∧
          (j = n → v = 1) ∧
          v * C.prodStep (H.eval s₀) n (hrow_fine i (Nat.le_of_lt hi)) j =
            C.prodStep (H.eval s₁) n (hrow_fine (i + 1) hi) j := by
      intro j hj
      induction j with
      | zero =>
        refine ⟨1, fun h0n => ?_, fun h0 => by omega, by simp [prodStep_zero]⟩
        have ht0 : mkI 0 n (Nat.zero_le n) hn_pos = 0 := by ext; simp [mkI]
        rw [ht0, H.source s₀, H.source s₁]
        have hmem : a ∈ C.V (xcell 0 h0n) := by
          rw [← H.source s₀]
          exact hxcell 0 h0n s₀ 0 le_rfl (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
            (by simp) (by positivity)
        exact (C.step_self hmem).symm
      | succ j ih =>
        obtain ⟨v_j, hv_lt, _, hcomm_j⟩ := ih (Nat.le_of_lt hj)
        let x := xcell j hj
        let tj := mkI j n (Nat.le_of_lt hj) hn_pos
        let tj1 := mkI (j + 1) n hj hn_pos
        have hseg0 : C.segStep (H.eval s₀) n j (hrow_fine i (Nat.le_of_lt hi)) hj =
            C.step x (H (s₀, tj)) (H (s₀, tj1)) :=
          C.segStep_eq_step (H.eval s₀).continuous (hrow_fine i (Nat.le_of_lt hi)) hj
            (fun t htlo hthi => hxcell j hj s₀ t le_rfl
              (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)) htlo hthi)
        have hseg1 : C.segStep (H.eval s₁) n j (hrow_fine (i + 1) hi) hj =
            C.step x (H (s₁, tj)) (H (s₁, tj1)) :=
          C.segStep_eq_step (H.eval s₁).continuous (hrow_fine (i + 1) hi) hj
            (fun t htlo hthi => hxcell j hj s₁ t
              (div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg n))
              (by change ((i + 1 : ℕ) : ℝ) / n ≤ (i + 1 : ℝ) / n; push_cast; exact le_rfl)
              htlo hthi)
        have hvj_eq : v_j = C.step x (H (s₀, tj)) (H (s₁, tj)) := hv_lt hj
        let v_next := C.step x (H (s₀, tj1)) (H (s₁, tj1))
        have hmem01 : H (s₀, tj1) ∈ C.V x :=
          hxcell j hj s₀ tj1 le_rfl (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
            (div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg n))
            (by change ((j + 1 : ℕ) : ℝ) / n ≤ (j + 1 : ℝ) / n; push_cast; exact le_rfl)
        have hmem10 : H (s₁, tj) ∈ C.V x :=
          hxcell j hj s₁ tj
            (div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg n))
            (by change ((i + 1 : ℕ) : ℝ) / n ≤ (i + 1 : ℝ) / n; push_cast; exact le_rfl)
            le_rfl (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
        have hsquare : v_next * C.segStep (H.eval s₀) n j (hrow_fine i (Nat.le_of_lt hi)) hj =
            C.segStep (H.eval s₁) n j (hrow_fine (i + 1) hi) hj * v_j := by
          rw [hseg0, hseg1, hvj_eq]
          change C.step x (H (s₀, tj1)) (H (s₁, tj1)) * C.step x (H (s₀, tj)) (H (s₀, tj1)) =
            C.step x (H (s₁, tj)) (H (s₁, tj1)) * C.step x (H (s₀, tj)) (H (s₁, tj))
          rw [C.step_mul hmem01, C.step_mul hmem10]
        refine ⟨v_next, fun hj1lt => ?_, fun hj1eq => ?_, ?_⟩
        · exact (hvert_indep (j + 1) hj1lt x (fun s hslo hshi =>
            hxcell j hj s tj1 hslo hshi
              (div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg n))
              (by change ((j + 1 : ℕ) : ℝ) / n ≤ (j + 1 : ℝ) / n; push_cast; exact le_rfl))).symm
        · have ht1 : tj1 = 1 := by
            ext; change ((j + 1 : ℕ) : ℝ) / n = 1
            rw [hj1eq]; exact div_self (Nat.cast_ne_zero.mpr hn_pos.ne')
          change C.step x (H (s₀, tj1)) (H (s₁, tj1)) = 1
          have hmem_b : b ∈ C.V x := by
            have h1 : H (s₀, 1) ∈ C.V x := by convert hmem01 using 2; exact Prod.ext rfl ht1.symm
            rwa [H.target s₀] at h1
          rw [ht1, H.target s₀, H.target s₁]
          exact C.step_self hmem_b
        · rw [C.prodStep_succ (hrow_fine i (Nat.le_of_lt hi)) hj,
              C.prodStep_succ (hrow_fine (i + 1) hi) hj,
              ← Matrix.mul_assoc, hsquare, Matrix.mul_assoc, hcomm_j]
    obtain ⟨v_n, _, hv1, hcomm_n⟩ := hind n le_rfl
    rw [hv1 rfl, Matrix.one_mul] at hcomm_n
    exact hcomm_n.symm
  have hall : ∀ i (hi : i ≤ n),
      C.prodTransport (H.eval (mkI i n hi hn_pos)) n (hrow_fine i hi) =
        C.prodTransport (H.eval (mkI 0 n (Nat.zero_le n) hn_pos)) n (hrow_fine 0 (Nat.zero_le n)) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih => rw [hstep_row i hi, ih (Nat.le_of_lt hi)]
  have h0 : mkI 0 n (Nat.zero_le n) hn_pos = 0 := by ext; simp [mkI]
  have h1 : mkI n n le_rfl hn_pos = 1 := by
    ext; change (n : ℝ) / n = 1; exact div_self (Nat.cast_ne_zero.mpr hn_pos.ne')
  have hfn0 : C.IsFine γ₁ n := by
    have := hrow_fine 0 (Nat.zero_le n); rwa [h0, H.eval_zero] at this
  have hfn1 : C.IsFine γ₂ n := by
    have := hrow_fine n le_rfl; rwa [h1, H.eval_one] at this
  rw [C.transport_eq_prodTransport γ₁ hfn0, C.transport_eq_prodTransport γ₂ hfn1]
  have hmain := hall n le_rfl
  have heq1 : C.prodTransport γ₂ n hfn1 =
      C.prodTransport (H.eval (mkI n n le_rfl hn_pos)) n (hrow_fine n le_rfl) := by
    congr 1; rw [h1, H.eval_one]
  have heq0 : C.prodTransport γ₁ n hfn0 =
      C.prodTransport (H.eval (mkI 0 n (Nat.zero_le n) hn_pos)) n (hrow_fine 0 (Nat.zero_le n)) := by
    congr 1; rw [h0, H.eval_zero]
  rw [heq0, heq1, hmain]

private lemma path_trans_symm_homotopic {a b : X} (γ : Path a b) :
    (γ.trans γ.symm).Homotopic (Path.refl a) := by
  have hmem : ∀ s t : unitInterval, (1 - (s : ℝ)) * min (2 * (t : ℝ)) (2 - 2 * (t : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
    intro s t
    have hs0 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
    have hs1 : 1 - (s : ℝ) ≤ 1 := by linarith [s.2.1]
    have hm0 : 0 ≤ min (2 * (t : ℝ)) (2 - 2 * (t : ℝ)) :=
      le_min (by linarith [t.2.1]) (by linarith [t.2.2])
    have hm1 : min (2 * (t : ℝ)) (2 - 2 * (t : ℝ)) ≤ 1 := by
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
    exact ⟨mul_nonneg hs0 hm0, by nlinarith⟩
  refine ⟨{
    toFun := fun st => γ ⟨(1 - (st.1 : ℝ)) * min (2 * (st.2 : ℝ)) (2 - 2 * (st.2 : ℝ)), hmem st.1 st.2⟩
    continuous_toFun := γ.continuous.comp (Continuous.subtype_mk
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).min
         (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))) _)
    map_zero_left := fun t => by
      change γ ⟨(1 - (0 : ℝ)) * min (2 * (t : ℝ)) (2 - 2 * (t : ℝ)), _⟩ = (γ.trans γ.symm) t
      simp only [sub_zero, one_mul]
      rw [Path.trans_apply]
      split_ifs with ht
      · congr 1; ext; exact min_eq_left (by linarith)
      · simp only [Path.symm_apply]
        congr 1; ext
        change min (2 * (t : ℝ)) (2 - 2 * (t : ℝ)) = 1 - (2 * (t : ℝ) - 1)
        rw [min_eq_right (by linarith)]; ring
    map_one_left := fun t => by
      simp only [Set.Icc.coe_one, sub_self, zero_mul]
      exact γ.source
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · simp [γ.source]
      · simp [γ.source]
  }⟩

private lemma transport_symm_mul {a b : X} (γ : Path a b) :
    C.transport γ.symm * C.transport γ = 1 := by
  rw [← C.transport_trans, C.transport_homotopic (path_trans_symm_homotopic γ), C.transport_refl]

private lemma transport_mul_symm {a b : X} (γ : Path a b) :
    C.transport γ * C.transport γ.symm = 1 :=
  mul_eq_one_swap (C.transport_symm_mul γ)

end FlatCocycle

/-! ### Part 4: Instantiating the flat cocycle on `U6` and constructing `φ_sol` -/

private lemma exists_infty_frame :
    ∃ (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ 1) (F G : ℂ → M3),
      F 0 = 1 ∧ G 0 = 1 ∧
      (∀ w ∈ Metric.ball (0 : ℂ) δ, HasMatDerivAt F (N_mat w * F w) w) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) δ, HasMatDerivAt G (-(G w * N_mat w)) w) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) δ, G w * F w = 1 ∧ F w * G w = 1) := by
  refine exists_holomorphic_fund_mat N_mat 0 1 zero_lt_one fun i j w hw => ?_
  have hw6 : w ^ 6 ≠ 1 := by
    intro h
    have hnorm : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have h1 : ‖w ^ 6‖ = 1 := by rw [h, norm_one]
    rw [norm_pow] at h1
    have hlt : ‖w‖ ^ 6 < 1 := pow_lt_one₀ (norm_nonneg w) hnorm (by norm_num)
    linarith
  exact (differentiableAt_N_mat_entry hw6 i j).differentiableWithinAt

private lemma exists_finite_frame (z₀ : ℂ) (hz₀ : z₀ ^ 6 ≠ 1) :
    ∃ (δ : ℝ) (_ : 0 < δ) (F G : ℂ → M3),
      (∀ z ∈ Metric.ball z₀ δ, z ^ 6 ≠ 1) ∧
      F z₀ = 1 ∧ G z₀ = 1 ∧
      (∀ z ∈ Metric.ball z₀ δ, HasMatDerivAt F (M_mat z * F z) z) ∧
      (∀ z ∈ Metric.ball z₀ δ, HasMatDerivAt G (-(G z * M_mat z)) z) ∧
      (∀ z ∈ Metric.ball z₀ δ, G z * F z = 1 ∧ F z * G z = 1) := by
  have hopen : IsOpen {z : ℂ | z ^ 6 ≠ 1} := isOpen_ne.preimage (continuous_pow 6)
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
  obtain ⟨δ, hδ, hδR, F, G, hF0, hG0, hFd, hGd, hGF⟩ :=
    exists_holomorphic_fund_mat M_mat z₀ R hR fun i j z hz =>
      (differentiableAt_M_mat_entry (hRsub hz) i j).differentiableWithinAt
  exact ⟨δ, hδ, F, G, fun z hz => hRsub (Metric.ball_subset_ball hδR hz),
    hF0, hG0, hFd, hGd, hGF⟩

private noncomputable def δ_infty : ℝ := Classical.choose exists_infty_frame
private lemma δ_infty_pos : 0 < δ_infty := (Classical.choose_spec exists_infty_frame).1
private lemma δ_infty_le_one : δ_infty ≤ 1 := (Classical.choose_spec exists_infty_frame).2.1
private noncomputable def F_infty : ℂ → M3 :=
  Classical.choose (Classical.choose_spec exists_infty_frame).2.2
private noncomputable def G_infty : ℂ → M3 :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec exists_infty_frame).2.2)

private lemma FG_infty_spec :
    F_infty 0 = 1 ∧ G_infty 0 = 1 ∧
    (∀ w ∈ Metric.ball (0 : ℂ) δ_infty, HasMatDerivAt F_infty (N_mat w * F_infty w) w) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) δ_infty, HasMatDerivAt G_infty (-(G_infty w * N_mat w)) w) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) δ_infty, G_infty w * F_infty w = 1 ∧ F_infty w * G_infty w = 1) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec exists_infty_frame).2.2)

private noncomputable def δ_fin (z₀ : ℂ) (hz₀ : z₀ ^ 6 ≠ 1) : ℝ :=
  Classical.choose (exists_finite_frame z₀ hz₀)

private lemma δ_fin_pos (z₀ : ℂ) (hz₀ : z₀ ^ 6 ≠ 1) : 0 < δ_fin z₀ hz₀ :=
  (Classical.choose_spec (exists_finite_frame z₀ hz₀)).1

private noncomputable def F_fin (z₀ : ℂ) (hz₀ : z₀ ^ 6 ≠ 1) : ℂ → M3 :=
  Classical.choose (Classical.choose_spec (exists_finite_frame z₀ hz₀)).2

private noncomputable def G_fin (z₀ : ℂ) (hz₀ : z₀ ^ 6 ≠ 1) : ℂ → M3 :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_finite_frame z₀ hz₀)).2)

private lemma FG_fin_spec (z₀ : ℂ) (hz₀ : z₀ ^ 6 ≠ 1) :
    (∀ z ∈ Metric.ball z₀ (δ_fin z₀ hz₀), z ^ 6 ≠ 1) ∧
    F_fin z₀ hz₀ z₀ = 1 ∧ G_fin z₀ hz₀ z₀ = 1 ∧
    (∀ z ∈ Metric.ball z₀ (δ_fin z₀ hz₀), HasMatDerivAt (F_fin z₀ hz₀) (M_mat z * F_fin z₀ hz₀ z) z) ∧
    (∀ z ∈ Metric.ball z₀ (δ_fin z₀ hz₀), HasMatDerivAt (G_fin z₀ hz₀) (-(G_fin z₀ hz₀ z * M_mat z)) z) ∧
    (∀ z ∈ Metric.ball z₀ (δ_fin z₀ hz₀), G_fin z₀ hz₀ z * F_fin z₀ hz₀ z = 1 ∧ F_fin z₀ hz₀ z * G_fin z₀ hz₀ z = 1) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (exists_finite_frame z₀ hz₀)).2)

private lemma isOpen_invChart_ball (r : ℝ) (hr : 0 < r) :
    IsOpen (invChart '' Metric.ball (0 : ℂ) r) := by
  have heq : invChart '' Metric.ball (0 : ℂ) r =
      (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) r⁻¹)ᶜ := by
    ext p
    cases p with
    | infty =>
      simp only [Set.mem_image, Set.mem_compl_iff, not_exists, not_and]
      constructor
      · intro _ z _ h; exact OnePoint.coe_ne_infty z h
      · intro _; exact ⟨0, Metric.mem_ball_self hr, by simp [invChart]⟩
    | coe z =>
      simp only [Set.mem_image, Set.mem_compl_iff, OnePoint.coe_eq_coe, Metric.mem_ball,
        Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨w, hw, hweq⟩ ⟨z', hz', rfl⟩
        by_cases hw0 : w = 0
        · simp [invChart, hw0] at hweq
        · simp only [invChart, if_neg hw0, OnePoint.coe_eq_coe] at hweq
          subst hweq
          have hgt : r⁻¹ < ‖w⁻¹‖ := by
            rw [norm_inv]; exact inv_strictAnti₀ (norm_pos_iff.mpr hw0) hw
          linarith
      · intro hnot
        have hzgt : r⁻¹ < ‖z‖ := by
          by_contra hle; push Not at hle; exact hnot ⟨z, hle, rfl⟩
        have hz0 : z ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hzgt; linarith [inv_pos.mpr hr]
        refine ⟨z⁻¹, ?_, ?_⟩
        · rw [norm_inv, ← inv_inv r]
          exact inv_strictAnti₀ (inv_pos.mpr hr) hzgt
        · simp [invChart, inv_ne_zero hz0]
  rw [heq, OnePoint.isOpen_compl_image_coe]
  exact ⟨Metric.isClosed_closedBall, isCompact_closedBall (0 : ℂ) r⁻¹⟩

private noncomputable def odeV (x : U6) : Set U6 :=
  match x.1 with
  | OnePoint.infty => Subtype.val ⁻¹' (invChart '' Metric.ball (0 : ℂ) δ_infty)
  | (z₀ : ℂ) =>
      if hz₀ : z₀ ^ 6 ≠ 1 then
        Subtype.val ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball z₀ (δ_fin z₀ hz₀))
      else ∅

private noncomputable def odeΦ (x p : U6) : M3 :=
  match x.1 with
  | OnePoint.infty =>
      match p.1 with
      | OnePoint.infty => F_infty 0
      | (z : ℂ) => H_gauge z⁻¹ * F_infty z⁻¹
  | (z₀ : ℂ) =>
      if hz₀ : z₀ ^ 6 ≠ 1 then
        match p.1 with
        | OnePoint.infty => 1
        | (z : ℂ) => F_fin z₀ hz₀ z
      else 1

private noncomputable def odeΨ (x p : U6) : M3 :=
  match x.1 with
  | OnePoint.infty =>
      match p.1 with
      | OnePoint.infty => G_infty 0
      | (z : ℂ) => G_infty z⁻¹ * H_gauge_inv z⁻¹
  | (z₀ : ℂ) =>
      if hz₀ : z₀ ^ 6 ≠ 1 then
        match p.1 with
        | OnePoint.infty => 1
        | (z : ℂ) => G_fin z₀ hz₀ z
      else 1

private lemma mem_odeV_infty_coe {p : U6} {z : ℂ} (hp : p.1 = (z : OnePoint ℂ))
    (hmem : p ∈ odeV infty_U6) : z ≠ 0 ∧ z⁻¹ ∈ Metric.ball (0 : ℂ) δ_infty := by
  simp only [odeV, infty_U6, Set.mem_preimage, hp] at hmem
  obtain ⟨w, hw, hweq⟩ := hmem
  by_cases hw0 : w = 0
  · simp [invChart, hw0] at hweq
  · simp only [invChart, if_neg hw0, OnePoint.coe_eq_coe] at hweq
    subst hweq
    exact ⟨inv_ne_zero hw0, by simpa using hw⟩

private lemma norm_gt_inv_δ_infty {z : ℂ} (hz0 : z ≠ 0) (hz : z⁻¹ ∈ Metric.ball (0 : ℂ) δ_infty) :
    δ_infty⁻¹ < ‖z‖ := by
  have hlt : ‖z‖⁻¹ < δ_infty := by simpa [Metric.mem_ball, dist_zero_right, norm_inv] using hz
  have h := inv_strictAnti₀ (inv_pos.mpr (norm_pos_iff.mpr hz0)) hlt
  simpa [inv_inv] using h

private lemma inv_mem_ball_δ_infty {z : ℂ} (hz : δ_infty⁻¹ < ‖z‖) :
    z ≠ 0 ∧ z⁻¹ ∈ Metric.ball (0 : ℂ) δ_infty := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; linarith [inv_pos.mpr δ_infty_pos]
  refine ⟨hz0, ?_⟩
  rw [Metric.mem_ball, dist_zero_right, norm_inv, ← inv_inv δ_infty]
  exact inv_strictAnti₀ (inv_pos.mpr δ_infty_pos) hz

private lemma odeCocycle_loc_const_aux {U : Set ℂ} (hU : IsOpen U) {A B : ℂ → M3}
    (hA : ∀ z ∈ U, HasMatDerivAt A (M_mat z * A z) z)
    (hB : ∀ z ∈ U, HasMatDerivAt B (-(B z * M_mat z)) z)
    {z : ℂ} (hz : z ∈ U) :
    ∃ r > 0, Metric.ball z r ⊆ U ∧ ∀ w ∈ Metric.ball z r, B w * A w = B z * A z := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU z hz
  refine ⟨r, hr, hsub, fun w hw => ?_⟩
  ext i j
  refine Metric.isOpen_ball.is_const_of_deriv_eq_zero (f := fun t => (B t * A t) i j)
    (convex_ball z r).isPreconnected ?_ ?_ hw (Metric.mem_ball_self hr)
  · intro t ht
    exact ((hasMatDerivAt_mul (hB t (hsub ht)) (hA t (hsub ht))) i j).differentiableAt.differentiableWithinAt
  · intro t ht
    have hd := hasMatDerivAt_mul (hB t (hsub ht)) (hA t (hsub ht)) i j
    have h0 : (-(B t * M_mat t) * A t + B t * (M_mat t * A t)) i j = 0 := by
      have : -(B t * M_mat t) * A t + B t * (M_mat t * A t) = 0 := by
        rw [neg_mul, Matrix.mul_assoc, neg_add_cancel]
      rw [this]; rfl
    rw [h0] at hd
    exact hd.deriv

private noncomputable def odeCocycle : FlatCocycle U6 where
  V := odeV
  isOpen_V := fun x => by
    rcases x with ⟨px, hpx⟩
    cases px with
    | infty =>
      exact (isOpen_invChart_ball δ_infty δ_infty_pos).preimage continuous_subtype_val
    | coe z₀ =>
      have hz₀ : z₀ ^ 6 ≠ 1 := (mem_U6_coe_iff z₀).mp hpx
      simp only [odeV, dif_pos hz₀]
      exact (OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball).preimage continuous_subtype_val
  mem_V := fun x => by
    rcases x with ⟨px, hpx⟩
    cases px with
    | infty =>
      simp only [odeV, Set.mem_preimage]
      exact ⟨0, Metric.mem_ball_self δ_infty_pos, by simp [invChart]⟩
    | coe z₀ =>
      have hz₀ : z₀ ^ 6 ≠ 1 := (mem_U6_coe_iff z₀).mp hpx
      simp only [odeV, dif_pos hz₀, Set.mem_preimage]
      exact ⟨z₀, Metric.mem_ball_self (δ_fin_pos z₀ hz₀), rfl⟩
  Φ := odeΦ
  Ψ := odeΨ
  mul_inv := fun x p hp => by
    rcases x with ⟨px, hpx⟩
    cases px with
    | infty =>
      rcases p with ⟨pp, hpp⟩
      cases pp with
      | infty =>
        simp only [odeΦ, odeΨ]
        exact (FG_infty_spec.2.2.2.2 0 (Metric.mem_ball_self δ_infty_pos)).2
      | coe z =>
        have ⟨hz0, hzin⟩ := mem_odeV_infty_coe (p := ⟨(z : OnePoint ℂ), hpp⟩) rfl hp
        simp only [odeΦ, odeΨ]
        have hFG := (FG_infty_spec.2.2.2.2 z⁻¹ hzin).2
        calc (H_gauge z⁻¹ * F_infty z⁻¹) * (G_infty z⁻¹ * H_gauge_inv z⁻¹)
            = H_gauge z⁻¹ * (F_infty z⁻¹ * G_infty z⁻¹) * H_gauge_inv z⁻¹ := by
                simp only [Matrix.mul_assoc]
          _ = H_gauge z⁻¹ * H_gauge_inv z⁻¹ := by rw [hFG, Matrix.mul_one]
          _ = 1 := H_gauge_mul_inv (inv_ne_zero hz0)
    | coe z₀ =>
      have hz₀ : z₀ ^ 6 ≠ 1 := (mem_U6_coe_iff z₀).mp hpx
      simp only [odeV, dif_pos hz₀, Set.mem_preimage] at hp
      obtain ⟨z, hz, hpz⟩ := hp
      rcases p with ⟨pp, hpp⟩
      dsimp only at hpz; subst hpz
      simp only [odeΦ, odeΨ, dif_pos hz₀]
      exact ((FG_fin_spec z₀ hz₀).2.2.2.2.2 z hz).2
  inv_mul := fun x p hp => by
    rcases x with ⟨px, hpx⟩
    cases px with
    | infty =>
      rcases p with ⟨pp, hpp⟩
      cases pp with
      | infty =>
        simp only [odeΦ, odeΨ]
        exact (FG_infty_spec.2.2.2.2 0 (Metric.mem_ball_self δ_infty_pos)).1
      | coe z =>
        have ⟨hz0, hzin⟩ := mem_odeV_infty_coe (p := ⟨(z : OnePoint ℂ), hpp⟩) rfl hp
        simp only [odeΦ, odeΨ]
        have hGF := (FG_infty_spec.2.2.2.2 z⁻¹ hzin).1
        calc (G_infty z⁻¹ * H_gauge_inv z⁻¹) * (H_gauge z⁻¹ * F_infty z⁻¹)
            = G_infty z⁻¹ * (H_gauge_inv z⁻¹ * H_gauge z⁻¹) * F_infty z⁻¹ := by
                simp only [Matrix.mul_assoc]
          _ = G_infty z⁻¹ * F_infty z⁻¹ := by rw [H_gauge_inv_mul (inv_ne_zero hz0), Matrix.mul_one]
          _ = 1 := hGF
    | coe z₀ =>
      have hz₀ : z₀ ^ 6 ≠ 1 := (mem_U6_coe_iff z₀).mp hpx
      simp only [odeV, dif_pos hz₀, Set.mem_preimage] at hp
      obtain ⟨z, hz, hpz⟩ := hp
      rcases p with ⟨pp, hpp⟩
      dsimp only at hpz; subst hpz
      simp only [odeΦ, odeΨ, dif_pos hz₀]
      exact ((FG_fin_spec z₀ hz₀).2.2.2.2.2 z hz).1
  loc_const := fun x y p ⟨hpx_mem, hpy_mem⟩ => by
    rcases x with ⟨px, hpx⟩
    rcases y with ⟨py, hpy⟩
    cases px with
    | infty =>
      cases py with
      | infty =>
        refine ⟨odeV infty_U6, (isOpen_invChart_ball δ_infty δ_infty_pos).preimage continuous_subtype_val,
          hpx_mem, fun q hq => ⟨hq, hq⟩, fun q hq => ?_⟩
        have h1 : ∀ r ∈ odeV infty_U6, odeΨ infty_U6 r * odeΦ infty_U6 r = 1 := by
          intro r hr
          rcases r with ⟨pr, hpr⟩
          cases pr with
          | infty =>
            simp only [odeΨ, odeΦ]
            exact (FG_infty_spec.2.2.2.2 0 (Metric.mem_ball_self δ_infty_pos)).1
          | coe z =>
            have ⟨hz0, hzin⟩ := mem_odeV_infty_coe (p := ⟨(z : OnePoint ℂ), hpr⟩) rfl hr
            simp only [odeΨ, odeΦ]
            calc (G_infty z⁻¹ * H_gauge_inv z⁻¹) * (H_gauge z⁻¹ * F_infty z⁻¹)
                = G_infty z⁻¹ * (H_gauge_inv z⁻¹ * H_gauge z⁻¹) * F_infty z⁻¹ := by
                    simp only [Matrix.mul_assoc]
              _ = G_infty z⁻¹ * F_infty z⁻¹ := by rw [H_gauge_inv_mul (inv_ne_zero hz0), Matrix.mul_one]
              _ = 1 := (FG_infty_spec.2.2.2.2 z⁻¹ hzin).1
        change odeΨ infty_U6 q * odeΦ infty_U6 q = odeΨ infty_U6 p * odeΦ infty_U6 p
        rw [h1 q hq, h1 p hpx_mem]
      | coe zy =>
        have hzy : zy ^ 6 ≠ 1 := (mem_U6_coe_iff zy).mp hpy
        simp only [odeV, dif_pos hzy, Set.mem_preimage] at hpy_mem
        obtain ⟨zp, hzp_ball, hpz⟩ := hpy_mem
        rcases p with ⟨pp, hpp⟩
        dsimp only at hpz; subst hpz
        have ⟨hzp0, hzp_inv⟩ := mem_odeV_infty_coe (p := ⟨(zp : OnePoint ℂ), hpp⟩) rfl hpx_mem
        let W' : Set ℂ := Metric.ball zy (δ_fin zy hzy) ∩ {z : ℂ | δ_infty⁻¹ < ‖z‖}
        have hW'open : IsOpen W' :=
          Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
        have hzpW' : zp ∈ W' := ⟨hzp_ball, norm_gt_inv_δ_infty hzp0 hzp_inv⟩
        obtain ⟨r, hr, hrsub, hconst⟩ := odeCocycle_loc_const_aux hW'open
          (A := fun z => H_gauge z⁻¹ * F_infty z⁻¹)
          (B := G_fin zy hzy)
          (fun z hz => by
            have ⟨hz0, hzin⟩ := inv_mem_ball_δ_infty hz.2
            exact hasMatDerivAt_H_gauge_comp_inv_mul hz0 ((FG_fin_spec zy hzy).1 z hz.1)
              (FG_infty_spec.2.2.1 z⁻¹ hzin))
          (fun z hz => (FG_fin_spec zy hzy).2.2.2.2.1 z hz.1)
          hzpW'
        refine ⟨Subtype.val ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball zp r),
          (OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball).preimage continuous_subtype_val,
          ⟨zp, Metric.mem_ball_self hr, rfl⟩, ?_, ?_⟩
        · rintro q ⟨zq, hzq, hqz⟩
          have hzqW' := hrsub hzq
          have ⟨hzq0, hzqinv⟩ := inv_mem_ball_δ_infty hzqW'.2
          constructor
          · simp only [odeV, Set.mem_preimage]
            exact ⟨zq⁻¹, hzqinv, by simp [invChart, inv_ne_zero hzq0, hqz]⟩
          · simp only [odeV, dif_pos hzy, Set.mem_preimage]
            exact ⟨zq, hzqW'.1, hqz⟩
        · rintro q ⟨zq, hzq, hqz⟩
          rcases q with ⟨pq, hpq⟩
          dsimp only at hqz; subst hqz
          simp only [odeΨ, odeΦ, dif_pos hzy]
          exact hconst zq hzq
    | coe zx =>
      have hzx : zx ^ 6 ≠ 1 := (mem_U6_coe_iff zx).mp hpx
      simp only [odeV, dif_pos hzx, Set.mem_preimage] at hpx_mem
      obtain ⟨zp, hzp_ball, hpz⟩ := hpx_mem
      rcases p with ⟨pp, hpp⟩
      dsimp only at hpz; subst hpz
      cases py with
      | infty =>
        have ⟨hzp0, hzp_inv⟩ := mem_odeV_infty_coe (p := ⟨(zp : OnePoint ℂ), hpp⟩) rfl hpy_mem
        let W' : Set ℂ := Metric.ball zx (δ_fin zx hzx) ∩ {z : ℂ | δ_infty⁻¹ < ‖z‖}
        have hW'open : IsOpen W' :=
          Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
        have hzpW' : zp ∈ W' := ⟨hzp_ball, norm_gt_inv_δ_infty hzp0 hzp_inv⟩
        obtain ⟨r, hr, hrsub, hconst⟩ := odeCocycle_loc_const_aux hW'open
          (A := fun z => H_gauge z⁻¹ * F_infty z⁻¹)
          (B := G_fin zx hzx)
          (fun z hz => by
            have ⟨hz0, hzin⟩ := inv_mem_ball_δ_infty hz.2
            exact hasMatDerivAt_H_gauge_comp_inv_mul hz0 ((FG_fin_spec zx hzx).1 z hz.1)
              (FG_infty_spec.2.2.1 z⁻¹ hzin))
          (fun z hz => (FG_fin_spec zx hzx).2.2.2.2.1 z hz.1)
          hzpW'
        refine ⟨Subtype.val ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball zp r),
          (OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball).preimage continuous_subtype_val,
          ⟨zp, Metric.mem_ball_self hr, rfl⟩, ?_, ?_⟩
        · rintro q ⟨zq, hzq, hqz⟩
          have hzqW' := hrsub hzq
          have ⟨hzq0, hzqinv⟩ := inv_mem_ball_δ_infty hzqW'.2
          constructor
          · simp only [odeV, dif_pos hzx, Set.mem_preimage]
            exact ⟨zq, hzqW'.1, hqz⟩
          · simp only [odeV, Set.mem_preimage]
            exact ⟨zq⁻¹, hzqinv, by simp [invChart, inv_ne_zero hzq0, hqz]⟩
        · rintro q ⟨zq, hzq, hqz⟩
          rcases q with ⟨pq, hpq⟩
          dsimp only at hqz; subst hqz
          have hzqW' := hrsub hzq
          simp only [odeΨ, odeΦ, dif_pos hzx]
          let A : ℂ → M3 := fun z => G_fin zx hzx z * (H_gauge z⁻¹ * F_infty z⁻¹)
          let B : ℂ → M3 := fun z => (G_infty z⁻¹ * H_gauge_inv z⁻¹) * F_fin zx hzx z
          have hBA : ∀ z ∈ W', B z * A z = 1 := by
            intro z hz
            have ⟨hz0, hzin⟩ := inv_mem_ball_δ_infty hz.2
            simp only [A, B]
            calc (G_infty z⁻¹ * H_gauge_inv z⁻¹) * F_fin zx hzx z *
                  (G_fin zx hzx z * (H_gauge z⁻¹ * F_infty z⁻¹))
                = G_infty z⁻¹ * H_gauge_inv z⁻¹ * (F_fin zx hzx z * G_fin zx hzx z) *
                  H_gauge z⁻¹ * F_infty z⁻¹ := by simp only [Matrix.mul_assoc]
              _ = G_infty z⁻¹ * (H_gauge_inv z⁻¹ * H_gauge z⁻¹) * F_infty z⁻¹ := by
                  rw [((FG_fin_spec zx hzx).2.2.2.2.2 z hz.1).2, Matrix.mul_one]
                  simp only [Matrix.mul_assoc]
              _ = G_infty z⁻¹ * F_infty z⁻¹ := by
                  rw [H_gauge_inv_mul (inv_ne_zero hz0), Matrix.mul_one]
              _ = 1 := (FG_infty_spec.2.2.2.2 z⁻¹ hzin).1
          have hAB : A zp * B zp = 1 := mul_eq_one_swap (hBA zp hzpW')
          have hAq : A zq = A zp := hconst zq hzq
          have h1 : B zq * (A zp * B zp) = (B zq * A zq) * B zp := by
            rw [← hAq]
            exact (Matrix.mul_assoc (B zq) (A zq) (B zp)).symm
          rw [hAB, Matrix.mul_one, hBA zq hzqW', Matrix.one_mul] at h1
          exact h1
      | coe zy =>
        have hzy : zy ^ 6 ≠ 1 := (mem_U6_coe_iff zy).mp hpy
        simp only [odeV, dif_pos hzy, Set.mem_preimage] at hpy_mem
        obtain ⟨zp', hzp'_ball, hpz'⟩ := hpy_mem
        have hzp_eq : zp' = zp := OnePoint.coe_eq_coe.mp hpz'
        subst hzp_eq
        let W' : Set ℂ := Metric.ball zx (δ_fin zx hzx) ∩ Metric.ball zy (δ_fin zy hzy)
        obtain ⟨r, hr, hrsub, hconst⟩ := odeCocycle_loc_const_aux
          (Metric.isOpen_ball.inter Metric.isOpen_ball)
          (A := F_fin zx hzx) (B := G_fin zy hzy)
          (fun z hz => (FG_fin_spec zx hzx).2.2.2.1 z hz.1)
          (fun z hz => (FG_fin_spec zy hzy).2.2.2.2.1 z hz.2)
          ⟨hzp_ball, hzp'_ball⟩
        refine ⟨Subtype.val ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' Metric.ball zp' r),
          (OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball).preimage continuous_subtype_val,
          ⟨zp', Metric.mem_ball_self hr, rfl⟩, ?_, ?_⟩
        · rintro q ⟨zq, hzq, hqz⟩
          have hzqW' := hrsub hzq
          constructor
          · simp only [odeV, dif_pos hzx, Set.mem_preimage]; exact ⟨zq, hzqW'.1, hqz⟩
          · simp only [odeV, dif_pos hzy, Set.mem_preimage]; exact ⟨zq, hzqW'.2, hqz⟩
        · rintro q ⟨zq, hzq, hqz⟩
          rcases q with ⟨pq, hpq⟩
          dsimp only at hqz; subst hqz
          simp only [odeΨ, odeΦ, dif_pos hzx, dif_pos hzy]
          exact hconst zq hzq

private lemma convex_seg_mem_ball {c a b : ℂ} {r : ℝ} (ha : a ∈ Metric.ball c r)
    (hb : b ∈ Metric.ball c r) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    a + t • (b - a) ∈ Metric.ball c r := by
  have h := (convex_ball c r) ha hb (sub_nonneg.mpr ht1) ht0 (by ring)
  convert h using 1
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring

private lemma radialPath_homotopic_trans {z₁ z₂ z : ℂ} {r : ℝ}
    (hball : ∀ w ∈ Metric.ball z₁ r, ∀ j : Fin 6, w ≠ u6 j)
    (hz₁ : z₁ ∈ Metric.ball z₁ r) (hz₂ : z₂ ∈ Metric.ball z₁ r) (hz : z ∈ Metric.ball z₁ r)
    {ε : ℝ} (hεsub : Metric.ball z₂ ε ⊆ Metric.ball z₁ r)
    (hz₂' : z₂ ∈ Metric.ball z₂ ε) (hz' : z ∈ Metric.ball z₂ ε) :
    (radialPath hball hz₁ hz).Homotopic
      ((radialPath hball hz₁ hz₂).trans
        (radialPath (fun w hw => hball w (hεsub hw)) hz₂' hz')) := by
  let c₁ : unitInterval → ℂ := fun t => z₁ + (t : ℝ) • (z - z₁)
  let c₂ : unitInterval → ℂ := fun t =>
    if (t : ℝ) ≤ 1 / 2 then z₁ + (2 * (t : ℝ)) • (z₂ - z₁)
    else z₂ + (2 * (t : ℝ) - 1) • (z - z₂)
  have hc₁_cont : Continuous c₁ :=
    continuous_const.add (continuous_subtype_val.smul continuous_const)
  have hc₂_cont : Continuous c₂ :=
    Continuous.if_le
      (continuous_const.add ((continuous_const.mul continuous_subtype_val).smul continuous_const))
      (continuous_const.add (((continuous_const.mul continuous_subtype_val).sub continuous_const).smul continuous_const))
      continuous_subtype_val continuous_const
      (fun t ht => by
        have ht' : (t : ℝ) = 1 / 2 := ht
        rw [ht']; norm_num)
  have hc₁_mem : ∀ t, c₁ t ∈ Metric.ball z₁ r := fun t =>
    convex_seg_mem_ball hz₁ hz t.2.1 t.2.2
  have hc₂_mem : ∀ t, c₂ t ∈ Metric.ball z₁ r := fun t => by
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [c₂, if_pos ht]
      exact convex_seg_mem_ball hz₁ hz₂ (by linarith [t.2.1]) (by linarith)
    · simp only [c₂, if_neg ht]
      exact convex_seg_mem_ball hz₂ hz (by linarith) (by linarith [t.2.2])
  refine ⟨{
    toFun := fun st =>
      ⟨(((1 - (st.1 : ℝ)) • c₁ st.2 + (st.1 : ℝ) • c₂ st.2 : ℂ) : OnePoint ℂ), fun j hj => by
        have hmem := (convex_ball z₁ r) (hc₁_mem st.2) (hc₂_mem st.2)
          (sub_nonneg.mpr st.1.2.2) st.1.2.1 (by ring)
        exact hball _ hmem j (OnePoint.coe_eq_coe.mp hj)⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      exact OnePoint.continuous_coe.comp
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (hc₁_cont.comp continuous_snd)).add
         ((continuous_subtype_val.comp continuous_fst).smul
            (hc₂_cont.comp continuous_snd)))
    map_zero_left := fun t => by ext; simp [radialPath, c₁]
    map_one_left := fun t => by
      change (⟨(((1 - (1 : ℝ)) • c₁ t + (1 : ℝ) • c₂ t : ℂ) : OnePoint ℂ), _⟩ : U6) =
        ((radialPath hball hz₁ hz₂).trans (radialPath (fun w hw => hball w (hεsub hw)) hz₂' hz')) t
      ext
      rw [Path.trans_apply]
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · rw [dif_pos ht]; simp only [c₂, if_pos ht]; simp [radialPath]
      · rw [dif_neg ht]; simp only [c₂, if_neg ht]; simp [radialPath]
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · ext
        change (((1 - (s : ℝ)) • c₁ 0 + (s : ℝ) • c₂ 0 : ℂ) : OnePoint ℂ) = ((z₁ + (0 : ℝ) • (z - z₁) : ℂ) : OnePoint ℂ)
        congr 1
        simp only [c₁, c₂, Set.Icc.coe_zero, zero_smul, add_zero, mul_zero,
          show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, Complex.real_smul, Complex.ofReal_sub,
          Complex.ofReal_one, Complex.ofReal_zero]
        ring
      · ext
        change (((1 - (s : ℝ)) • c₁ 1 + (s : ℝ) • c₂ 1 : ℂ) : OnePoint ℂ) = ((z₁ + (1 : ℝ) • (z - z₁) : ℂ) : OnePoint ℂ)
        congr 1
        simp only [c₁, c₂, Set.Icc.coe_one, one_smul, add_sub_cancel, mul_one,
          show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte, Complex.real_smul, Complex.ofReal_sub,
          Complex.ofReal_one]
        norm_num; ring
  }⟩

private lemma continuous_invChart : Continuous invChart := by
  rw [continuous_iff_continuousAt]
  intro w₀
  by_cases hw₀ : w₀ = 0
  · subst hw₀
    rw [ContinuousAt, invChart, if_pos rfl, Filter.Tendsto, OnePoint.le_nhds_infty]
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    let r : ℝ := (max R 0 + 1)⁻¹
    have hr : 0 < r := inv_pos.mpr (by linarith [le_max_right R 0])
    rw [Filter.mem_map]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with w hw
    by_cases hw0 : w = 0
    · simp [invChart, hw0, OnePoint.coe_ne_infty]
    · simp only [Set.mem_preimage, invChart, if_neg hw0]
      left
      refine ⟨w⁻¹, ?_, rfl⟩
      intro hmem
      have hle : ‖w⁻¹‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
      have hwlt : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hgt : max R 0 + 1 < ‖w‖⁻¹ := by
        rw [← inv_inv (max R 0 + 1)]
        exact inv_strictAnti₀ hwpos hwlt
      rw [norm_inv] at hle
      linarith [le_max_left R 0]
  · have hev : invChart =ᶠ[𝓝 w₀] fun w : ℂ => ((w⁻¹ : ℂ) : OnePoint ℂ) := by
      filter_upwards [isOpen_ne.mem_nhds hw₀] with w hw
      simp [invChart, hw]
    exact (OnePoint.continuous_coe.continuousAt.comp
      (continuousAt_inv₀ hw₀)).congr hev.symm

private lemma invRadialPath_homotopic_trans {r : ℝ} (hr : 0 < r) (hu : ∀ j : Fin 6, ‖u6 j‖ < r⁻¹)
    {w₂ w : ℂ} (hw₂ : w₂ ∈ Metric.ball (0 : ℂ) r) (hw : w ∈ Metric.ball (0 : ℂ) r)
    {ε : ℝ} (hε : 0 < ε) (hεsub : Metric.ball w₂ ε ⊆ Metric.ball (0 : ℂ) r \ {0})
    (hw' : w ∈ Metric.ball w₂ ε) :
    ∃ (seg : Path (⟨invChart w₂, fun j h => by
        have hw₂0 : w₂ ≠ 0 := (hεsub (Metric.mem_ball_self hε)).2
        simp only [invChart, if_neg hw₂0, OnePoint.coe_eq_coe] at h
        have hlt : ‖w₂‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw₂
        have hgt : r⁻¹ < ‖w₂⁻¹‖ := by rw [norm_inv]; exact inv_strictAnti₀ (norm_pos_iff.mpr hw₂0) hlt
        rw [h] at hgt; linarith [hu j]⟩ : U6)
      (⟨invChart w, fun j h => by
        have hw0 : w ≠ 0 := (hεsub hw').2
        simp only [invChart, if_neg hw0, OnePoint.coe_eq_coe] at h
        have hlt : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
        have hgt : r⁻¹ < ‖w⁻¹‖ := by rw [norm_inv]; exact inv_strictAnti₀ (norm_pos_iff.mpr hw0) hlt
        rw [h] at hgt; linarith [hu j]⟩ : U6)),
      (∀ t : unitInterval, (seg t).1 = invChart (w₂ + (t : ℝ) • (w - w₂)) ∧
        w₂ + (t : ℝ) • (w - w₂) ∈ Metric.ball w₂ ε) ∧
      (invRadialPath hr hu hw).Homotopic ((invRadialPath hr hu hw₂).trans seg) := by
  let p₂ : U6 := ⟨invChart w₂, fun j h => by
    have hw₂0 : w₂ ≠ 0 := (hεsub (Metric.mem_ball_self hε)).2
    simp only [invChart, if_neg hw₂0, OnePoint.coe_eq_coe] at h
    have hlt : ‖w₂‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw₂
    have hgt : r⁻¹ < ‖w₂⁻¹‖ := by rw [norm_inv]; exact inv_strictAnti₀ (norm_pos_iff.mpr hw₂0) hlt
    rw [h] at hgt; linarith [hu j]⟩
  let pw : U6 := ⟨invChart w, fun j h => by
    have hw0 : w ≠ 0 := (hεsub hw').2
    simp only [invChart, if_neg hw0, OnePoint.coe_eq_coe] at h
    have hlt : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hgt : r⁻¹ < ‖w⁻¹‖ := by rw [norm_inv]; exact inv_strictAnti₀ (norm_pos_iff.mpr hw0) hlt
    rw [h] at hgt; linarith [hu j]⟩
  let seg : Path p₂ pw := {
    toFun := fun t =>
      ⟨invChart (w₂ + (t : ℝ) • (w - w₂)), fun j h => by
        have hmem := convex_seg_mem_ball (Metric.mem_ball_self hε) hw' t.2.1 t.2.2
        have hne0 : w₂ + (t : ℝ) • (w - w₂) ≠ 0 := (hεsub hmem).2
        simp only [invChart, if_neg hne0, OnePoint.coe_eq_coe] at h
        have hlt : ‖w₂ + (t : ℝ) • (w - w₂)‖ < r := by
          simpa [Metric.mem_ball, dist_zero_right] using (hεsub hmem).1
        have hgt : r⁻¹ < ‖(w₂ + (t : ℝ) • (w - w₂))⁻¹‖ := by
          rw [norm_inv]; exact inv_strictAnti₀ (norm_pos_iff.mpr hne0) hlt
        rw [h] at hgt; linarith [hu j]⟩
    continuous_toFun := Continuous.subtype_mk
      (continuous_invChart.comp (continuous_const.add (continuous_subtype_val.smul continuous_const))) _
    source' := by ext; simp [p₂]
    target' := by ext; simp [pw] }
  refine ⟨seg, fun t => ⟨rfl, convex_seg_mem_ball (Metric.mem_ball_self hε) hw' t.2.1 t.2.2⟩, ?_⟩
  let c₁ : unitInterval → ℂ := fun t => (t : ℝ) • w
  let c₂ : unitInterval → ℂ := fun t =>
    if (t : ℝ) ≤ 1 / 2 then (2 * (t : ℝ)) • w₂
    else w₂ + (2 * (t : ℝ) - 1) • (w - w₂)
  have hc₁_cont : Continuous c₁ := continuous_subtype_val.smul continuous_const
  have hc₂_cont : Continuous c₂ :=
    Continuous.if_le
      ((continuous_const.mul continuous_subtype_val).smul continuous_const)
      (continuous_const.add (((continuous_const.mul continuous_subtype_val).sub continuous_const).smul continuous_const))
      continuous_subtype_val continuous_const
      (fun t ht => by have ht' : (t : ℝ) = 1 / 2 := ht; rw [ht']; norm_num)
  have h0b : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  have hc₁_mem : ∀ t, c₁ t ∈ Metric.ball (0 : ℂ) r := fun t => by
    have := convex_seg_mem_ball h0b hw t.2.1 t.2.2
    simpa [c₁] using this
  have hc₂_mem : ∀ t, c₂ t ∈ Metric.ball (0 : ℂ) r := fun t => by
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [c₂, if_pos ht]
      have h := convex_seg_mem_ball h0b hw₂ (t := 2 * (t : ℝ)) (by linarith [t.2.1]) (by linarith)
      simpa only [zero_add, sub_zero] using h
    · simp only [c₂, if_neg ht]
      exact convex_seg_mem_ball hw₂ hw (by linarith) (by linarith [t.2.2])
  refine ⟨{
    toFun := fun st =>
      ⟨invChart ((1 - (st.1 : ℝ)) • c₁ st.2 + (st.1 : ℝ) • c₂ st.2), fun j hj => by
        have hmem := (convex_ball (0 : ℂ) r) (hc₁_mem st.2) (hc₂_mem st.2)
          (sub_nonneg.mpr st.1.2.2) st.1.2.1 (by ring)
        set z := (1 - (st.1 : ℝ)) • c₁ st.2 + (st.1 : ℝ) • c₂ st.2
        by_cases hz0 : z = 0
        · simp [invChart, hz0] at hj
        · simp only [invChart, if_neg hz0, OnePoint.coe_eq_coe] at hj
          have hlt : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hmem
          have hgt : r⁻¹ < ‖z⁻¹‖ := by rw [norm_inv]; exact inv_strictAnti₀ (norm_pos_iff.mpr hz0) hlt
          rw [hj] at hgt; linarith [hu j]⟩
    continuous_toFun := Continuous.subtype_mk
      (continuous_invChart.comp
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (hc₁_cont.comp continuous_snd)).add
         ((continuous_subtype_val.comp continuous_fst).smul
            (hc₂_cont.comp continuous_snd)))) _
    map_zero_left := fun t => by ext; simp [invRadialPath, c₁]
    map_one_left := fun t => by
      change (⟨invChart ((1 - (1 : ℝ)) • c₁ t + (1 : ℝ) • c₂ t), _⟩ : U6) =
        ((invRadialPath hr hu hw₂).trans seg) t
      ext
      rw [Path.trans_apply]
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · rw [dif_pos ht]; simp only [c₂, if_pos ht]; simp [invRadialPath]
      · rw [dif_neg ht]; simp only [c₂, if_neg ht]; simp [seg]
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · ext; simp [invRadialPath, c₁, c₂]
      · ext
        change invChart ((1 - (s : ℝ)) • c₁ 1 + (s : ℝ) • c₂ 1) = invChart ((1 : ℝ) • w)
        have heq : (1 - (s : ℝ)) • c₁ 1 + (s : ℝ) • c₂ 1 = w := by
          simp only [c₁, c₂, Set.Icc.coe_one, mul_one,
            show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte, Complex.real_smul, Complex.ofReal_sub,
            Complex.ofReal_one]; norm_num; ring
        rw [heq, one_smul]
  }⟩

private noncomputable def φ_sol : MultivaluedHolomorphic 3 u6 z0_U6 where
  eval := fun γ => (odeCocycle.transport γ).transpose.mulVec (Pi.single 0 1)
  homotopic_eq := fun h => by rw [odeCocycle.transport_homotopic h]
  monodromy := fun α =>
    { val := (odeCocycle.transport α).transpose
      inv := (odeCocycle.transport α.symm).transpose
      val_inv := by rw [← Matrix.transpose_mul, odeCocycle.transport_symm_mul α, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, odeCocycle.transport_mul_symm α, Matrix.transpose_one] }
  monodromy_homotopic := fun h => by
    ext i j
    change (odeCocycle.transport _).transpose i j = (odeCocycle.transport _).transpose i j
    rw [odeCocycle.transport_homotopic h]
  monodromy_trans := fun α₁ α₂ => by
    ext i j
    change (odeCocycle.transport (α₁.trans α₂)).transpose i j =
      ((odeCocycle.transport α₁).transpose * (odeCocycle.transport α₂).transpose) i j
    rw [← Matrix.transpose_mul, odeCocycle.transport_trans α₁ α₂]
  eval_trans_loop := fun α γ => by
    change (odeCocycle.transport (α.trans γ)).transpose.mulVec (Pi.single 0 1) =
      (odeCocycle.transport α).transpose.mulVec ((odeCocycle.transport γ).transpose.mulVec (Pi.single 0 1))
    rw [odeCocycle.transport_trans α γ, Matrix.transpose_mul, Matrix.mulVec_mulVec]
  holomorphic_finite := fun z₁ r hball hz₁ γ => by
    classical
    let f : ℂ → (Fin 3 → ℂ) := fun z =>
      if hz : z ∈ Metric.ball z₁ r then
        (odeCocycle.transport (γ.trans (radialPath hball hz₁ hz))).transpose.mulVec (Pi.single 0 1)
      else 0
    refine ⟨f, ?_, fun z hz => by simp only [f, dif_pos hz]⟩
    intro z₂ hz₂
    have hz₂_6 : z₂ ^ 6 ≠ 1 := by
      intro h; obtain ⟨j, hj⟩ := (pow_six_eq_one_iff z₂).mp h
      exact hball z₂ hz₂ j hj
    let x₂ : U6 := ⟨(z₂ : OnePoint ℂ), (mem_U6_coe_iff z₂).mpr hz₂_6⟩
    have hopen : IsOpen (Metric.ball z₁ r ∩ Metric.ball z₂ (δ_fin z₂ hz₂_6)) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp hopen z₂ ⟨hz₂, Metric.mem_ball_self (δ_fin_pos z₂ hz₂_6)⟩
    let Cmat : M3 := G_fin z₂ hz₂_6 z₂ * odeCocycle.transport (γ.trans (radialPath hball hz₁ hz₂))
    let g : ℂ → (Fin 3 → ℂ) := fun z => (F_fin z₂ hz₂_6 z * Cmat).transpose.mulVec (Pi.single 0 1)
    have hfg : f =ᶠ[𝓝 z₂] g := by
      filter_upwards [Metric.ball_mem_nhds z₂ hε] with z hz
      have hz1 : z ∈ Metric.ball z₁ r := (hεsub hz).1
      simp only [f, dif_pos hz1]
      have hhom := radialPath_homotopic_trans hball hz₁ hz₂ hz1
        (fun w hw => (hεsub hw).1) (Metric.mem_ball_self hε) hz
      have hhom' : (γ.trans (radialPath hball hz₁ hz1)).Homotopic
          ((γ.trans (radialPath hball hz₁ hz₂)).trans
            (radialPath (fun w hw => hball w (hεsub hw).1) (Metric.mem_ball_self hε) hz)) :=
        ((Path.Homotopic.refl γ).hcomp hhom).trans (Path.Homotopic.trans_assoc _ _ _).symm
      rw [odeCocycle.transport_homotopic hhom', odeCocycle.transport_trans]
      have hmemV : ∀ t : unitInterval,
          radialPath (fun w hw => hball w (hεsub hw).1) (Metric.mem_ball_self hε) hz t ∈ odeCocycle.V x₂ := by
        intro t
        simp only [odeCocycle, odeV, x₂, dif_pos hz₂_6, Set.mem_preimage]
        exact ⟨z₂ + (t : ℝ) • (z - z₂),
          (hεsub (convex_seg_mem_ball (Metric.mem_ball_self hε) hz t.2.1 t.2.2)).2, rfl⟩
      rw [odeCocycle.transport_of_mem_V _ hmemV]
      have hstep : odeCocycle.step x₂
          ⟨(z₂ : OnePoint ℂ), fun j h => hball z₂ (hεsub (Metric.mem_ball_self hε)).1 j (OnePoint.coe_eq_coe.mp h)⟩
          ⟨(z : OnePoint ℂ), fun j h => hball z (hεsub hz).1 j (OnePoint.coe_eq_coe.mp h)⟩ =
          F_fin z₂ hz₂_6 z * G_fin z₂ hz₂_6 z₂ := by
        simp [FlatCocycle.step, odeCocycle, odeΦ, odeΨ, x₂, dif_pos hz₂_6]
      rw [hstep, Matrix.mul_assoc]
    have hg_diff : DifferentiableAt ℂ g z₂ := by
      have hmul := hasMatDerivAt_mul
        ((FG_fin_spec z₂ hz₂_6).2.2.2.1 z₂ (Metric.mem_ball_self (δ_fin_pos z₂ hz₂_6)))
        (hasMatDerivAt_const Cmat z₂)
      rw [differentiableAt_pi]
      intro j
      have heq : (fun z => g z j) = fun z => (F_fin z₂ hz₂_6 z * Cmat) 0 j := by
        ext z; exact row0_eq _ j
      rw [heq]
      exact (hmul 0 j).differentiableAt
    exact (hg_diff.congr_of_eventuallyEq hfg).differentiableWithinAt
  holomorphic_infty := fun r hr hu γ => by
    classical
    let f : ℂ → (Fin 3 → ℂ) := fun w =>
      if hw : w ∈ Metric.ball (0 : ℂ) r then
        (odeCocycle.transport (γ.trans (invRadialPath hr hu hw))).transpose.mulVec (Pi.single 0 1)
      else 0
    refine ⟨f, ?_, fun w hw => by simp only [f, dif_pos hw]⟩
    intro w₂ hw₂
    by_cases hw₂0 : w₂ = 0
    · subst hw₂0
      let ε := min r δ_infty
      have hε : 0 < ε := lt_min hr δ_infty_pos
      let Cmat : M3 := G_infty 0 * odeCocycle.transport γ
      let g : ℂ → (Fin 3 → ℂ) := fun w => (F_infty w * Cmat).transpose.mulVec (Pi.single 0 1)
      have hfg : f =ᶠ[𝓝 (0 : ℂ)] g := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with w hw
        have hwr : w ∈ Metric.ball (0 : ℂ) r := Metric.ball_subset_ball (min_le_left _ _) hw
        have hwδ : w ∈ Metric.ball (0 : ℂ) δ_infty := Metric.ball_subset_ball (min_le_right _ _) hw
        simp only [f, dif_pos hwr]
        rw [odeCocycle.transport_trans]
        have hmemV : ∀ t : unitInterval, invRadialPath hr hu hwr t ∈ odeCocycle.V infty_U6 := by
          intro t
          simp only [odeCocycle, odeV, infty_U6, Set.mem_preimage]
          refine ⟨(t : ℝ) • w, ?_, rfl⟩
          have := convex_seg_mem_ball (Metric.mem_ball_self δ_infty_pos) hwδ t.2.1 t.2.2
          simpa only [zero_add, sub_zero] using this
        rw [odeCocycle.transport_of_mem_V _ hmemV]
        ext j
        simp only [g]
        rw [row0_eq, row0_eq]
        by_cases hw0 : w = 0
        · subst hw0
          simp [FlatCocycle.step, odeCocycle, odeΦ, odeΨ, infty_U6, invChart, Cmat,
            Matrix.mul_assoc]
        · have hstep : ∀ hp, odeCocycle.step infty_U6
              ⟨OnePoint.infty, fun j h => OnePoint.coe_ne_infty (u6 j) h.symm⟩
              ⟨invChart w, hp⟩ = H_gauge w * F_infty w * G_infty 0 := fun hp => by
            simp [FlatCocycle.step, odeCocycle, odeΦ, odeΨ, infty_U6, invChart, if_neg hw0,
              Matrix.mul_assoc]
          rw [hstep, Matrix.mul_assoc, Matrix.mul_assoc, H_gauge_row0]
      have hg_diff : DifferentiableAt ℂ g 0 := by
        have hmul := hasMatDerivAt_mul
          (FG_infty_spec.2.2.1 0 (Metric.mem_ball_self δ_infty_pos))
          (hasMatDerivAt_const Cmat 0)
        rw [differentiableAt_pi]
        intro j
        have heq : (fun w => g w j) = fun w => (F_infty w * Cmat) 0 j := by
          ext w; exact row0_eq _ j
        rw [heq]
        exact (hmul 0 j).differentiableAt
      exact (hg_diff.congr_of_eventuallyEq hfg).differentiableWithinAt
    · have hw₂_6 : w₂⁻¹ ^ 6 ≠ 1 := by
        have hlt : ‖w₂‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw₂
        have hgt : r⁻¹ < ‖w₂⁻¹‖ := by rw [norm_inv]; exact inv_strictAnti₀ (norm_pos_iff.mpr hw₂0) hlt
        intro h6; obtain ⟨j, hj⟩ := (pow_six_eq_one_iff w₂⁻¹).mp h6
        rw [hj] at hgt; linarith [hu j]
      let x₂ : U6 := ⟨((w₂⁻¹ : ℂ) : OnePoint ℂ), (mem_U6_coe_iff w₂⁻¹).mpr hw₂_6⟩
      have hcont_inv : ContinuousAt (fun t : ℂ => t⁻¹) w₂ := continuousAt_inv₀ hw₂0
      have hnbhd : (Metric.ball (0 : ℂ) r \ {0}) ∩ ((fun t : ℂ => t⁻¹) ⁻¹' Metric.ball w₂⁻¹ (δ_fin w₂⁻¹ hw₂_6)) ∈ 𝓝 w₂ := by
        refine Filter.inter_mem ?_ (hcont_inv (Metric.ball_mem_nhds w₂⁻¹ (δ_fin_pos w₂⁻¹ hw₂_6)))
        exact (Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hw₂, hw₂0⟩
      obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hnbhd
      let Cmat : M3 := G_fin w₂⁻¹ hw₂_6 w₂⁻¹ * odeCocycle.transport (γ.trans (invRadialPath hr hu hw₂))
      let g : ℂ → (Fin 3 → ℂ) := fun w => (F_fin w₂⁻¹ hw₂_6 w⁻¹ * Cmat).transpose.mulVec (Pi.single 0 1)
      have hfg : f =ᶠ[𝓝 w₂] g := by
        filter_upwards [Metric.ball_mem_nhds w₂ hε] with w hw
        have hwr : w ∈ Metric.ball (0 : ℂ) r := (hεsub hw).1.1
        have hw0 : w ≠ 0 := (hεsub hw).1.2
        simp only [f, dif_pos hwr]
        obtain ⟨seg, hseg_spec, hhom⟩ := invRadialPath_homotopic_trans hr hu hw₂ hwr hε
          (fun t ht => (hεsub ht).1) hw
        have hhom' := ((Path.Homotopic.refl γ).hcomp hhom).trans (Path.Homotopic.trans_assoc _ _ _).symm
        rw [odeCocycle.transport_homotopic hhom', odeCocycle.transport_trans]
        have hmemV : ∀ t : unitInterval, seg t ∈ odeCocycle.V x₂ := by
          intro t
          obtain ⟨hval, ht_ε⟩ := hseg_spec t
          have ht0 : w₂ + (t : ℝ) • (w - w₂) ≠ 0 := (hεsub ht_ε).1.2
          simp only [odeCocycle, odeV, x₂, dif_pos hw₂_6, Set.mem_preimage]
          exact ⟨(w₂ + (t : ℝ) • (w - w₂))⁻¹, (hεsub ht_ε).2, by rw [hval, invChart, if_neg ht0]⟩
        rw [odeCocycle.transport_of_mem_V seg hmemV]
        have hstep : ∀ hp₂ hpw, odeCocycle.step x₂ ⟨invChart w₂, hp₂⟩ ⟨invChart w, hpw⟩ =
            F_fin w₂⁻¹ hw₂_6 w⁻¹ * G_fin w₂⁻¹ hw₂_6 w₂⁻¹ := fun hp₂ hpw => by
          have hw₂_6' : w₂ ^ 6 ≠ 1 := by
            intro h; exact hw₂_6 (by rw [inv_pow, h, inv_one])
          simp [FlatCocycle.step, odeCocycle, odeΦ, odeΨ, x₂, invChart, if_neg hw₂0, if_neg hw0, hw₂_6']
        rw [hstep, Matrix.mul_assoc]
      have hg_diff : DifferentiableAt ℂ g w₂ := by
        rw [differentiableAt_pi]
        intro j
        have heq : (fun w => g w j) = fun w => ∑ k : Fin 3, F_fin w₂⁻¹ hw₂_6 w⁻¹ 0 k * Cmat k j := by
          ext w; simp only [g]; rw [row0_eq]; simp [Matrix.mul_apply]
        rw [heq]
        refine DifferentiableAt.fun_sum fun k _ => ?_
        have h0k : DifferentiableAt ℂ (fun w => F_fin w₂⁻¹ hw₂_6 w⁻¹ 0 k) w₂ :=
          (((FG_fin_spec w₂⁻¹ hw₂_6).2.2.2.1 w₂⁻¹ (Metric.mem_ball_self (δ_fin_pos w₂⁻¹ hw₂_6))) 0 k).differentiableAt.comp
            w₂ (differentiableAt_inv hw₂0)
        exact h0k.mul (differentiableAt_const _)
      exact (hg_diff.congr_of_eventuallyEq hfg).differentiableWithinAt

private lemma φ_sol_nonzero : ∃ (z : U6) (γ : Path z0_U6 z), φ_sol.eval γ ≠ 0 := by
  refine ⟨z0_U6, Path.refl z0_U6, ?_⟩
  intro h0
  have h00 := congrFun h0 0
  simp only [φ_sol, odeCocycle.transport_refl, Matrix.transpose_one, Matrix.one_mulVec,
    Pi.single_eq_same, Pi.zero_apply] at h00
  exact one_ne_zero h00

/-! ### Part 5: Explicit 3-term Frobenius basis in `u = 1 - z^6` and local fundamental matrices `W_j` -/

private noncomputable def P0 (x : ℝ) : ℝ := x ^ 3 - 2 * x ^ 2 + (11 / 9 : ℝ) * x - 2 / 9
private noncomputable def P1 (x : ℝ) : ℝ := -2 * x ^ 3 + (3 / 2 : ℝ) * x ^ 2 - (13 / 18 : ℝ) * x + 2 / 9
private noncomputable def P2 (x : ℝ) : ℝ := x ^ 3 + (1 / 2 : ℝ) * x ^ 2 + (1 / 18 : ℝ) * x

private noncomputable def r_val (k : Fin 3) : ℝ := ((k : ℕ) + 1 : ℝ) / 3

private lemma P0_r_val_eq_zero (k : Fin 3) : P0 (r_val k) = 0 := by
  fin_cases k <;> norm_num [P0, r_val]

private lemma P0_r_val_add_one_pos (k : Fin 3) : 0 < P0 (r_val k + 1) := by
  fin_cases k <;> norm_num [P0, r_val]

private lemma P0_shift_pos {y : ℝ} (hy : 0 ≤ y) : 0 < P0 (y + 7 / 3) := by
  have h : P0 (y + 7 / 3) = y ^ 3 + 5 * y ^ 2 + (74 / 9 : ℝ) * y + 40 / 9 := by
    simp only [P0]; ring
  rw [h]; nlinarith [sq_nonneg y, mul_nonneg hy (sq_nonneg y)]

private lemma neg_P1_shift_pos {y : ℝ} (hy : 0 ≤ y) : 0 < -P1 (y + 4 / 3) := by
  have h : -P1 (y + 4 / 3) = 2 * y ^ 3 + (13 / 2 : ℝ) * y ^ 2 + (133 / 18 : ℝ) * y + 76 / 27 := by
    simp only [P1]; ring
  rw [h]; nlinarith [sq_nonneg y, mul_nonneg hy (sq_nonneg y)]

private lemma P2_shift_pos {y : ℝ} (hy : 0 ≤ y) : 0 < P2 (y + 1 / 3) := by
  have h : P2 (y + 1 / 3) = y ^ 3 + (3 / 2 : ℝ) * y ^ 2 + (13 / 18 : ℝ) * y + 1 / 9 := by
    simp only [P2]; ring
  rw [h]; nlinarith [sq_nonneg y, mul_nonneg hy (sq_nonneg y)]

private lemma frob_bound_poly {y : ℝ} (hy : 0 ≤ y) :
    4 * (-P1 (y + 4 / 3)) + P2 (y + 1 / 3) ≤ 16 * P0 (y + 7 / 3) := by
  have h : 16 * P0 (y + 7 / 3) - (4 * (-P1 (y + 4 / 3)) + P2 (y + 1 / 3)) =
      7 * y ^ 3 + (105 / 2 : ℝ) * y ^ 2 + (1823 / 18 : ℝ) * y + 1613 / 27 := by
    simp only [P0, P1, P2]; ring
  have hpos : 0 ≤ 7 * y ^ 3 + (105 / 2 : ℝ) * y ^ 2 + (1823 / 18 : ℝ) * y + 1613 / 27 := by
    nlinarith [sq_nonneg y, mul_nonneg hy (sq_nonneg y)]
  linarith

private lemma P0_r_val_add_succ_pos (k : Fin 3) (m : ℕ) : 0 < P0 (r_val k + (m + 1 : ℕ)) := by
  cases m with
  | zero => simpa using P0_r_val_add_one_pos k
  | succ n =>
    have hr : (1 / 3 : ℝ) ≤ r_val k := by fin_cases k <;> norm_num [r_val]
    let y : ℝ := r_val k + (n : ℝ) - 1 / 3
    have hy : 0 ≤ y := by dsimp only [y]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have heq : r_val k + ((n + 1 + 1 : ℕ) : ℝ) = y + 7 / 3 := by push_cast; simp only [y]; ring
    rw [heq]
    exact P0_shift_pos hy

private noncomputable def frobA (k : Fin 3) : ℕ → ℝ
  | 0 => 1
  | 1 => -P1 (r_val k) / P0 (r_val k + 1)
  | m + 2 => -(P1 (r_val k + (m + 1 : ℕ)) * frobA k (m + 1) + P2 (r_val k + (m : ℕ)) * frobA k m) /
      P0 (r_val k + (m + 2 : ℕ))

private lemma frobA_rec0 (k : Fin 3) : P0 (r_val k) * frobA k 0 = 0 := by
  rw [P0_r_val_eq_zero, zero_mul]

private lemma frobA_rec1 (k : Fin 3) :
    P0 (r_val k + 1) * frobA k 1 + P1 (r_val k) * frobA k 0 = 0 := by
  have hp : P0 (r_val k + 1) ≠ 0 := (P0_r_val_add_one_pos k).ne'
  simp only [frobA, mul_one]
  field_simp [hp]; ring

private lemma frobA_rec2 (k : Fin 3) (m : ℕ) :
    P0 (r_val k + (m + 2 : ℕ)) * frobA k (m + 2) +
    P1 (r_val k + (m + 1 : ℕ)) * frobA k (m + 1) +
    P2 (r_val k + (m : ℕ)) * frobA k m = 0 := by
  have hp : P0 (r_val k + (m + 2 : ℕ)) ≠ 0 := (P0_r_val_add_succ_pos k (m + 1)).ne'
  simp only [frobA]
  field_simp [hp]; ring

private lemma abs_frobA_le (k : Fin 3) : ∀ m : ℕ, |frobA k m| ≤ (4 : ℝ) ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [frobA]
    | 1 =>
      fin_cases k <;> norm_num [frobA, P0, P1, r_val]
    | m + 2 =>
      have hr : (1 / 3 : ℝ) ≤ r_val k := by fin_cases k <;> norm_num [r_val]
      let y : ℝ := r_val k + (m : ℝ) - 1 / 3
      have hy : 0 ≤ y := by dsimp only [y]; linarith [Nat.cast_nonneg (α := ℝ) m]
      have h0 : r_val k + ((m : ℕ) : ℝ) = y + 1 / 3 := by simp only [y]; ring
      have h1 : r_val k + ((m + 1 : ℕ) : ℝ) = y + 4 / 3 := by push_cast; simp only [y]; ring
      have h2 : r_val k + ((m + 2 : ℕ) : ℝ) = y + 7 / 3 := by push_cast; simp only [y]; ring
      have hP0 : 0 < P0 (y + 7 / 3) := P0_shift_pos hy
      have hP1 : 0 < -P1 (y + 4 / 3) := neg_P1_shift_pos hy
      have hP2 : 0 < P2 (y + 1 / 3) := P2_shift_pos hy
      have hbd := frob_bound_poly hy
      have ih1 : |frobA k (m + 1)| ≤ (4 : ℝ) ^ (m + 1) := ih (m + 1) (by omega)
      have ih0 : |frobA k m| ≤ (4 : ℝ) ^ m := ih m (by omega)
      simp only [frobA, h0, h1, h2]
      rw [abs_div, abs_neg, abs_of_pos hP0, div_le_iff₀ hP0]
      calc |P1 (y + 4 / 3) * frobA k (m + 1) + P2 (y + 1 / 3) * frobA k m|
          ≤ |P1 (y + 4 / 3) * frobA k (m + 1)| + |P2 (y + 1 / 3) * frobA k m| := abs_add_le _ _
        _ = |P1 (y + 4 / 3)| * |frobA k (m + 1)| + |P2 (y + 1 / 3)| * |frobA k m| := by
            rw [abs_mul, abs_mul]
        _ = (-P1 (y + 4 / 3)) * |frobA k (m + 1)| + P2 (y + 1 / 3) * |frobA k m| := by
            rw [abs_of_neg (by linarith), abs_of_pos hP2]
        _ ≤ (-P1 (y + 4 / 3)) * (4 : ℝ) ^ (m + 1) + P2 (y + 1 / 3) * (4 : ℝ) ^ m :=
            add_le_add (mul_le_mul_of_nonneg_left ih1 hP1.le) (mul_le_mul_of_nonneg_left ih0 hP2.le)
        _ = (4 * (-P1 (y + 4 / 3)) + P2 (y + 1 / 3)) * (4 : ℝ) ^ m := by rw [pow_succ]; ring
        _ ≤ (16 * P0 (y + 7 / 3)) * (4 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hbd (by positivity)
        _ = (4 : ℝ) ^ (m + 2) * P0 (y + 7 / 3) := by rw [pow_succ, pow_succ]; ring

private noncomputable def frobC (p : ℕ) (k : Fin 3) (m : ℕ) : ℂ :=
  (((r_val k + (m : ℝ)) ^ p * frobA k m : ℝ) : ℂ)

private lemma norm_frobC_le {p : ℕ} (hp : p ≤ 3) (k : Fin 3) (m : ℕ) :
    ‖frobC p k m‖ ≤ 8 * (14 : ℝ) ^ m := by
  have hr0 : 0 ≤ r_val k := by fin_cases k <;> norm_num [r_val]
  have hr1 : r_val k ≤ 1 := by fin_cases k <;> norm_num [r_val]
  have hrm0 : 0 ≤ r_val k + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hrm1 : r_val k + (m : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ m := by
    have := nat_succ_le_two_mul_pow m
    linarith
  have hpow : (r_val k + (m : ℝ)) ^ p ≤ (2 * (3 / 2 : ℝ) ^ m) ^ 3 := by
    have hge1 : (1 : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ m := by
      have : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      linarith
    calc (r_val k + (m : ℝ)) ^ p ≤ (2 * (3 / 2 : ℝ) ^ m) ^ p := pow_le_pow_left₀ hrm0 hrm1 p
      _ ≤ (2 * (3 / 2 : ℝ) ^ m) ^ 3 := pow_le_pow_right₀ hge1 hp
  simp only [frobC, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hrm0]
  calc (r_val k + (m : ℝ)) ^ p * |frobA k m|
      ≤ (2 * (3 / 2 : ℝ) ^ m) ^ 3 * (4 : ℝ) ^ m :=
        mul_le_mul hpow (abs_frobA_le k m) (abs_nonneg _) (by positivity)
    _ = 8 * ((3 / 2 : ℝ) ^ 3 * 4) ^ m := by
        rw [mul_pow, ← pow_mul, mul_comm m 3, pow_mul, mul_assoc (2 ^ 3 : ℝ), ← mul_pow]; norm_num
    _ ≤ 8 * (14 : ℝ) ^ m := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) m

private noncomputable def hD (p : ℕ) (k : Fin 3) (u : ℂ) : ℂ :=
  ∑' m : ℕ, u ^ m * frobC p k m

private lemma summable_hD {p : ℕ} (hp : p ≤ 3) (k : Fin 3) {u : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) (1 / 28)) :
    Summable (fun m : ℕ => u ^ m * frobC p k m) := by
  have hu' : u ∈ Metric.ball (0 : ℂ) (1 / (2 * 14)) := by
    simpa [show (1 / (2 * 14) : ℝ) = 1 / 28 by norm_num] using hu
  simpa only [sub_zero] using
    (summable_scalar_series (by norm_num : (0 : ℝ) ≤ 8) (by norm_num : (0 : ℝ) < 14)
      (norm_frobC_le hp k) hu').of_norm

private lemma hD_zero (p : ℕ) (k : Fin 3) : hD p k 0 = ((r_val k ^ p : ℝ) : ℂ) := by
  simp only [hD]
  rw [tsum_eq_single 0]
  · simp [frobC, frobA]
  · intro m hm; simp [zero_pow hm]

private lemma hasDerivAt_hD {p : ℕ} (hp : p ≤ 2) (k : Fin 3) {u : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) (1 / 28)) :
    ∃ d : ℂ, HasDerivAt (hD p k) d u ∧ u * d + (r_val k : ℂ) * hD p k u = hD (p + 1) k u := by
  have hu' : u ∈ Metric.ball (0 : ℂ) (1 / (2 * 14)) := by
    simpa [show (1 / (2 * 14) : ℝ) = 1 / 28 by norm_num] using hu
  have hd := hasDerivAt_scalar_series (by norm_num : (0 : ℝ) ≤ 8) (by norm_num : (0 : ℝ) < 14)
    (norm_frobC_le (p := p) (by omega) k) hu'
  simp only [sub_zero] at hd
  refine ⟨_, hd, ?_⟩
  have hsum_p : Summable (fun m : ℕ => u ^ m * frobC p k m) := summable_hD (by omega) k hu
  have hsum_p1 : Summable (fun m : ℕ => u ^ m * frobC (p + 1) k m) := summable_hD (by omega) k hu
  have hsum_d : Summable (fun m : ℕ => ((m + 1 : ℂ) * u ^ m) * frobC p k (m + 1)) := by
    have hdist : ‖u‖ < 1 / 28 := by simpa [Metric.mem_ball, dist_zero_right] using hu
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)).mul_left (224 : ℝ)))
    rw [norm_mul, norm_mul, norm_pow]
    have hn : ‖(m + 1 : ℂ)‖ = (m : ℝ) + 1 := by
      have : (m + 1 : ℂ) = (((m + 1 : ℕ) : ℂ)) := by push_cast; rfl
      rw [this, Complex.norm_natCast]; push_cast; rfl
    rw [hn]
    have hc := norm_frobC_le (p := p) (by omega) k (m + 1)
    have hmul : ‖u‖ * 14 ≤ 1 / 2 := by linarith
    calc ((m : ℝ) + 1) * ‖u‖ ^ m * ‖frobC p k (m + 1)‖
        ≤ ((m : ℝ) + 1) * ‖u‖ ^ m * (8 * (14 : ℝ) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = 112 * (((m : ℝ) + 1) * (‖u‖ * 14) ^ m) := by rw [pow_succ, mul_pow]; ring
      _ ≤ 112 * ((2 * (3 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ m) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul (nat_succ_le_two_mul_pow m)
            (pow_le_pow_left₀ (by positivity) hmul m) (by positivity) (by positivity)
      _ = 224 * (3 / 4 : ℝ) ^ m := by
          have : (3 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = (3 / 4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
          rw [mul_assoc (2 : ℝ), this]; ring
  rw [hD, hD, hsum_p.tsum_eq_zero_add, hsum_p1.tsum_eq_zero_add, mul_add, ← tsum_mul_left, ← tsum_mul_left]
  have hsum_u : Summable (fun m : ℕ => u * (((m + 1 : ℂ) * u ^ m) * frobC p k (m + 1))) :=
    hsum_d.mul_left u
  have hsum_r : Summable (fun m : ℕ => (r_val k : ℂ) * (u ^ (m + 1) * frobC p k (m + 1))) :=
    ((summable_nat_add_iff 1).mpr hsum_p).mul_left (r_val k : ℂ)
  rw [add_left_comm, ← hsum_u.tsum_add hsum_r]
  congr 1
  · simp [frobC, pow_succ]; ring
  · congr 1; ext m
    simp only [frobC, pow_succ]
    push_cast
    ring

private lemma hasDerivAt_v_pow_hD {p : ℕ} (hp : p ≤ 2) (k : Fin 3) {v : ℂ}
    (hv : v ^ 3 ∈ Metric.ball (0 : ℂ) (1 / 28)) :
    HasDerivAt (fun t : ℂ => t ^ ((k : ℕ) + 1) * hD p k (t ^ 3))
      (3 * v ^ (k : ℕ) * hD (p + 1) k (v ^ 3)) v := by
  obtain ⟨d, hd, hrel⟩ := hasDerivAt_hD hp k hv
  have hpow : HasDerivAt (fun t : ℂ => t ^ ((k : ℕ) + 1)) (((k : ℕ) + 1 : ℂ) * v ^ (k : ℕ)) v := by
    simpa [Nat.add_sub_cancel] using hasDerivAt_pow ((k : ℕ) + 1) v
  have hcomp : HasDerivAt (fun t : ℂ => hD p k (t ^ 3)) (d * (3 * v ^ 2)) v :=
    compDeriv hd (hasDerivAt_cube v)
  have hmul := hpow.mul hcomp
  have hr : (3 : ℂ) * (r_val k : ℂ) = ((k : ℕ) + 1 : ℂ) := by
    simp only [r_val]; push_cast; ring
  have hval : ((k : ℕ) + 1 : ℂ) * v ^ (k : ℕ) * hD p k (v ^ 3) +
      v ^ ((k : ℕ) + 1) * (d * (3 * v ^ 2)) =
      3 * v ^ (k : ℕ) * hD (p + 1) k (v ^ 3) := by
    calc ((k : ℕ) + 1 : ℂ) * v ^ (k : ℕ) * hD p k (v ^ 3) + v ^ ((k : ℕ) + 1) * (d * (3 * v ^ 2))
        = 3 * v ^ (k : ℕ) * (v ^ 3 * d + (r_val k : ℂ) * hD p k (v ^ 3)) := by
            rw [← hr, pow_succ]; ring
      _ = 3 * v ^ (k : ℕ) * hD (p + 1) k (v ^ 3) := by rw [hrel]
  rwa [hval] at hmul

private lemma frob_u_ode (k : Fin 3) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) (1 / 28)) :
    (hD 3 k u - 2 * hD 2 k u + (11 / 9 : ℂ) * hD 1 k u - (2 / 9 : ℂ) * hD 0 k u) +
    u * (-2 * hD 3 k u + (3 / 2 : ℂ) * hD 2 k u - (13 / 18 : ℂ) * hD 1 k u + (2 / 9 : ℂ) * hD 0 k u) +
    u ^ 2 * (hD 3 k u + (1 / 2 : ℂ) * hD 2 k u + (1 / 18 : ℂ) * hD 1 k u) = 0 := by
  have hs0 := summable_hD (p := 0) (by norm_num) k hu
  have hs1 := summable_hD (p := 1) (by norm_num) k hu
  have hs2 := summable_hD (p := 2) (by norm_num) k hu
  have hs3 := summable_hD (p := 3) (by norm_num) k hu
  have hlin : ∀ (a3 a2 a1 a0 : ℂ),
      a3 * hD 3 k u + a2 * hD 2 k u + a1 * hD 1 k u + a0 * hD 0 k u =
      ∑' m : ℕ, u ^ m * (a3 * frobC 3 k m + a2 * frobC 2 k m + a1 * frobC 1 k m + a0 * frobC 0 k m) := by
    intro a3 a2 a1 a0
    simp only [hD]
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
        ← (hs3.mul_left a3).tsum_add (hs2.mul_left a2),
        ← ((hs3.mul_left a3).add (hs2.mul_left a2)).tsum_add (hs1.mul_left a1),
        ← (((hs3.mul_left a3).add (hs2.mul_left a2)).add (hs1.mul_left a1)).tsum_add (hs0.mul_left a0)]
    congr 1; ext m; ring
  have hP0_sum : hD 3 k u - 2 * hD 2 k u + (11 / 9 : ℂ) * hD 1 k u - (2 / 9 : ℂ) * hD 0 k u =
      ∑' m : ℕ, u ^ m * ((P0 (r_val k + (m : ℝ)) * frobA k m : ℝ) : ℂ) := by
    have h := hlin 1 (-2) (11 / 9) (-2 / 9)
    have hlhs : hD 3 k u - 2 * hD 2 k u + (11 / 9 : ℂ) * hD 1 k u - (2 / 9 : ℂ) * hD 0 k u =
        1 * hD 3 k u + (-2) * hD 2 k u + (11 / 9 : ℂ) * hD 1 k u + (-2 / 9 : ℂ) * hD 0 k u := by ring
    rw [hlhs, h]
    congr 1; ext m; simp only [frobC, P0]; push_cast; ring
  have hP1_sum : u * (-2 * hD 3 k u + (3 / 2 : ℂ) * hD 2 k u - (13 / 18 : ℂ) * hD 1 k u + (2 / 9 : ℂ) * hD 0 k u) =
      ∑' m : ℕ, u ^ (m + 1) * ((P1 (r_val k + (m : ℝ)) * frobA k m : ℝ) : ℂ) := by
    have h := hlin (-2) (3 / 2) (-13 / 18) (2 / 9)
    have hlhs : -2 * hD 3 k u + (3 / 2 : ℂ) * hD 2 k u - (13 / 18 : ℂ) * hD 1 k u + (2 / 9 : ℂ) * hD 0 k u =
        (-2) * hD 3 k u + (3 / 2 : ℂ) * hD 2 k u + (-13 / 18 : ℂ) * hD 1 k u + (2 / 9 : ℂ) * hD 0 k u := by ring
    rw [hlhs, h, ← tsum_mul_left]
    congr 1; ext m; simp only [frobC, P1, pow_succ]; push_cast; ring
  have hP2_sum : u ^ 2 * (hD 3 k u + (1 / 2 : ℂ) * hD 2 k u + (1 / 18 : ℂ) * hD 1 k u) =
      ∑' m : ℕ, u ^ (m + 2) * ((P2 (r_val k + (m : ℝ)) * frobA k m : ℝ) : ℂ) := by
    have h := hlin 1 (1 / 2) (1 / 18) 0
    have hlhs : hD 3 k u + (1 / 2 : ℂ) * hD 2 k u + (1 / 18 : ℂ) * hD 1 k u =
        1 * hD 3 k u + (1 / 2 : ℂ) * hD 2 k u + (1 / 18 : ℂ) * hD 1 k u + 0 * hD 0 k u := by ring
    rw [hlhs, h, ← tsum_mul_left]
    congr 1; ext m; simp only [frobC, P2, pow_succ]; push_cast; ring
  have hS0 : Summable (fun m : ℕ => u ^ m * ((P0 (r_val k + (m : ℝ)) * frobA k m : ℝ) : ℂ)) := by
    have heq : (fun m : ℕ => u ^ m * ((P0 (r_val k + (m : ℝ)) * frobA k m : ℝ) : ℂ)) =
        fun m => (1 * (u ^ m * frobC 3 k m) + (-2) * (u ^ m * frobC 2 k m)) +
          ((11 / 9 : ℂ) * (u ^ m * frobC 1 k m) + (-2 / 9 : ℂ) * (u ^ m * frobC 0 k m)) := by
      ext m; simp only [frobC, P0]; push_cast; ring
    rw [heq]
    exact ((hs3.mul_left _).add (hs2.mul_left _)).add ((hs1.mul_left _).add (hs0.mul_left _))
  have hS1 : Summable (fun m : ℕ => u ^ (m + 1) * ((P1 (r_val k + (m : ℝ)) * frobA k m : ℝ) : ℂ)) := by
    have heq : (fun m : ℕ => u ^ (m + 1) * ((P1 (r_val k + (m : ℝ)) * frobA k m : ℝ) : ℂ)) =
        fun m => u * (((-2) * (u ^ m * frobC 3 k m) + (3 / 2 : ℂ) * (u ^ m * frobC 2 k m)) +
          ((-13 / 18 : ℂ) * (u ^ m * frobC 1 k m) + (2 / 9 : ℂ) * (u ^ m * frobC 0 k m))) := by
      ext m; simp only [frobC, P1, pow_succ]; push_cast; ring
    rw [heq]
    exact (((hs3.mul_left _).add (hs2.mul_left _)).add ((hs1.mul_left _).add (hs0.mul_left _))).mul_left u
  have hS2 : Summable (fun m : ℕ => u ^ (m + 2) * ((P2 (r_val k + (m : ℝ)) * frobA k m : ℝ) : ℂ)) := by
    have heq : (fun m : ℕ => u ^ (m + 2) * ((P2 (r_val k + (m : ℝ)) * frobA k m : ℝ) : ℂ)) =
        fun m => u ^ 2 * ((1 * (u ^ m * frobC 3 k m) + (1 / 2 : ℂ) * (u ^ m * frobC 2 k m)) +
          (1 / 18 : ℂ) * (u ^ m * frobC 1 k m)) := by
      ext m; simp only [frobC, P2, pow_succ]; push_cast; ring
    rw [heq]
    exact (((hs3.mul_left _).add (hs2.mul_left _)).add (hs1.mul_left _)).mul_left (u ^ 2)
  rw [hP0_sum, hP1_sum, hP2_sum]
  rw [hS0.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hS0).tsum_eq_zero_add, hS1.tsum_eq_zero_add]
  have hS0_2 : Summable (fun m : ℕ => u ^ (m + 2) * ((P0 (r_val k + ((m + 2 : ℕ) : ℝ)) * frobA k (m + 2) : ℝ) : ℂ)) := by
    simpa [Nat.add_assoc] using (summable_nat_add_iff 2).mpr hS0
  have hS1_1 : Summable (fun m : ℕ => u ^ (m + 2) * ((P1 (r_val k + ((m + 1 : ℕ) : ℝ)) * frobA k (m + 1) : ℝ) : ℂ)) := by
    simpa [Nat.add_assoc] using (summable_nat_add_iff 1).mpr hS1
  have h0 : u ^ 0 * ((P0 (r_val k + (0 : ℕ)) * frobA k 0 : ℝ) : ℂ) = 0 := by
    have := frobA_rec0 k; simp [this]
  have h1 : u ^ (0 + 1) * ((P0 (r_val k + (0 + 1 : ℕ)) * frobA k (0 + 1) : ℝ) : ℂ) +
      u ^ (0 + 1) * ((P1 (r_val k + (0 : ℕ)) * frobA k 0 : ℝ) : ℂ) = 0 := by
    have := frobA_rec1 k
    have hc : ((P0 (r_val k + 1) * frobA k 1 + P1 (r_val k) * frobA k 0 : ℝ) : ℂ) = 0 := by
      exact_mod_cast this
    calc u ^ (0 + 1) * ((P0 (r_val k + (0 + 1 : ℕ)) * frobA k (0 + 1) : ℝ) : ℂ) +
          u ^ (0 + 1) * ((P1 (r_val k + (0 : ℕ)) * frobA k 0 : ℝ) : ℂ)
        = u * ((P0 (r_val k + 1) * frobA k 1 + P1 (r_val k) * frobA k 0 : ℝ) : ℂ) := by
            push_cast; simp; ring
      _ = 0 := by rw [hc, mul_zero]
  have htail : (∑' m : ℕ, u ^ (m + 1 + 1) * ((P0 (r_val k + ((m + 1 + 1 : ℕ) : ℝ)) * frobA k (m + 1 + 1) : ℝ) : ℂ)) +
      (∑' m : ℕ, u ^ (m + 1 + 1) * ((P1 (r_val k + ((m + 1 : ℕ) : ℝ)) * frobA k (m + 1) : ℝ) : ℂ)) +
      (∑' m : ℕ, u ^ (m + 2) * ((P2 (r_val k + (m : ℝ)) * frobA k m : ℝ) : ℂ)) = 0 := by
    have hS0' : Summable (fun m : ℕ => u ^ (m + 1 + 1) * ((P0 (r_val k + ((m + 1 + 1 : ℕ) : ℝ)) * frobA k (m + 1 + 1) : ℝ) : ℂ)) := hS0_2
    have hS1' : Summable (fun m : ℕ => u ^ (m + 1 + 1) * ((P1 (r_val k + ((m + 1 : ℕ) : ℝ)) * frobA k (m + 1) : ℝ) : ℂ)) := hS1_1
    rw [← hS0'.tsum_add hS1', ← (hS0'.add hS1').tsum_add hS2]
    have hzero : (fun m : ℕ =>
        u ^ (m + 1 + 1) * ((P0 (r_val k + ((m + 1 + 1 : ℕ) : ℝ)) * frobA k (m + 1 + 1) : ℝ) : ℂ) +
        u ^ (m + 1 + 1) * ((P1 (r_val k + ((m + 1 : ℕ) : ℝ)) * frobA k (m + 1) : ℝ) : ℂ) +
        u ^ (m + 2) * ((P2 (r_val k + (m : ℝ)) * frobA k m : ℝ) : ℂ)) = fun _ => 0 := by
      ext m
      have hr := frobA_rec2 k m
      have hc : ((P0 (r_val k + (m + 2 : ℕ)) * frobA k (m + 2) +
          P1 (r_val k + (m + 1 : ℕ)) * frobA k (m + 1) +
          P2 (r_val k + (m : ℕ)) * frobA k m : ℝ) : ℂ) = 0 := by exact_mod_cast hr
      calc _ = u ^ (m + 2) * ((P0 (r_val k + (m + 2 : ℕ)) * frobA k (m + 2) +
            P1 (r_val k + (m + 1 : ℕ)) * frobA k (m + 1) +
            P2 (r_val k + (m : ℕ)) * frobA k m : ℝ) : ℂ) := by push_cast; ring
        _ = 0 := by rw [hc, mul_zero]
    rw [hzero, tsum_zero]
  linear_combination h0 + h1 + htail

/-! Local Frobenius fundamental matrix `W_u`, `L_mat`, `Q0`, `v_j`, and `W_j` -/

private noncomputable def ω3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma ω3_pow_three : ω3 ^ 3 = 1 := by
  simp only [ω3, ← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private noncomputable def D_ω : M3 :=
  Matrix.diagonal fun k : Fin 3 => ω3 ^ ((k : ℕ) + 1)

private lemma D_ω_pow_three : D_ω ^ 3 = 1 := by
  have h : D_ω * D_ω * D_ω = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D_ω, Matrix.mul_apply, Matrix.diagonal]
    · calc ω3 * ω3 * ω3 = ω3 ^ 3 := by ring
        _ = 1 := ω3_pow_three
    · calc ω3 ^ 2 * ω3 ^ 2 * ω3 ^ 2 = (ω3 ^ 3) ^ 2 := by ring
        _ = 1 := by rw [ω3_pow_three]; ring
    · rw [ω3_pow_three]; ring
  simpa [pow_succ, pow_zero, Matrix.one_mul] using h

private noncomputable def W_u (v : ℂ) : M3 :=
  Matrix.of fun i k => match i.1 with
    | 0 => v ^ ((k : ℕ) + 1) * hD 0 k (v ^ 3)
    | 1 => v ^ ((k : ℕ) + 1) * (v ^ 3)⁻¹ * hD 1 k (v ^ 3)
    | _ => v ^ ((k : ℕ) + 1) * ((v ^ 3)⁻¹) ^ 2 * (hD 2 k (v ^ 3) - hD 1 k (v ^ 3))

private noncomputable def W_u_uDeriv (v : ℂ) : M3 :=
  Matrix.of fun i k => match i.1 with
    | 0 => W_u v 1 k
    | 1 => W_u v 2 k
    | _ => v ^ ((k : ℕ) + 1) * ((v ^ 3)⁻¹) ^ 3 * (hD 3 k (v ^ 3) - 3 * hD 2 k (v ^ 3) + 2 * hD 1 k (v ^ 3))

private lemma hasMatDerivAt_W_u {v : ℂ} (hv0 : v ≠ 0) (hv : v ^ 3 ∈ Metric.ball (0 : ℂ) (1 / 28)) :
    HasMatDerivAt W_u ((3 * v ^ 2) • W_u_uDeriv v) v := by
  have hv3 : v ^ 3 ≠ 0 := pow_ne_zero 3 hv0
  have hinv1 : HasDerivAt (fun t : ℂ => (t ^ 3)⁻¹) (-(3 * v ^ 2) / (v ^ 3) ^ 2) v :=
    (hasDerivAt_cube v).inv hv3
  have hsq : HasDerivAt (fun t : ℂ => t ^ 2) (2 * (v ^ 3)⁻¹) (v ^ 3)⁻¹ :=
    eqDeriv (hasDerivAt_pow_nat 1 (v ^ 3)⁻¹) (by simp)
  have hinv2 : HasDerivAt (fun t : ℂ => ((t ^ 3)⁻¹) ^ 2) (-(6 * v ^ 2) / (v ^ 3) ^ 3) v :=
    eqDeriv (compDeriv (g := fun t : ℂ => t ^ 2) (f := fun t : ℂ => (t ^ 3)⁻¹) hsq hinv1)
      (by field_simp [hv3]; ring)
  intro i k
  fin_cases i
  · change HasDerivAt (fun t : ℂ => t ^ ((k : ℕ) + 1) * hD 0 k (t ^ 3))
      (3 * v ^ 2 * (v ^ ((k : ℕ) + 1) * (v ^ 3)⁻¹ * hD 1 k (v ^ 3))) v
    exact eqDeriv (hasDerivAt_v_pow_hD (p := 0) (by norm_num) k hv)
      (by simp only [pow_succ]; field_simp [hv0, hv3])
  · change HasDerivAt (fun t : ℂ => t ^ ((k : ℕ) + 1) * (t ^ 3)⁻¹ * hD 1 k (t ^ 3))
      (3 * v ^ 2 * (v ^ ((k : ℕ) + 1) * ((v ^ 3)⁻¹) ^ 2 * (hD 2 k (v ^ 3) - hD 1 k (v ^ 3)))) v
    have h1 := hasDerivAt_v_pow_hD (p := 1) (by norm_num) k hv
    have hmul : HasDerivAt (fun t : ℂ => (t ^ 3)⁻¹ * (t ^ ((k : ℕ) + 1) * hD 1 k (t ^ 3)))
        ((-(3 * v ^ 2) / (v ^ 3) ^ 2) * (v ^ ((k : ℕ) + 1) * hD 1 k (v ^ 3)) +
          (v ^ 3)⁻¹ * (3 * v ^ (k : ℕ) * hD 2 k (v ^ 3))) v := hinv1.mul h1
    have hfun : (fun t : ℂ => t ^ ((k : ℕ) + 1) * (t ^ 3)⁻¹ * hD 1 k (t ^ 3)) =
        fun t => (t ^ 3)⁻¹ * (t ^ ((k : ℕ) + 1) * hD 1 k (t ^ 3)) := by ext t; ring
    rw [hfun]
    exact eqDeriv hmul (by simp only [pow_succ]; field_simp [hv0, hv3]; ring)
  · change HasDerivAt (fun t : ℂ => t ^ ((k : ℕ) + 1) * ((t ^ 3)⁻¹) ^ 2 * (hD 2 k (t ^ 3) - hD 1 k (t ^ 3)))
      (3 * v ^ 2 * (v ^ ((k : ℕ) + 1) * ((v ^ 3)⁻¹) ^ 3 * (hD 3 k (v ^ 3) - 3 * hD 2 k (v ^ 3) + 2 * hD 1 k (v ^ 3)))) v
    have h2 := hasDerivAt_v_pow_hD (p := 2) (by norm_num) k hv
    have h1 := hasDerivAt_v_pow_hD (p := 1) (by norm_num) k hv
    have hdiff : HasDerivAt (fun t : ℂ => t ^ ((k : ℕ) + 1) * hD 2 k (t ^ 3) - t ^ ((k : ℕ) + 1) * hD 1 k (t ^ 3))
        (3 * v ^ (k : ℕ) * hD 3 k (v ^ 3) - 3 * v ^ (k : ℕ) * hD 2 k (v ^ 3)) v := h2.sub h1
    have hmul : HasDerivAt (fun t : ℂ => ((t ^ 3)⁻¹) ^ 2 * (t ^ ((k : ℕ) + 1) * hD 2 k (t ^ 3) - t ^ ((k : ℕ) + 1) * hD 1 k (t ^ 3)))
        ((-(6 * v ^ 2) / (v ^ 3) ^ 3) * (v ^ ((k : ℕ) + 1) * hD 2 k (v ^ 3) - v ^ ((k : ℕ) + 1) * hD 1 k (v ^ 3)) +
          ((v ^ 3)⁻¹) ^ 2 * (3 * v ^ (k : ℕ) * hD 3 k (v ^ 3) - 3 * v ^ (k : ℕ) * hD 2 k (v ^ 3))) v := hinv2.mul hdiff
    have hfun : (fun t : ℂ => t ^ ((k : ℕ) + 1) * ((t ^ 3)⁻¹) ^ 2 * (hD 2 k (t ^ 3) - hD 1 k (t ^ 3))) =
        fun t => ((t ^ 3)⁻¹) ^ 2 * (t ^ ((k : ℕ) + 1) * hD 2 k (t ^ 3) - t ^ ((k : ℕ) + 1) * hD 1 k (t ^ 3)) := by
      ext t; ring
    rw [hfun]
    exact eqDeriv hmul (by simp only [pow_succ]; field_simp [hv0, hv3]; ring)

private lemma W_u_mul_ω3 (v : ℂ) : W_u (ω3 * v) = W_u v * D_ω := by
  have hcube : (ω3 * v) ^ 3 = v ^ 3 := by rw [mul_pow, ω3_pow_three, one_mul]
  ext i k
  simp only [D_ω, Matrix.mul_diagonal]
  fin_cases i <;> simp [W_u, hcube, mul_pow] <;> ring

private noncomputable def M0_mat (u : ℂ) : M3 :=
  Matrix.of fun i k => match i.1 with
    | 0 => hD 0 k u
    | 1 => hD 1 k u
    | _ => hD 2 k u - hD 1 k u

private lemma M0_mat_det_zero : (M0_mat 0).det = 2 / 27 := by
  rw [Matrix.det_fin_three]
  simp only [M0_mat, Matrix.of_apply, hD_zero, r_val]
  norm_num

private lemma continuousAt_M0_mat_det : ContinuousAt (fun u => (M0_mat u).det) 0 := by
  have hcont_hD : ∀ p ≤ 2, ∀ k : Fin 3, ContinuousAt (hD p k) 0 := fun p hp k => by
    obtain ⟨d, hd, _⟩ := hasDerivAt_hD hp k (Metric.mem_ball_self (by norm_num))
    exact hd.continuousAt
  have hentry : ∀ i k : Fin 3, ContinuousAt (fun u => M0_mat u i k) 0 := by
    intro i k
    fin_cases i
    · exact hcont_hD 0 (by norm_num) k
    · exact hcont_hD 1 (by norm_num) k
    · exact (hcont_hD 2 (by norm_num) k).sub (hcont_hD 1 (by norm_num) k)
  simp only [Matrix.det_fin_three]
  fun_prop (disch := exact hentry _ _)

private lemma exists_η0 : ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 28 ∧
    ∀ u ∈ Metric.ball (0 : ℂ) η₀, (M0_mat u).det ≠ 0 := by
  have hopen : {u : ℂ | (M0_mat u).det ≠ 0} ∈ 𝓝 (0 : ℂ) :=
    continuousAt_M0_mat_det (isOpen_ne.mem_nhds (show (M0_mat 0).det ≠ 0 by rw [M0_mat_det_zero]; norm_num))
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hopen
  exact ⟨min r (1 / 28), lt_min hr (by norm_num), min_le_right _ _,
    fun u hu => hrsub (Metric.ball_subset_ball (min_le_left _ _) hu)⟩

private noncomputable def η0 : ℝ := Classical.choose exists_η0
private lemma η0_pos : 0 < η0 := (Classical.choose_spec exists_η0).1
private lemma η0_le : η0 ≤ 1 / 28 := (Classical.choose_spec exists_η0).2.1
private lemma M0_mat_det_ne_zero {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) η0) : (M0_mat u).det ≠ 0 :=
  (Classical.choose_spec exists_η0).2.2 u hu

private lemma W_u_det_ne_zero {v : ℂ} (hv0 : v ≠ 0) (hv : v ^ 3 ∈ Metric.ball (0 : ℂ) η0) :
    (W_u v).det ≠ 0 := by
  have hfac : W_u v =
      Matrix.diagonal ![1, (v ^ 3)⁻¹, ((v ^ 3)⁻¹) ^ 2] * M0_mat (v ^ 3) *
      Matrix.diagonal ![v, v ^ 2, v ^ 3] := by
    ext i k
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases k <;> simp [W_u, M0_mat] <;> ring
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_mul]
  have hv3 : v ^ 3 ≠ 0 := pow_ne_zero 3 hv0
  have h1 : (v ^ 3)⁻¹ * ((v ^ 3)⁻¹) ^ 2 ≠ 0 :=
    mul_ne_zero (inv_ne_zero hv3) (pow_ne_zero 2 (inv_ne_zero hv3))
  have h2 : (M0_mat (v ^ 3)).det ≠ 0 := M0_mat_det_ne_zero hv
  have h3 : v * v ^ 2 * v ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hv0 (pow_ne_zero 2 hv0)) hv3
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

private noncomputable def L_mat (z : ℂ) : M3 :=
  Matrix.of fun i j => match i.1, j.1 with
    | 0, 0 => 1
    | 1, 1 => -6 * z ^ 5
    | 2, 1 => -30 * z ^ 4
    | 2, 2 => 36 * z ^ 10
    | _, _ => 0

private noncomputable def L_mat_deriv (z : ℂ) : M3 :=
  Matrix.of fun i j => match i.1, j.1 with
    | 1, 1 => -30 * z ^ 4
    | 2, 1 => -120 * z ^ 3
    | 2, 2 => 360 * z ^ 9
    | _, _ => 0

private lemma hasMatDerivAt_L_mat (z : ℂ) : HasMatDerivAt L_mat (L_mat_deriv z) z := by
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp [L_mat, L_mat_deriv]
  · exact hasDerivAt_const z 1
  · exact hasDerivAt_const z 0
  · exact hasDerivAt_const z 0
  · exact hasDerivAt_const z 0
  · exact eqDeriv ((hasDerivAt_pow_nat 4 z).const_mul (-6))
      (by change (-6 : ℂ) * (((5 : ℕ) : ℂ) * z ^ 4) = -30 * z ^ 4; norm_num; ring)
  · exact hasDerivAt_const z 0
  · exact hasDerivAt_const z 0
  · exact eqDeriv ((hasDerivAt_pow_nat 3 z).const_mul (-30))
      (by change (-30 : ℂ) * (((4 : ℕ) : ℂ) * z ^ 3) = -120 * z ^ 3; norm_num; ring)
  · exact eqDeriv ((hasDerivAt_pow_nat 9 z).const_mul 36)
      (by change (36 : ℂ) * (((10 : ℕ) : ℂ) * z ^ 9) = 360 * z ^ 9; norm_num; ring)

private lemma L_mat_det (z : ℂ) : (L_mat z).det = -216 * z ^ 15 := by
  rw [Matrix.det_fin_three]
  simp [L_mat]; ring

private lemma L_mat_row0 (z : ℂ) (A : M3) (j : Fin 3) : (L_mat z * A) 0 j = A 0 j := by
  simp [L_mat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma L_W_u_ode_alg {z v : ℂ} (hv0 : v ≠ 0) (hv : v ^ 3 ∈ Metric.ball (0 : ℂ) (1 / 28))
    (hzv : v ^ 3 = 1 - z ^ 6) :
    L_mat_deriv z * W_u v + (-6 * z ^ 5) • (L_mat z * W_u_uDeriv v) = M_mat z * (L_mat z * W_u v) := by
  have hv3 : v ^ 3 ≠ 0 := pow_ne_zero 3 hv0
  have hz6_sub : z ^ 6 - 1 = -(v ^ 3) := by linear_combination hzv
  have hz6_eq : z ^ 6 = 1 - v ^ 3 := by linear_combination hzv
  ext i k
  fin_cases i
  · simp [L_mat_deriv, L_mat, M_mat, W_u_uDeriv, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [L_mat_deriv, L_mat, M_mat, W_u_uDeriv, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · have hode := frob_u_ode k hv
    set u : ℂ := v ^ 3
    set vk : ℂ := v ^ ((k : ℕ) + 1)
    set d0 : ℂ := hD 0 k u
    set d1 : ℂ := hD 1 k u
    set d2 : ℂ := hD 2 k u
    set d3 : ℂ := hD 3 k u
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_three,
      L_mat_deriv, L_mat, M_mat, W_u, W_u_uDeriv, p1, p2, p3, Matrix.of_apply]
    rw [hz6_sub]
    apply mul_right_cancel₀ (pow_ne_zero 3 hv3)
    change
      ((0 * (vk * d0) + -120 * z ^ 3 * (vk * u⁻¹ * d1) + 360 * z ^ 9 * (vk * (u⁻¹) ^ 2 * (d2 - d1))) +
        -6 * z ^ 5 * (0 * (vk * u⁻¹ * d1) + -30 * z ^ 4 * (vk * (u⁻¹) ^ 2 * (d2 - d1)) +
          36 * z ^ 10 * (vk * (u⁻¹) ^ 3 * (d3 - 3 * d2 + 2 * d1)))) * u ^ 3 =
      (-(-48 * z ^ 9 / (-u) ^ 3) * (1 * (vk * d0) + 0 * (vk * u⁻¹ * d1) + 0 * (vk * (u⁻¹) ^ 2 * (d2 - d1))) +
        -(z ^ 4 * (6 * z ^ 6 + 2) / (-u) ^ 2) * (0 * (vk * d0) + -6 * z ^ 5 * (vk * u⁻¹ * d1) + 0 * (vk * (u⁻¹) ^ 2 * (d2 - d1))) +
        -(6 * z ^ 5 / -u) * (0 * (vk * d0) + -30 * z ^ 4 * (vk * u⁻¹ * d1) + 36 * z ^ 10 * (vk * (u⁻¹) ^ 2 * (d2 - d1)))) * u ^ 3
    have hL :
        ((0 * (vk * d0) + -120 * z ^ 3 * (vk * u⁻¹ * d1) + 360 * z ^ 9 * (vk * (u⁻¹) ^ 2 * (d2 - d1))) +
          -6 * z ^ 5 * (0 * (vk * u⁻¹ * d1) + -30 * z ^ 4 * (vk * (u⁻¹) ^ 2 * (d2 - d1)) +
            36 * z ^ 10 * (vk * (u⁻¹) ^ 3 * (d3 - 3 * d2 + 2 * d1)))) * u ^ 3 =
        z ^ 3 * vk * (-120 * u ^ 2 * d1 + 360 * z ^ 6 * u * (d2 - d1) +
          (-6) * (-30 * z ^ 6 * u * (d2 - d1) + 36 * (z ^ 6) ^ 2 * (d3 - 3 * d2 + 2 * d1))) := by
      field_simp [hv3]; ring
    have hR :
        (-(-48 * z ^ 9 / (-u) ^ 3) * (1 * (vk * d0) + 0 * (vk * u⁻¹ * d1) + 0 * (vk * (u⁻¹) ^ 2 * (d2 - d1))) +
          -(z ^ 4 * (6 * z ^ 6 + 2) / (-u) ^ 2) * (0 * (vk * d0) + -6 * z ^ 5 * (vk * u⁻¹ * d1) + 0 * (vk * (u⁻¹) ^ 2 * (d2 - d1))) +
          -(6 * z ^ 5 / -u) * (0 * (vk * d0) + -30 * z ^ 4 * (vk * u⁻¹ * d1) + 36 * z ^ 10 * (vk * (u⁻¹) ^ 2 * (d2 - d1)))) * u ^ 3 =
        z ^ 3 * vk * (-48 * z ^ 6 * d0 + 6 * z ^ 6 * (6 * z ^ 6 + 2) * d1 - 180 * z ^ 6 * u * d1 +
          216 * (z ^ 6) ^ 2 * (d2 - d1)) := by
      field_simp [hv3]; ring
    rw [hL, hR, hz6_eq]
    linear_combination (-216 * z ^ 3 * vk) * hode

/-! Local branched coordinate `π_j(w) = u6 j + w^3` and `v_j(w)` -/

private noncomputable def Q0 (η : ℂ) : ℂ :=
  1 + (5 / 2 : ℂ) * η + (10 / 3 : ℂ) * η ^ 2 + (5 / 2 : ℂ) * η ^ 3 + η ^ 4 + (1 / 6 : ℂ) * η ^ 5

private lemma one_sub_pow_six_eq (j : Fin 6) (t : ℂ) :
    1 - (u6 j + t) ^ 6 = (-6 * (u6 j)⁻¹) * t * Q0 ((u6 j)⁻¹ * t) := by
  have hu0 : u6 j ≠ 0 := by intro h; have := u6_pow_six j; rw [h] at this; norm_num at this
  have hfac : u6 j + t = u6 j * (1 + (u6 j)⁻¹ * t) := by field_simp [hu0]
  rw [hfac, mul_pow, u6_pow_six, one_mul]
  simp only [Q0]
  ring

private lemma Q0_norm_sub_one_lt {η : ℂ} (hη : ‖η‖ < 1 / 10) : ‖Q0 η - 1‖ < 1 / 2 := by
  have h0 : 0 ≤ ‖η‖ := norm_nonneg η
  have h1 : Q0 η - 1 = (5 / 2 : ℂ) * η + (10 / 3 : ℂ) * η ^ 2 + (5 / 2 : ℂ) * η ^ 3 + η ^ 4 + (1 / 6 : ℂ) * η ^ 5 := by
    simp only [Q0]; ring
  rw [h1]
  have hn1 : ‖(5 / 2 : ℂ) * η‖ = (5 / 2 : ℝ) * ‖η‖ := by rw [norm_mul]; norm_num
  have hn2 : ‖(10 / 3 : ℂ) * η ^ 2‖ = (10 / 3 : ℝ) * ‖η‖ ^ 2 := by rw [norm_mul, norm_pow]; norm_num
  have hn3 : ‖(5 / 2 : ℂ) * η ^ 3‖ = (5 / 2 : ℝ) * ‖η‖ ^ 3 := by rw [norm_mul, norm_pow]; norm_num
  have hn4 : ‖η ^ 4‖ = ‖η‖ ^ 4 := norm_pow η 4
  have hn5 : ‖(1 / 6 : ℂ) * η ^ 5‖ = (1 / 6 : ℝ) * ‖η‖ ^ 5 := by rw [norm_mul, norm_pow]; norm_num
  calc ‖(5 / 2 : ℂ) * η + (10 / 3 : ℂ) * η ^ 2 + (5 / 2 : ℂ) * η ^ 3 + η ^ 4 + (1 / 6 : ℂ) * η ^ 5‖
      ≤ ‖(5 / 2 : ℂ) * η‖ + ‖(10 / 3 : ℂ) * η ^ 2‖ + ‖(5 / 2 : ℂ) * η ^ 3‖ + ‖η ^ 4‖ + ‖(1 / 6 : ℂ) * η ^ 5‖ := by
        linarith [norm_add_le ((5 / 2 : ℂ) * η + (10 / 3 : ℂ) * η ^ 2 + (5 / 2 : ℂ) * η ^ 3 + η ^ 4) ((1 / 6 : ℂ) * η ^ 5),
          norm_add_le ((5 / 2 : ℂ) * η + (10 / 3 : ℂ) * η ^ 2 + (5 / 2 : ℂ) * η ^ 3) (η ^ 4),
          norm_add_le ((5 / 2 : ℂ) * η + (10 / 3 : ℂ) * η ^ 2) ((5 / 2 : ℂ) * η ^ 3),
          norm_add_le ((5 / 2 : ℂ) * η) ((10 / 3 : ℂ) * η ^ 2)]
    _ = (5 / 2 : ℝ) * ‖η‖ + (10 / 3 : ℝ) * ‖η‖ ^ 2 + (5 / 2 : ℝ) * ‖η‖ ^ 3 + ‖η‖ ^ 4 + (1 / 6 : ℝ) * ‖η‖ ^ 5 := by
        rw [hn1, hn2, hn3, hn4, hn5]
    _ < (5 / 2 : ℝ) * (1 / 10) + (10 / 3 : ℝ) * (1 / 10) ^ 2 + (5 / 2 : ℝ) * (1 / 10) ^ 3 +
        (1 / 10) ^ 4 + (1 / 6 : ℝ) * (1 / 10) ^ 5 := by
        have hp2 : ‖η‖ ^ 2 < (1 / 10 : ℝ) ^ 2 := pow_lt_pow_left₀ hη h0 (by norm_num)
        have hp3 : ‖η‖ ^ 3 < (1 / 10 : ℝ) ^ 3 := pow_lt_pow_left₀ hη h0 (by norm_num)
        have hp4 : ‖η‖ ^ 4 < (1 / 10 : ℝ) ^ 4 := pow_lt_pow_left₀ hη h0 (by norm_num)
        have hp5 : ‖η‖ ^ 5 < (1 / 10 : ℝ) ^ 5 := pow_lt_pow_left₀ hη h0 (by norm_num)
        linarith
    _ < 1 / 2 := by norm_num

private lemma Q0_mem_slitPlane {η : ℂ} (hη : ‖η‖ < 1 / 10) : Q0 η ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hlt := Q0_norm_sub_one_lt hη
  have hre : |(Q0 η - 1).re| ≤ ‖Q0 η - 1‖ := Complex.abs_re_le_norm (Q0 η - 1)
  have hsub : (Q0 η - 1).re = (Q0 η).re - 1 := by simp
  rw [hsub] at hre
  linarith [(abs_le.mp hre).1]

private lemma Q0_norm_lt_two {η : ℂ} (hη : ‖η‖ < 1 / 10) : ‖Q0 η‖ < 2 := by
  have hlt := Q0_norm_sub_one_lt hη
  have h1 : Q0 η = 1 + (Q0 η - 1) := by ring
  rw [h1]
  calc ‖1 + (Q0 η - 1)‖ ≤ ‖(1 : ℂ)‖ + ‖Q0 η - 1‖ := norm_add_le _ _
    _ = 1 + ‖Q0 η - 1‖ := by rw [norm_one]
    _ < 2 := by linarith

private noncomputable def q_cb (η : ℂ) : ℂ := Complex.exp ((1 / 3 : ℂ) * Complex.log (Q0 η))

private lemma q_cb_pow_three {η : ℂ} (hη : ‖η‖ < 1 / 10) : q_cb η ^ 3 = Q0 η := by
  have hne : Q0 η ≠ 0 := Complex.slitPlane_ne_zero (Q0_mem_slitPlane hη)
  simp only [q_cb, ← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * ((1 / 3 : ℂ) * Complex.log (Q0 η)) = Complex.log (Q0 η) := by push_cast; ring
  rw [h, Complex.exp_log hne]

private lemma differentiableAt_q_cb {η : ℂ} (hη : ‖η‖ < 1 / 10) : DifferentiableAt ℂ q_cb η := by
  have hQ : DifferentiableAt ℂ Q0 η := by
    unfold Q0; fun_prop
  have hlog : DifferentiableAt ℂ (fun t => Complex.log (Q0 t)) η :=
    (Complex.hasDerivAt_log (Q0_mem_slitPlane hη)).differentiableAt.comp η hQ
  exact Complex.differentiableAt_exp.comp η ((differentiableAt_const (1 / 3 : ℂ)).mul hlog)

private noncomputable def c_j (j : Fin 6) : ℂ := Complex.exp ((1 / 3 : ℂ) * Complex.log (-6 * (u6 j)⁻¹))

private lemma c_j_pow_three (j : Fin 6) : c_j j ^ 3 = -6 * (u6 j)⁻¹ := by
  have hu0 : u6 j ≠ 0 := by intro h; have := u6_pow_six j; rw [h] at this; norm_num at this
  have hne : (-6 * (u6 j)⁻¹ : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (inv_ne_zero hu0)
  simp only [c_j, ← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * ((1 / 3 : ℂ) * Complex.log (-6 * (u6 j)⁻¹)) = Complex.log (-6 * (u6 j)⁻¹) := by
    push_cast; ring
  rw [h, Complex.exp_log hne]

private noncomputable def π_j (j : Fin 6) (w : ℂ) : ℂ := u6 j + w ^ 3

private noncomputable def v_j (j : Fin 6) (w : ℂ) : ℂ := c_j j * w * q_cb ((u6 j)⁻¹ * w ^ 3)

private lemma v_j_pow_three (j : Fin 6) {w : ℂ} (hw : ‖w‖ ^ 3 < 1 / 10) :
    v_j j w ^ 3 = 1 - π_j j w ^ 6 := by
  have hη : ‖(u6 j)⁻¹ * w ^ 3‖ < 1 / 10 := by
    rw [norm_mul, norm_inv, u6_norm, inv_one, one_mul, norm_pow]; exact hw
  simp only [v_j, π_j, mul_pow, c_j_pow_three, q_cb_pow_three hη]
  rw [one_sub_pow_six_eq]

private lemma v_j_mul_ω3 (j : Fin 6) (w : ℂ) : v_j j (ω3 * w) = ω3 * v_j j w := by
  have hcube : (ω3 * w) ^ 3 = w ^ 3 := by rw [mul_pow, ω3_pow_three, one_mul]
  simp only [v_j, hcube]; ring

private lemma π_j_mul_ω3 (j : Fin 6) (w : ℂ) : π_j j (ω3 * w) = π_j j w := by
  have hcube : (ω3 * w) ^ 3 = w ^ 3 := by rw [mul_pow, ω3_pow_three, one_mul]
  simp only [π_j, hcube]

private noncomputable def δ0 : ℝ := min (1 / 10) (η0 / 24)

private lemma δ0_pos : 0 < δ0 := lt_min (by norm_num) (by linarith [η0_pos])
private lemma δ0_le_tenth : δ0 ≤ 1 / 10 := min_le_left _ _
private lemma δ0_le_one : δ0 ≤ 1 := δ0_le_tenth.trans (by norm_num)

private lemma norm_pow_three_lt_tenth {w : ℂ} (hw : ‖w‖ < δ0) : ‖w‖ ^ 3 < 1 / 10 := by
  have h1 : ‖w‖ < 1 / 10 := lt_of_lt_of_le hw δ0_le_tenth
  have h0 : 0 ≤ ‖w‖ := norm_nonneg w
  calc ‖w‖ ^ 3 < (1 / 10 : ℝ) ^ 3 := pow_lt_pow_left₀ h1 h0 (by norm_num)
    _ < 1 / 10 := by norm_num

private lemma v_j_pow_three_mem_ball_η0 (j : Fin 6) {w : ℂ} (hw : ‖w‖ < δ0) :
    v_j j w ^ 3 ∈ Metric.ball (0 : ℂ) η0 := by
  have hw3 : ‖w‖ ^ 3 < 1 / 10 := norm_pow_three_lt_tenth hw
  have hη : ‖(u6 j)⁻¹ * w ^ 3‖ < 1 / 10 := by
    rw [norm_mul, norm_inv, u6_norm, inv_one, one_mul, norm_pow]; exact hw3
  rw [Metric.mem_ball, dist_zero_right, v_j_pow_three j hw3, π_j, one_sub_pow_six_eq]
  rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_inv, u6_norm, inv_one, mul_one, norm_pow]
  have h6 : ‖(6 : ℂ)‖ = 6 := by norm_num
  rw [h6]
  have hQ : ‖Q0 ((u6 j)⁻¹ * w ^ 3)‖ < 2 := Q0_norm_lt_two hη
  have hw_le1 : ‖w‖ ≤ 1 := (lt_of_lt_of_le hw δ0_le_one).le
  have hcube_le : ‖w‖ ^ 3 ≤ ‖w‖ := by
    have h0 := norm_nonneg w
    have hsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hw_lt_η : ‖w‖ < η0 / 24 := lt_of_lt_of_le hw (min_le_right _ _)
  calc 6 * ‖w‖ ^ 3 * ‖Q0 ((u6 j)⁻¹ * w ^ 3)‖
      ≤ 6 * ‖w‖ ^ 3 * 2 := mul_le_mul_of_nonneg_left hQ.le (by positivity)
    _ = 12 * ‖w‖ ^ 3 := by ring
    _ ≤ 12 * ‖w‖ := by linarith
    _ < 12 * (η0 / 24) := by linarith
    _ < η0 := by linarith [η0_pos]

private lemma π_j_ne_zero (j : Fin 6) {w : ℂ} (hw : ‖w‖ < δ0) : π_j j w ≠ 0 := by
  intro h0
  simp only [π_j] at h0
  have h1 : ‖u6 j‖ = ‖w ^ 3‖ := by
    have : u6 j = -(w ^ 3) := by linear_combination h0
    rw [this, norm_neg]
  rw [u6_norm, norm_pow] at h1
  linarith [norm_pow_three_lt_tenth hw]

private lemma v_j_ne_zero (j : Fin 6) {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < δ0) : v_j j w ≠ 0 := by
  intro h0
  have hw3 : ‖w‖ ^ 3 < 1 / 10 := norm_pow_three_lt_tenth hw
  have hη : ‖(u6 j)⁻¹ * w ^ 3‖ < 1 / 10 := by
    rw [norm_mul, norm_inv, u6_norm, inv_one, one_mul, norm_pow]; exact hw3
  have hcube : v_j j w ^ 3 = 0 := by rw [h0]; norm_num
  rw [v_j_pow_three j hw3, π_j, one_sub_pow_six_eq] at hcube
  have hu0 : u6 j ≠ 0 := by intro h; have := u6_pow_six j; rw [h] at this; norm_num at this
  have hne1 : (-6 * (u6 j)⁻¹ : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (inv_ne_zero hu0)
  have hne2 : w ^ 3 ≠ 0 := pow_ne_zero 3 hw0
  have hne3 : Q0 ((u6 j)⁻¹ * w ^ 3) ≠ 0 := Complex.slitPlane_ne_zero (Q0_mem_slitPlane hη)
  exact mul_ne_zero (mul_ne_zero hne1 hne2) hne3 hcube

private lemma π_j_pow_six_ne_one (j : Fin 6) {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < δ0) :
    π_j j w ^ 6 ≠ 1 := by
  intro h1
  have h0 : v_j j w ^ 3 = 0 := by rw [v_j_pow_three j (norm_pow_three_lt_tenth hw), h1, sub_self]
  exact pow_ne_zero 3 (v_j_ne_zero j hw0 hw) h0

private noncomputable def W_j (j : Fin 6) (w : ℂ) : M3 :=
  L_mat (π_j j w) * W_u (v_j j w)

private lemma W_j_mul_ω3 (j : Fin 6) (w : ℂ) : W_j j (ω3 * w) = W_j j w * D_ω := by
  simp only [W_j, π_j_mul_ω3, v_j_mul_ω3, W_u_mul_ω3, Matrix.mul_assoc]

private lemma W_j_det_ne_zero (j : Fin 6) {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < δ0) :
    (W_j j w).det ≠ 0 := by
  rw [W_j, Matrix.det_mul, L_mat_det]
  refine mul_ne_zero ?_ (W_u_det_ne_zero (v_j_ne_zero j hw0 hw) (v_j_pow_three_mem_ball_η0 j hw))
  exact mul_ne_zero (by norm_num) (pow_ne_zero 15 (π_j_ne_zero j hw))

private lemma W_j_mul_inv (j : Fin 6) {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < δ0) :
    W_j j w * (W_j j w)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (W_j j w) (IsUnit.mk0 _ (W_j_det_ne_zero j hw0 hw))

private lemma W_j_inv_mul (j : Fin 6) {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < δ0) :
    (W_j j w)⁻¹ * W_j j w = 1 :=
  Matrix.nonsing_inv_mul (W_j j w) (IsUnit.mk0 _ (W_j_det_ne_zero j hw0 hw))

private lemma differentiableAt_v_j (j : Fin 6) {w : ℂ} (hw : ‖w‖ < δ0) :
    DifferentiableAt ℂ (v_j j) w := by
  have hη : ‖(u6 j)⁻¹ * w ^ 3‖ < 1 / 10 := by
    rw [norm_mul, norm_inv, u6_norm, inv_one, one_mul, norm_pow]; exact norm_pow_three_lt_tenth hw
  have hpoly : DifferentiableAt ℂ (fun t : ℂ => (u6 j)⁻¹ * t ^ 3) w :=
    (differentiableAt_const ((u6 j)⁻¹)).mul (differentiableAt_id.fun_pow 3)
  have hq := (differentiableAt_q_cb hη).comp w hpoly
  exact ((differentiableAt_const (c_j j)).mul differentiableAt_id).mul hq

private lemma hasMatDerivAt_W_j (j : Fin 6) {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < δ0) :
    HasMatDerivAt (W_j j) ((3 * w ^ 2) • (M_mat (π_j j w) * W_j j w)) w := by
  have hv_diff : DifferentiableAt ℂ (v_j j) w := differentiableAt_v_j j hw
  have hv_hd : HasDerivAt (v_j j) (deriv (v_j j) w) w := hv_diff.hasDerivAt
  have hπ_hd : HasDerivAt (π_j j) (3 * w ^ 2) w := (hasDerivAt_cube w).const_add (u6 j)
  -- Differentiate `v_j j t ^ 3 = 1 - π_j j t ^ 6` near `w`:
  have hev : (fun t => v_j j t ^ 3) =ᶠ[𝓝 w] (fun t => 1 - π_j j t ^ 6) := by
    filter_upwards [Metric.ball_mem_nhds w (sub_pos.mpr hw)] with t ht
    have ht_lt : ‖t‖ < δ0 := by
      have hdist : ‖t - w‖ < δ0 - ‖w‖ := by simpa [Metric.mem_ball, dist_eq_norm] using ht
      have htri : ‖t‖ ≤ ‖t - w‖ + ‖w‖ := by simpa [sub_add_cancel] using norm_add_le (t - w) w
      linarith
    exact v_j_pow_three j (norm_pow_three_lt_tenth ht_lt)
  have hd_lhs : HasDerivAt (fun t : ℂ => v_j j t ^ 3) (3 * v_j j w ^ 2 * deriv (v_j j) w) w :=
    compDeriv (hasDerivAt_cube (v_j j w)) hv_hd
  have h6 : HasDerivAt (fun t : ℂ => t ^ 6) (6 * π_j j w ^ 5) (π_j j w) :=
    eqDeriv (hasDerivAt_pow_nat 5 (π_j j w)) (by norm_num)
  have hd_rhs : HasDerivAt (fun t : ℂ => 1 - π_j j t ^ 6) (-6 * π_j j w ^ 5 * (3 * w ^ 2)) w :=
    eqDeriv ((compDeriv h6 hπ_hd).const_sub 1) (by ring)
  have hv_rel : 3 * v_j j w ^ 2 * deriv (v_j j) w = -6 * π_j j w ^ 5 * (3 * w ^ 2) :=
    (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  have hL : HasMatDerivAt (fun t => L_mat (π_j j t)) ((3 * w ^ 2) • L_mat_deriv (π_j j w)) w := by
    intro a b
    exact eqDeriv (compDeriv (hasMatDerivAt_L_mat (π_j j w) a b) hπ_hd)
      (by simp only [Matrix.smul_apply, smul_eq_mul]; ring)
  have hv3_ball : v_j j w ^ 3 ∈ Metric.ball (0 : ℂ) (1 / 28) :=
    Metric.ball_subset_ball η0_le (v_j_pow_three_mem_ball_η0 j hw)
  have hWu : HasMatDerivAt (fun t => W_u (v_j j t))
      ((-6 * π_j j w ^ 5 * (3 * w ^ 2)) • W_u_uDeriv (v_j j w)) w := by
    have hW := hasMatDerivAt_W_u (v_j_ne_zero j hw0 hw) hv3_ball
    intro a b
    exact eqDeriv (compDeriv (hW a b) hv_hd)
      (by simp only [Matrix.smul_apply, smul_eq_mul]; rw [← hv_rel]; ring)
  have hprod := hasMatDerivAt_mul hL hWu
  have halg := L_W_u_ode_alg (v_j_ne_zero j hw0 hw) hv3_ball (v_j_pow_three j (norm_pow_three_lt_tenth hw))
  have heq : ((3 * w ^ 2) • L_mat_deriv (π_j j w)) * W_u (v_j j w) +
      L_mat (π_j j w) * ((-6 * π_j j w ^ 5 * (3 * w ^ 2)) • W_u_uDeriv (v_j j w)) =
      (3 * w ^ 2) • (M_mat (π_j j w) * W_j j w) := by
    calc ((3 * w ^ 2) • L_mat_deriv (π_j j w)) * W_u (v_j j w) +
          L_mat (π_j j w) * ((-6 * π_j j w ^ 5 * (3 * w ^ 2)) • W_u_uDeriv (v_j j w))
        = (3 * w ^ 2) • (L_mat_deriv (π_j j w) * W_u (v_j j w) +
            (-6 * π_j j w ^ 5) • (L_mat (π_j j w) * W_u_uDeriv (v_j j w))) := by
            ext a b; simp; ring
      _ = (3 * w ^ 2) • (M_mat (π_j j w) * (L_mat (π_j j w) * W_u (v_j j w))) := by rw [halg]
      _ = (3 * w ^ 2) • (M_mat (π_j j w) * W_j j w) := rfl
  rwa [heq] at hprod

/-! ### Part 6: Elementary cube-root path lifting and Transport Matching Lemma -/

private lemma exists_cube_root_lift (c : unitInterval → ℂ) (hc : Continuous c)
    (hne : ∀ t : unitInterval, c t ≠ 0) (w₀ : ℂ) (hw₀ : w₀ ^ 3 = c 0) :
    ∃ w : unitInterval → ℂ, Continuous w ∧ w 0 = w₀ ∧ ∀ t : unitInterval, w t ^ 3 = c t := by
  let U : unitInterval → Set unitInterval := fun t₀ => {t | ‖c t / c t₀ - 1‖ < 1 / 2}
  have hU_open : ∀ t₀, IsOpen (U t₀) := fun t₀ =>
    (isOpen_lt ((hc.div_const (c t₀)).sub continuous_const).norm continuous_const)
  have hcov : (Set.univ : Set unitInterval) ⊆ ⋃ t₀, U t₀ := fun t _ =>
    Set.mem_iUnion.mpr ⟨t, by simp [U, div_self (hne t)]⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU_open hcov
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    have hpos : (0 : ℝ) < 1 / δ := div_pos one_pos hδ
    simp only [Nat.cast_zero] at hN
    linarith
  have hinv_lt : (1 : ℝ) / (N : ℝ) < δ := by
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hNr]; have := (div_lt_iff₀ hδ).mp hN; linarith
  have hstep_slit : ∀ k (hk : k < N), ∀ t : unitInterval,
      (k : ℝ) / N ≤ (t : ℝ) → (t : ℝ) ≤ (k + 1 : ℝ) / N →
      c t / c (FlatCocycle.mkI k N (Nat.le_of_lt hk) hN_pos) ∈ Complex.slitPlane := by
    intro k hk t hlo hhi
    let tk := FlatCocycle.mkI k N (Nat.le_of_lt hk) hN_pos
    obtain ⟨t₀, ht₀⟩ := hleb tk (Set.mem_univ tk)
    have htk_in : ‖c tk / c t₀ - 1‖ < 1 / 2 := ht₀ (Metric.mem_ball_self hδ)
    have ht_in : ‖c t / c t₀ - 1‖ < 1 / 2 := by
      apply ht₀
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |(t : ℝ) - (k : ℝ) / N| < δ
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      have : (k + 1 : ℝ) / N - (k : ℝ) / N = 1 / N := by ring
      linarith
    rw [Complex.mem_slitPlane_iff]
    left
    have hrew : c t / c tk = (c t / c t₀) / (c tk / c t₀) := by field_simp [hne tk, hne t₀]
    rw [hrew, Complex.div_re]
    have ha_re : 1 / 2 < (c tk / c t₀).re := by
      have hlt := lt_of_le_of_lt (Complex.abs_re_le_norm (c tk / c t₀ - 1)) htk_in
      have h1 := (abs_lt.mp hlt).1
      simp only [Complex.sub_re, Complex.one_re] at h1; linarith
    have hb_re : 1 / 2 < (c t / c t₀).re := by
      have hlt := lt_of_le_of_lt (Complex.abs_re_le_norm (c t / c t₀ - 1)) ht_in
      have h1 := (abs_lt.mp hlt).1
      simp only [Complex.sub_re, Complex.one_re] at h1; linarith
    have ha_im : |(c tk / c t₀).im| < 1 / 2 := by
      have := lt_of_le_of_lt (Complex.abs_im_le_norm (c tk / c t₀ - 1)) htk_in
      simpa using this
    have hb_im : |(c t / c t₀).im| < 1 / 2 := by
      have := lt_of_le_of_lt (Complex.abs_im_le_norm (c t / c t₀ - 1)) ht_in
      simpa using this
    have hns : 0 < Complex.normSq (c tk / c t₀) := Complex.normSq_pos.mpr (div_ne_zero (hne tk) (hne t₀))
    have hprod_re : 1 / 4 < (c t / c t₀).re * (c tk / c t₀).re := by nlinarith
    have hprod_im : -(1 / 4 : ℝ) < (c t / c t₀).im * (c tk / c t₀).im := by
      have h1 := abs_lt.mp ha_im
      have h2 := abs_lt.mp hb_im
      nlinarith
    have hnum_pos : 0 < (c t / c t₀).re * (c tk / c t₀).re + (c t / c t₀).im * (c tk / c t₀).im := by linarith
    rw [← add_div]
    exact div_pos hnum_pos hns
  -- Build continuous lift `w_k` on `[0, k/N]` (constant after `k/N`) by induction on `k ≤ N`:
  have hind : ∀ k (hk : k ≤ N), ∃ w : unitInterval → ℂ, Continuous w ∧ w 0 = w₀ ∧
      ∀ t : unitInterval, (t : ℝ) ≤ (k : ℝ) / N → w t ^ 3 = c t := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ => w₀, continuous_const, rfl, fun t ht => ?_⟩
      have ht0 : t = 0 := by
        ext; simp only [Nat.cast_zero, zero_div] at ht; exact le_antisymm ht t.2.1
      rw [ht0, hw₀]
    | succ k ih =>
      obtain ⟨wprev, hwprev_cont, hwprev0, hwprev3⟩ := ih (Nat.le_of_lt hk)
      let tk := FlatCocycle.mkI k N (Nat.le_of_lt hk) hN_pos
      let cloc : unitInterval → ℂ := fun t =>
        wprev tk * Complex.exp ((1 / 3 : ℂ) * Complex.log (c (Set.projIcc (0 : ℝ) 1 zero_le_one
          (min ((k + 1 : ℝ) / N) (max ((k : ℝ) / N) (t : ℝ)))) / c tk))
      have hcloc_cont : Continuous cloc := by
        refine continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul ?_))
        rw [continuous_iff_continuousAt]
        intro t
        have hmem_Icc : min ((k + 1 : ℝ) / N) (max ((k : ℝ) / N) (t : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
          have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
          constructor
          · exact le_min (div_nonneg (by positivity) hNr.le)
              ((div_nonneg (Nat.cast_nonneg k) hNr.le).trans (le_max_left _ _))
          · exact (min_le_left _ _).trans ((div_le_one hNr).mpr (by exact_mod_cast hk))
        let u_t := Set.projIcc (0 : ℝ) 1 zero_le_one (min ((k + 1 : ℝ) / N) (max ((k : ℝ) / N) (t : ℝ)))
        have hu_val : (u_t : ℝ) = min ((k + 1 : ℝ) / N) (max ((k : ℝ) / N) (t : ℝ)) :=
          congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem_Icc)
        have hslit : c u_t / c tk ∈ Complex.slitPlane := by
          refine hstep_slit k hk u_t ?_ ?_
          · rw [hu_val]
            exact le_min (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N)) (le_max_left _ _)
          · rw [hu_val]; exact min_le_left _ _
        have hinner : Continuous (fun s : unitInterval =>
            c (Set.projIcc (0 : ℝ) 1 zero_le_one (min ((k + 1 : ℝ) / N) (max ((k : ℝ) / N) (s : ℝ)))) / c tk) :=
          (hc.comp (continuous_projIcc.comp (continuous_const.min (continuous_const.max continuous_subtype_val)))).div_const _
        exact ContinuousAt.comp (g := Complex.log)
          (f := fun s : unitInterval =>
            c (Set.projIcc (0 : ℝ) 1 zero_le_one (min ((k + 1 : ℝ) / N) (max ((k : ℝ) / N) (s : ℝ)))) / c tk)
          (Complex.hasDerivAt_log hslit).continuousAt (hinner.continuousAt (x := t))
      let wnext : unitInterval → ℂ := fun t => if (t : ℝ) ≤ (k : ℝ) / N then wprev t else cloc t
      have hwnext_cont : Continuous wnext := by
        refine Continuous.if_le hwprev_cont hcloc_cont continuous_subtype_val continuous_const fun t ht => ?_
        have httk : t = tk := by ext; exact ht
        have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (min ((k + 1 : ℝ) / N) (max ((k : ℝ) / N) (t : ℝ))) = tk := by
          have h1 : max ((k : ℝ) / N) (t : ℝ) = (k : ℝ) / N := by rw [ht, max_self]
          have h2 : min ((k + 1 : ℝ) / N) ((k : ℝ) / N) = (k : ℝ) / N :=
            min_eq_right (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N))
          rw [h1, h2]
          have hmem : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := tk.2
          rw [Set.projIcc_of_mem zero_le_one hmem]; rfl
        dsimp only [cloc]
        rw [hproj, httk, div_self (hne tk), Complex.log_one, mul_zero, Complex.exp_zero, mul_one]
      refine ⟨wnext, hwnext_cont, ?_, fun t ht => ?_⟩
      · have h0le : (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) :=
          div_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) N)
        simp only [wnext, Set.Icc.coe_zero, if_pos h0le]
        exact hwprev0
      · by_cases hle : (t : ℝ) ≤ (k : ℝ) / N
        · simp only [wnext, if_pos hle]
          exact hwprev3 t hle
        · simp only [wnext, if_neg hle]
          have hgt : (k : ℝ) / N ≤ (t : ℝ) := le_of_not_ge hle
          have hlt' : (t : ℝ) ≤ ((k : ℝ) + 1) / N := by simpa using ht
          have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (min ((k + 1 : ℝ) / N) (max ((k : ℝ) / N) (t : ℝ))) = t := by
            rw [max_eq_right hgt, min_eq_right hlt', Set.projIcc_of_mem zero_le_one t.2]
          have hwtk3 : wprev tk ^ 3 = c tk := hwprev3 tk le_rfl
          have hne_div : c t / c tk ≠ 0 := div_ne_zero (hne t) (hne tk)
          simp only [cloc, hproj, mul_pow, hwtk3, ← Complex.exp_nat_mul]
          have hexp : ((3 : ℕ) : ℂ) * ((1 / 3 : ℂ) * Complex.log (c t / c tk)) = Complex.log (c t / c tk) := by
            push_cast; ring
          rw [hexp, Complex.exp_log hne_div, mul_div_cancel₀ _ (hne tk)]
  obtain ⟨w, hw_cont, hw0, hw3⟩ := hind N le_rfl
  refine ⟨w, hw_cont, hw0, fun t => hw3 t ?_⟩
  rw [div_self (Nat.cast_ne_zero.mpr hN_pos.ne')]
  exact t.2.2

private lemma transport_eq_W_mul_inv (j : Fin 6) {a b : U6} (σ : Path a b)
    (w : unitInterval → ℂ) (hw_cont : Continuous w)
    (hw_norm : ∀ t : unitInterval, w t ≠ 0 ∧ ‖w t‖ < δ0)
    (hw_proj : ∀ t : unitInterval, (σ t).1 = ((π_j j (w t) : ℂ) : OnePoint ℂ)) :
    odeCocycle.transport σ = W_j j (w 1) * (W_j j (w 0))⁻¹ := by
  -- Cover `unitInterval` by finite charts `odeCocycle.V (σ t₀)`:
  have hcov : (Set.univ : Set unitInterval) ⊆ ⋃ t₀ : unitInterval, σ ⁻¹' odeCocycle.V (σ t₀) :=
    fun t _ => Set.mem_iUnion.mpr ⟨t, odeCocycle.mem_V (σ t)⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun t₀ => (odeCocycle.isOpen_V (σ t₀)).preimage σ.continuous) hcov
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hpos : (0 : ℝ) < 1 / δ := div_pos one_pos hδ
    simp only [Nat.cast_zero] at hn
    linarith
  have hinv_lt : (1 : ℝ) / (n : ℝ) < δ := by
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    rw [div_lt_iff₀ hnr]; have := (div_lt_iff₀ hδ).mp hn; linarith
  have hfine_fin : ∀ k (hk : k < n), ∃ t₀ : unitInterval, ∀ t : unitInterval,
      (k : ℝ) / n ≤ (t : ℝ) → (t : ℝ) ≤ (k + 1 : ℝ) / n → σ t ∈ odeCocycle.V (σ t₀) := by
    intro k hk
    let tk := FlatCocycle.mkI k n (Nat.le_of_lt hk) hn_pos
    obtain ⟨t₀, ht₀⟩ := hleb tk (Set.mem_univ tk)
    refine ⟨t₀, fun t hlo hhi => ht₀ ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |(t : ℝ) - (k : ℝ) / n| < δ
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    have : (k + 1 : ℝ) / n - (k : ℝ) / n = 1 / n := by ring
    linarith
  have hfine : odeCocycle.IsFine σ n :=
    ⟨hn_pos, fun k hk => let ⟨t₀, ht₀⟩ := hfine_fin k hk; ⟨σ t₀, ht₀⟩⟩
  -- On each interval `[k/n, (k+1)/n]`, `segStep = W_j j (w ((k+1)/n)) * (W_j j (w (k/n)))⁻¹`:
  have hseg : ∀ k (hk : k < n),
      odeCocycle.segStep σ n k hfine hk =
        W_j j (w (FlatCocycle.mkI (k + 1) n hk hn_pos)) *
          (W_j j (w (FlatCocycle.mkI k n (Nat.le_of_lt hk) hn_pos)))⁻¹ := by
    intro k hk
    obtain ⟨t₀, ht₀⟩ := hfine_fin k hk
    rw [odeCocycle.segStep_eq_step σ.continuous hfine hk ht₀]
    set z₀ : ℂ := π_j j (w t₀)
    have hz₀_eq : (σ t₀).1 = (z₀ : OnePoint ℂ) := hw_proj t₀
    have hz₀_6 : z₀ ^ 6 ≠ 1 := π_j_pow_six_ne_one j (hw_norm t₀).1 (hw_norm t₀).2
    -- Prove `r ↦ odeΨ (σ t₀) (σ r) * W_j j (w r)` is constant on `[k/n, (k+1)/n]`:
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    let a' : ℝ := (k : ℝ) / n
    let b' : ℝ := (k + 1 : ℝ) / n
    have hab : a' ≤ b' := div_le_div_of_nonneg_right (by linarith) hn_r.le
    have h0a : 0 ≤ a' := div_nonneg (Nat.cast_nonneg k) hn_r.le
    have hb1 : b' ≤ 1 := (div_le_one hn_r).mpr (by exact_mod_cast hk)
    let f_I : ℝ → unitInterval := fun r => Set.projIcc (0 : ℝ) 1 zero_le_one r
    have hconst : odeΨ (σ t₀) (σ (f_I b')) * W_j j (w (f_I b')) =
        odeΨ (σ t₀) (σ (f_I a')) * W_j j (w (f_I a')) := by
      refine const_on_Icc_of_locally_const (f := fun r => odeΨ (σ t₀) (σ (f_I r)) * W_j j (w (f_I r)))
        hab (fun r hr => ?_) b' ⟨hab, le_rfl⟩
      have hrmem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨h0a.trans hr.1, hr.2.trans hb1⟩
      have hrval : (f_I r : ℝ) = r := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hrmem)
      have hmemV : σ (f_I r) ∈ odeCocycle.V (σ t₀) := ht₀ (f_I r) (hrval.symm ▸ hr.1) (hrval.symm ▸ hr.2)
      -- Open neighborhood of `w (f_I r)` in `ball 0 δ0 \ {0}` mapping into `ball z₀ (δ_fin z₀ hz₀_6)`:
      have hπ_in : π_j j (w (f_I r)) ∈ Metric.ball z₀ (δ_fin z₀ hz₀_6) := by
        simp only [odeCocycle, odeV, hz₀_eq, dif_pos hz₀_6, Set.mem_preimage, hw_proj (f_I r)] at hmemV
        obtain ⟨z', hz', hzeq⟩ := hmemV
        rwa [← OnePoint.coe_eq_coe.mp hzeq]
      have hW_open : IsOpen ((Metric.ball (0 : ℂ) δ0 \ {0}) ∩ (π_j j) ⁻¹' Metric.ball z₀ (δ_fin z₀ hz₀_6)) :=
        (Metric.isOpen_ball.sdiff isClosed_singleton).inter
          (Metric.isOpen_ball.preimage (continuous_const.add (continuous_pow 3)))
      have hw_mem : w (f_I r) ∈ (Metric.ball (0 : ℂ) δ0 \ {0}) ∩ (π_j j) ⁻¹' Metric.ball z₀ (δ_fin z₀ hz₀_6) :=
        ⟨⟨by simpa [Metric.mem_ball, dist_zero_right] using (hw_norm (f_I r)).2, (hw_norm (f_I r)).1⟩, hπ_in⟩
      obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp hW_open (w (f_I r)) hw_mem
      -- On `Metric.ball (w (f_I r)) ρ`, `u ↦ G_fin z₀ hz₀_6 (π_j j u) * W_j j u` has derivative `0`:
      have hball_const : ∀ u ∈ Metric.ball (w (f_I r)) ρ,
          G_fin z₀ hz₀_6 (π_j j u) * W_j j u = G_fin z₀ hz₀_6 (π_j j (w (f_I r))) * W_j j (w (f_I r)) := by
        intro u hu
        ext p q
        refine Metric.isOpen_ball.is_const_of_deriv_eq_zero
          (f := fun t => (G_fin z₀ hz₀_6 (π_j j t) * W_j j t) p q)
          (convex_ball (w (f_I r)) ρ).isPreconnected ?_ ?_ hu (Metric.mem_ball_self hρ)
        · intro t ht
          have ht_in := hρsub ht
          have ht0 : t ≠ 0 := ht_in.1.2
          have htδ : ‖t‖ < δ0 := by simpa [Metric.mem_ball, dist_zero_right] using ht_in.1.1
          have hπ_hd : HasDerivAt (π_j j) (3 * t ^ 2) t := (hasDerivAt_cube t).const_add (u6 j)
          have hG : HasMatDerivAt (fun s => G_fin z₀ hz₀_6 (π_j j s))
              ((3 * t ^ 2) • (-(G_fin z₀ hz₀_6 (π_j j t) * M_mat (π_j j t)))) t := by
            intro i₁ i₂
            exact eqDeriv (compDeriv ((FG_fin_spec z₀ hz₀_6).2.2.2.2.1 (π_j j t) ht_in.2 i₁ i₂) hπ_hd)
              (by simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring)
          exact (hasMatDerivAt_mul hG (hasMatDerivAt_W_j j ht0 htδ) p q).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht_in := hρsub ht
          have ht0 : t ≠ 0 := ht_in.1.2
          have htδ : ‖t‖ < δ0 := by simpa [Metric.mem_ball, dist_zero_right] using ht_in.1.1
          have hπ_hd : HasDerivAt (π_j j) (3 * t ^ 2) t := (hasDerivAt_cube t).const_add (u6 j)
          have hG : HasMatDerivAt (fun s => G_fin z₀ hz₀_6 (π_j j s))
              ((3 * t ^ 2) • (-(G_fin z₀ hz₀_6 (π_j j t) * M_mat (π_j j t)))) t := by
            intro i₁ i₂
            exact eqDeriv (compDeriv ((FG_fin_spec z₀ hz₀_6).2.2.2.2.1 (π_j j t) ht_in.2 i₁ i₂) hπ_hd)
              (by simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring)
          have hprod := hasMatDerivAt_mul hG (hasMatDerivAt_W_j j ht0 htδ) p q
          have hzero : (((3 * t ^ 2) • (-(G_fin z₀ hz₀_6 (π_j j t) * M_mat (π_j j t)))) * W_j j t +
              G_fin z₀ hz₀_6 (π_j j t) * ((3 * t ^ 2) • (M_mat (π_j j t) * W_j j t))) p q = 0 := by
            have hmat : ((3 * t ^ 2) • (-(G_fin z₀ hz₀_6 (π_j j t) * M_mat (π_j j t)))) * W_j j t +
                G_fin z₀ hz₀_6 (π_j j t) * ((3 * t ^ 2) • (M_mat (π_j j t) * W_j j t)) = 0 := by
              rw [Matrix.smul_mul, Matrix.mul_smul, neg_mul, Matrix.mul_assoc, smul_neg, neg_add_cancel]
            rw [hmat]; rfl
          rw [hzero] at hprod
          exact hprod.deriv
      have hcont_wf : Continuous (fun s => w (f_I s)) := hw_cont.comp continuous_projIcc
      obtain ⟨ε, hε, hεsub⟩ := Metric.continuousAt_iff.mp hcont_wf.continuousAt ρ hρ
      refine ⟨ε, hε, fun s hs hsr => ?_⟩
      have hws : w (f_I s) ∈ Metric.ball (w (f_I r)) ρ := hεsub (by simpa [Real.dist_eq] using hsr)
      have hΨ_eq : ∀ q : unitInterval, odeΨ (σ t₀) (σ q) = G_fin z₀ hz₀_6 (π_j j (w q)) := fun q => by
        simp only [odeΨ, hz₀_eq, dif_pos hz₀_6, hw_proj q]
      rw [hΨ_eq (f_I s), hΨ_eq (f_I r)]
      exact hball_const (w (f_I s)) hws
    have hfa : f_I a' = FlatCocycle.mkI k n (Nat.le_of_lt hk) hn_pos := by
      simp only [f_I]; rw [Set.projIcc_of_mem zero_le_one ⟨h0a, hab.trans hb1⟩]; ext; rfl
    have hfb : f_I b' = FlatCocycle.mkI (k + 1) n hk hn_pos := by
      simp only [f_I]; rw [Set.projIcc_of_mem zero_le_one ⟨h0a.trans hab, hb1⟩]
      ext; simp [b', FlatCocycle.mkI]
    rw [hfa, hfb] at hconst
    let tk := FlatCocycle.mkI k n (Nat.le_of_lt hk) hn_pos
    let tk1 := FlatCocycle.mkI (k + 1) n hk hn_pos
    have hmem_k : σ tk ∈ odeCocycle.V (σ t₀) :=
      ht₀ tk le_rfl (div_le_div_of_nonneg_right (by linarith) hn_r.le)
    have hmem_k1 : σ tk1 ∈ odeCocycle.V (σ t₀) :=
      ht₀ tk1 (div_le_div_of_nonneg_right (by push_cast; linarith) hn_r.le)
        (by change ((k + 1 : ℕ) : ℝ) / n ≤ (k + 1 : ℝ) / n; push_cast; exact le_rfl)
    calc odeCocycle.step (σ t₀) (σ tk) (σ tk1)
        = (odeΦ (σ t₀) (σ tk1) * odeΨ (σ t₀) (σ tk)) * (W_j j (w tk) * (W_j j (w tk))⁻¹) := by
            rw [W_j_mul_inv j (hw_norm tk).1 (hw_norm tk).2, Matrix.mul_one]; rfl
      _ = odeΦ (σ t₀) (σ tk1) * (odeΨ (σ t₀) (σ tk) * W_j j (w tk)) * (W_j j (w tk))⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = odeΦ (σ t₀) (σ tk1) * (odeΨ (σ t₀) (σ tk1) * W_j j (w tk1)) * (W_j j (w tk))⁻¹ := by
            rw [← hconst]
      _ = (odeΦ (σ t₀) (σ tk1) * odeΨ (σ t₀) (σ tk1)) * W_j j (w tk1) * (W_j j (w tk))⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = W_j j (w tk1) * (W_j j (w tk))⁻¹ := by
            have h1 := odeCocycle.mul_inv (σ t₀) (σ tk1) hmem_k1
            dsimp only [odeCocycle] at h1
            rw [h1, Matrix.one_mul]
  -- Telescope `prodStep` over `k = 0, ..., n`:
  have htele : ∀ k (hk : k ≤ n),
      odeCocycle.prodStep σ n hfine k =
        W_j j (w (FlatCocycle.mkI k n hk hn_pos)) * (W_j j (w 0))⁻¹ := by
    intro k hk
    induction k with
    | zero =>
      have h0 : FlatCocycle.mkI 0 n (Nat.zero_le n) hn_pos = 0 := by ext; simp [FlatCocycle.mkI]
      rw [odeCocycle.prodStep_zero, h0, W_j_mul_inv j (hw_norm 0).1 (hw_norm 0).2]
    | succ k ih =>
      let tk := FlatCocycle.mkI k n (Nat.le_of_lt hk) hn_pos
      let tk1 := FlatCocycle.mkI (k + 1) n hk hn_pos
      rw [odeCocycle.prodStep_succ hfine hk, hseg k hk, ih (Nat.le_of_lt hk)]
      calc (W_j j (w tk1) * (W_j j (w tk))⁻¹) * (W_j j (w tk) * (W_j j (w 0))⁻¹)
          = W_j j (w tk1) * ((W_j j (w tk))⁻¹ * W_j j (w tk)) * (W_j j (w 0))⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = W_j j (w tk1) * (W_j j (w 0))⁻¹ := by
              rw [W_j_inv_mul j (hw_norm tk).1 (hw_norm tk).2, Matrix.mul_one]
  rw [odeCocycle.transport_eq_prodTransport σ hfine, FlatCocycle.prodTransport, htele n le_rfl]
  have h1 : FlatCocycle.mkI n n le_rfl hn_pos = 1 := by
    ext; change (n : ℝ) / n = 1; exact div_self (Nat.cast_ne_zero.mpr hn_pos.ne')
  rw [h1]

/-! ### Part 7: Order-3 local monodromies, vanishing near singularities, and `OMA.solution` -/

private lemma transport_smallCircleLoop_pow_three (j : Fin 6) (r : ℝ)
    (hr : 0 < r) (hsep : ∀ i : Fin 6, i ≠ j → r < ‖u6 i - u6 j‖) :
    (odeCocycle.transport (smallCircleLoop u6 j r hr hsep)) ^ 3 = 1 := by
  let r' : ℝ := min r (δ0 ^ 3 / 2)
  have hr' : 0 < r' := lt_min hr (by have := δ0_pos; positivity)
  have hr'_le : r' ≤ r := min_le_left _ _
  have hr'_lt : r' < δ0 ^ 3 := by
    have h1 : r' ≤ δ0 ^ 3 / 2 := min_le_right _ _
    have h2 : 0 < δ0 ^ 3 := pow_pos δ0_pos 3
    linarith
  have hsep' : ∀ i : Fin 6, i ≠ j → r' < ‖u6 i - u6 j‖ := fun i hi => lt_of_le_of_lt hr'_le (hsep i hi)
  -- Radial segment from `u6 j + r` to `u6 j + r'`:
  have hrad_mem : ∀ rad : ℝ, 0 < rad → rad ≤ r → ∀ θ : ℝ,
      ∀ i : Fin 6, ((u6 j + (rad : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) : ℂ) : OnePoint ℂ) ≠ (u6 i : OnePoint ℂ) := by
    intro rad hrad hrad_le θ i h
    have heq := OnePoint.coe_eq_coe.mp h
    have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))‖ = 1 := by
      have : 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    by_cases hij : i = j
    · subst hij
      have h0 : (rad : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) = 0 := by linear_combination heq
      have hn := congrArg norm h0
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrad.le, hexp_norm, mul_one, norm_zero] at hn
      linarith
    · have hlt := hsep i hij
      have hsub : u6 i - u6 j = (rad : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) := by linear_combination -heq
      have hn : ‖u6 i - u6 j‖ = rad := by
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrad.le, hexp_norm, mul_one]
      linarith
  let ρ_seg : Path (smallCircleBase u6 j r hr hsep) (smallCircleBase u6 j r' hr' hsep') := {
    toFun := fun t =>
      ⟨((u6 j + (((1 - (t : ℝ)) * r + (t : ℝ) * r' : ℝ) : ℂ) : ℂ) : OnePoint ℂ), fun i h => by
        have hpos : 0 < (1 - (t : ℝ)) * r + (t : ℝ) * r' := by
          have := t.2.1; have := t.2.2; nlinarith
        have hle : (1 - (t : ℝ)) * r + (t : ℝ) * r' ≤ r := by
          have := t.2.1; have := t.2.2; nlinarith
        have hmem := hrad_mem _ hpos hle 0 i
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hmem
        exact hmem h⟩
    continuous_toFun := Continuous.subtype_mk (OnePoint.continuous_coe.comp (continuous_const.add
      (Complex.continuous_ofReal.comp (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const))))) _
    source' := by ext; simp [smallCircleBase]
    target' := by ext; simp [smallCircleBase] }
  -- Homotopy between `(refl.trans (smallCircleLoop r)).trans refl` and `(ρ_seg.trans (smallCircleLoop r')).trans ρ_seg.symm`:
  let rad1 : unitInterval → ℝ := fun t =>
    if (t : ℝ) ≤ 1 / 2 then
      if (t : ℝ) ≤ 1 / 4 then (1 - 4 * (t : ℝ)) * r + (4 * (t : ℝ)) * r' else r'
    else (1 - (2 - 2 * (t : ℝ))) * r + (2 - 2 * (t : ℝ)) * r'
  let ang : unitInterval → ℝ := fun t =>
    if (t : ℝ) ≤ 1 / 2 then
      if (t : ℝ) ≤ 1 / 4 then 0 else 4 * (t : ℝ) - 1
    else 0
  have hrad1_cont : Continuous rad1 := by
    refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const (fun t ht => ?_)
    · refine Continuous.if_le ?_ continuous_const continuous_subtype_val continuous_const (fun t ht => ?_)
      · exact ((continuous_const.sub (continuous_const.mul continuous_subtype_val)).mul continuous_const).add
          ((continuous_const.mul continuous_subtype_val).mul continuous_const)
      · rw [ht]; norm_num
    · exact ((continuous_const.sub (continuous_const.sub (continuous_const.mul continuous_subtype_val))).mul continuous_const).add
        ((continuous_const.sub (continuous_const.mul continuous_subtype_val)).mul continuous_const)
    · rw [ht]; norm_num
  have hang_cont : Continuous (fun t => Complex.exp (2 * Real.pi * Complex.I * (ang t : ℂ))) := by
    have hrew : (fun t : unitInterval => Complex.exp (2 * Real.pi * Complex.I * (ang t : ℂ))) =
        fun t : unitInterval => if (t : ℝ) ≤ 1 / 2 then
          (if (t : ℝ) ≤ 1 / 4 then (1 : ℂ) else Complex.exp (2 * Real.pi * Complex.I * ((4 * (t : ℝ) - 1 : ℝ) : ℂ)))
        else (1 : ℂ) := by
      ext t; simp only [ang]; split_ifs <;> simp
    rw [hrew]
    have hinner : Continuous (fun t : unitInterval =>
        if (t : ℝ) ≤ 1 / 4 then (1 : ℂ) else Complex.exp (2 * Real.pi * Complex.I * ((4 * (t : ℝ) - 1 : ℝ) : ℂ))) :=
      Continuous.if_le continuous_const
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const))))
        continuous_subtype_val continuous_const (fun t ht => by rw [ht]; norm_num)
    exact Continuous.if_le hinner continuous_const continuous_subtype_val continuous_const
      (fun t ht => by
        have hnot : ¬ ((t : ℝ) ≤ 1 / 4) := by linarith
        rw [if_neg hnot, ht]; norm_num)
  have hrad1_bounds : ∀ t : unitInterval, r' ≤ rad1 t ∧ rad1 t ≤ r := fun t => by
    have ht0 := t.2.1; have ht1 := t.2.2
    simp only [rad1]
    split_ifs with h1 h2
    · constructor <;> nlinarith
    · exact ⟨le_rfl, hr'_le⟩
    · constructor <;> nlinarith
  have hhom : (((Path.refl (smallCircleBase u6 j r hr hsep)).trans (smallCircleLoop u6 j r hr hsep)).trans
      (Path.refl (smallCircleBase u6 j r hr hsep))).Homotopic
      ((ρ_seg.trans (smallCircleLoop u6 j r' hr' hsep')).trans ρ_seg.symm) := by
    refine ⟨{
      toFun := fun st =>
        let rad := (1 - (st.1 : ℝ)) * r + (st.1 : ℝ) * rad1 st.2
        ⟨((u6 j + (rad : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ang st.2 : ℂ)) : ℂ) : OnePoint ℂ), by
          have hb := hrad1_bounds st.2
          have hs0 := st.1.2.1; have hs1 := st.1.2.2
          have hpos : 0 < rad := by nlinarith
          have hle : rad ≤ r := by nlinarith
          exact hrad_mem rad hpos hle (ang st.2)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (OnePoint.continuous_coe.comp (continuous_const.add ?_)) _
        refine Continuous.mul ?_ (hang_cont.comp continuous_snd)
        exact Complex.continuous_ofReal.comp
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
           ((continuous_subtype_val.comp continuous_fst).mul (hrad1_cont.comp continuous_snd)))
      map_zero_left := fun t => by
        change (⟨((u6 j + (((1 - (0 : ℝ)) * r + (0 : ℝ) * rad1 t : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (ang t : ℂ)) : ℂ) : OnePoint ℂ), _⟩ : U6) =
          (((Path.refl _).trans (smallCircleLoop u6 j r hr hsep)).trans (Path.refl _)) t
        ext
        rw [Path.trans_apply]
        by_cases h1 : (t : ℝ) ≤ 1 / 2
        · rw [dif_pos h1, Path.trans_apply]
          by_cases h2 : (t : ℝ) ≤ 1 / 4
          · have h2' : 2 * (t : ℝ) ≤ 1 / 2 := by linarith
            rw [dif_pos h2']
            simp only [ang, if_pos h1, if_pos h2]
            simp [smallCircleBase]; rfl
          · have h2' : ¬ (2 * (t : ℝ) ≤ 1 / 2) := by linarith
            rw [dif_neg h2']
            simp only [ang, if_pos h1, if_neg h2, smallCircleLoop, sub_zero, one_mul, zero_mul, add_zero]
            congr 1; push_cast; ring_nf
        · rw [dif_neg h1]
          simp only [ang, if_neg h1]
          simp [smallCircleBase]; rfl
      map_one_left := fun t => by
        change (⟨((u6 j + (((1 - (1 : ℝ)) * r + (1 : ℝ) * rad1 t : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (ang t : ℂ)) : ℂ) : OnePoint ℂ), _⟩ : U6) =
          ((ρ_seg.trans (smallCircleLoop u6 j r' hr' hsep')).trans ρ_seg.symm) t
        ext
        rw [Path.trans_apply]
        by_cases h1 : (t : ℝ) ≤ 1 / 2
        · rw [dif_pos h1, Path.trans_apply]
          by_cases h2 : (t : ℝ) ≤ 1 / 4
          · have h2' : 2 * (t : ℝ) ≤ 1 / 2 := by linarith
            rw [dif_pos h2']
            simp only [rad1, ang, if_pos h1, if_pos h2, ρ_seg, sub_self, zero_mul, zero_add, one_mul,
              Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
            congr 1; push_cast; ring_nf
          · have h2' : ¬ (2 * (t : ℝ) ≤ 1 / 2) := by linarith
            rw [dif_neg h2']
            simp only [rad1, ang, if_pos h1, if_neg h2, smallCircleLoop, sub_self, zero_mul, zero_add, one_mul]
            congr 1; push_cast; ring_nf
        · rw [dif_neg h1]
          simp only [rad1, ang, if_neg h1, Path.symm_apply, ρ_seg, sub_self, zero_mul, zero_add, one_mul,
            Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
          congr 1
          simp only [unitInterval.coe_symm_eq]
          push_cast; ring
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · ext
          have hr0 : rad1 0 = r := by simp [rad1]
          have ha0 : ang 0 = 0 := by simp [ang]
          change ((u6 j + (((1 - (s : ℝ)) * r + (s : ℝ) * rad1 0 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (ang 0 : ℂ)) : ℂ) : OnePoint ℂ) =
            ((((Path.refl (smallCircleBase u6 j r hr hsep)).trans (smallCircleLoop u6 j r hr hsep)).trans
              (Path.refl (smallCircleBase u6 j r hr hsep))) 0).1
          rw [Path.source, hr0, ha0]
          simp only [smallCircleBase, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
          congr 1; push_cast; ring
        · ext
          have h1not : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by
            change ¬ ((1 : ℝ) ≤ 1 / 2); norm_num
          have hr1 : rad1 1 = r := by
            simp only [rad1, if_neg h1not]
            change (1 - (2 - 2 * (1 : ℝ))) * r + (2 - 2 * (1 : ℝ)) * r' = r; ring
          have ha1 : ang 1 = 0 := by simp only [ang, if_neg h1not]
          change ((u6 j + (((1 - (s : ℝ)) * r + (s : ℝ) * rad1 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (ang 1 : ℂ)) : ℂ) : OnePoint ℂ) =
            ((((Path.refl (smallCircleBase u6 j r hr hsep)).trans (smallCircleLoop u6 j r hr hsep)).trans
              (Path.refl (smallCircleBase u6 j r hr hsep))) 1).1
          rw [Path.target, hr1, ha1]
          simp only [smallCircleBase, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
          congr 1; push_cast; ring
    }⟩
  have htr_eq : odeCocycle.transport (smallCircleLoop u6 j r hr hsep) =
      odeCocycle.transport ρ_seg.symm * odeCocycle.transport (smallCircleLoop u6 j r' hr' hsep') *
        odeCocycle.transport ρ_seg := by
    have h := odeCocycle.transport_homotopic hhom
    rw [odeCocycle.transport_trans, odeCocycle.transport_trans, odeCocycle.transport_refl,
        Matrix.one_mul, Matrix.mul_one, odeCocycle.transport_trans, odeCocycle.transport_trans,
        ← Matrix.mul_assoc] at h
    exact h
  -- Compute `odeCocycle.transport (smallCircleLoop u6 j r' hr' hsep')` via explicit cube-root lift!
  let s0 : ℝ := r' ^ (1 / 3 : ℝ)
  have hs0_pos : 0 < s0 := Real.rpow_pos_of_pos hr' (1 / 3 : ℝ)
  have hs0_cube : s0 ^ 3 = r' := by
    rw [← Real.rpow_natCast s0 3, ← Real.rpow_mul hr'.le]; norm_num
  have hs0_lt : s0 < δ0 := by
    by_contra hge; push Not at hge
    have : δ0 ^ 3 ≤ s0 ^ 3 := pow_le_pow_left₀ δ0_pos.le hge 3
    linarith
  let w : unitInterval → ℂ := fun t => (s0 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / 3)
  have hw_cont : Continuous w :=
    continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val)).div_const 3))
  have hw_norm : ∀ t : unitInterval, w t ≠ 0 ∧ ‖w t‖ < δ0 := fun t => by
    have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / 3)‖ = 1 := by
      have : 2 * Real.pi * Complex.I * (t : ℂ) / 3 = ((2 * Real.pi * (t : ℝ) / 3 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hnw : ‖w t‖ = s0 := by
      simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0_pos.le, hexp, mul_one]
    exact ⟨norm_pos_iff.mp (by rw [hnw]; exact hs0_pos), by rw [hnw]; exact hs0_lt⟩
  have hw_proj : ∀ t : unitInterval, (smallCircleLoop u6 j r' hr' hsep' t).1 = ((π_j j (w t) : ℂ) : OnePoint ℂ) := by
    intro t
    simp only [smallCircleLoop, π_j, w, mul_pow, ← Complex.exp_nat_mul]
    have hc1 : (s0 : ℂ) ^ 3 = (r' : ℂ) := by exact_mod_cast hs0_cube
    have hc2 : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (t : ℂ) / 3) = 2 * Real.pi * Complex.I * (t : ℂ) := by
      push_cast; ring
    rw [hc1, hc2]; rfl
  have htr' := transport_eq_W_mul_inv j (smallCircleLoop u6 j r' hr' hsep') w hw_cont hw_norm hw_proj
  have hw1 : w 1 = ω3 * w 0 := by
    simp only [w, ω3, Set.Icc.coe_zero, Set.Icc.coe_one, Complex.ofReal_zero, Complex.ofReal_one,
      mul_zero, zero_div, Complex.exp_zero, mul_one]; ring
  rw [hw1, W_j_mul_ω3] at htr'
  have hpow' : (odeCocycle.transport (smallCircleLoop u6 j r' hr' hsep')) ^ 3 = 1 := by
    let A := W_j j (w 0)
    have hA1 : A * A⁻¹ = 1 := W_j_mul_inv j (hw_norm 0).1 (hw_norm 0).2
    have hA2 : A⁻¹ * A = 1 := W_j_inv_mul j (hw_norm 0).1 (hw_norm 0).2
    have hD3 : D_ω * D_ω * D_ω = 1 := by simpa [pow_succ, pow_zero, Matrix.one_mul] using D_ω_pow_three
    rw [htr', pow_succ, pow_succ, pow_succ, pow_zero, Matrix.one_mul]
    change ((A * D_ω * A⁻¹) * (A * D_ω * A⁻¹)) * (A * D_ω * A⁻¹) = 1
    calc ((A * D_ω * A⁻¹) * (A * D_ω * A⁻¹)) * (A * D_ω * A⁻¹)
        = A * D_ω * (A⁻¹ * A) * D_ω * (A⁻¹ * A) * D_ω * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A * (D_ω * D_ω * D_ω) * A⁻¹ := by rw [hA2, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD3, Matrix.mul_one, hA1]
  -- Conjugate back by `ρ_seg`:
  let P := odeCocycle.transport ρ_seg
  let Q := odeCocycle.transport ρ_seg.symm
  let L := odeCocycle.transport (smallCircleLoop u6 j r' hr' hsep')
  have hQP : Q * P = 1 := odeCocycle.transport_symm_mul ρ_seg
  have hPQ : P * Q = 1 := odeCocycle.transport_mul_symm ρ_seg
  have hL3 : L * L * L = 1 := by simpa [pow_succ, pow_zero, Matrix.one_mul] using hpow'
  rw [htr_eq, pow_succ, pow_succ, pow_succ, pow_zero, Matrix.one_mul]
  change ((Q * L * P) * (Q * L * P)) * (Q * L * P) = 1
  calc ((Q * L * P) * (Q * L * P)) * (Q * L * P)
      = Q * L * (P * Q) * L * (P * Q) * L * P := by simp only [Matrix.mul_assoc]
    _ = Q * (L * L * L) * P := by rw [hPQ, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hL3, Matrix.mul_one, hQP]

private lemma φ_sol_order_three : HasOrderThreeMonodromies φ_sol := by
  intro j r hr hsep β
  ext i k
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  simp only [φ_sol]
  rw [← Matrix.transpose_pow]
  have hpow : (odeCocycle.transport ((β.trans (smallCircleLoop u6 j r hr hsep)).trans β.symm)) ^ 3 = 1 := by
    rw [odeCocycle.transport_trans, odeCocycle.transport_trans]
    let P := odeCocycle.transport β
    let Q := odeCocycle.transport β.symm
    let L := odeCocycle.transport (smallCircleLoop u6 j r hr hsep)
    have hQP : Q * P = 1 := odeCocycle.transport_symm_mul β
    have hPQ : P * Q = 1 := odeCocycle.transport_mul_symm β
    have hL3 : L * L * L = 1 := by
      simpa [pow_succ, pow_zero, Matrix.one_mul] using transport_smallCircleLoop_pow_three j r hr hsep
    rw [pow_succ, pow_succ, pow_succ, pow_zero, Matrix.one_mul]
    change ((Q * (L * P)) * (Q * (L * P))) * (Q * (L * P)) = 1
    calc ((Q * (L * P)) * (Q * (L * P))) * (Q * (L * P))
        = Q * L * (P * Q) * L * (P * Q) * L * P := by simp only [Matrix.mul_assoc]
      _ = Q * (L * L * L) * P := by rw [hPQ, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hL3, Matrix.mul_one, hQP]
  rw [hpow, Matrix.transpose_one]

private lemma φ_sol_vanishes : VanishesNearSingularities φ_sol := by
  intro j
  let S : Finset (Fin 6) := Finset.univ.filter (· ≠ j)
  have hSne : S.Nonempty := by
    by_cases hj : j = 0
    · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hj]; decide⟩⟩
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hj⟩⟩
  let m : ℝ := S.inf' hSne (fun i => ‖u6 i - u6 j‖)
  have hm_pos : 0 < m := by
    rw [Finset.lt_inf'_iff]
    intro i hi
    have hij : i ≠ j := (Finset.mem_filter.mp hi).2
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (u6_injective.ne hij))
  let r : ℝ := min (δ0 ^ 3) (m / 2)
  have hr_pos : 0 < r := lt_min (pow_pos δ0_pos 3) (half_pos hm_pos)
  have hr_sep : ∀ i : Fin 6, i ≠ j → r < ‖u6 i - u6 j‖ := fun i hi => by
    have hle : m ≤ ‖u6 i - u6 j‖ :=
      Finset.inf'_le (f := fun i => ‖u6 i - u6 j‖) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have h1 : r ≤ m / 2 := min_le_right _ _
    linarith
  refine ⟨r, hr_pos, hr_sep, fun z₁ hz₁ hz₁U β ε hε => ?_⟩
  have hz₁_ne : z₁ - u6 j ≠ 0 := sub_ne_zero.mpr hz₁.2
  let w₁ : ℂ := Complex.exp ((1 / 3 : ℂ) * Complex.log (z₁ - u6 j))
  have hw₁_cube : w₁ ^ 3 = z₁ - u6 j := by
    simp only [w₁, ← Complex.exp_nat_mul]
    have h : ((3 : ℕ) : ℂ) * ((1 / 3 : ℂ) * Complex.log (z₁ - u6 j)) = Complex.log (z₁ - u6 j) := by
      push_cast; ring
    rw [h, Complex.exp_log hz₁_ne]
  have hw₁_ne : w₁ ≠ 0 := by intro h0; rw [h0] at hw₁_cube; norm_num at hw₁_cube; exact hz₁_ne hw₁_cube.symm
  have hw₁_lt : ‖w₁‖ < δ0 := by
    have h1 : ‖w₁‖ ^ 3 < δ0 ^ 3 := by
      rw [← norm_pow, hw₁_cube]
      have hz₁_lt : ‖z₁ - u6 j‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz₁.1
      exact lt_of_lt_of_le hz₁_lt (min_le_left _ _)
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ δ0_pos.le hge 3
    linarith
  let C_β : M3 := (W_j j w₁)⁻¹ * odeCocycle.transport β
  -- Continuous function `row0_W(w) := (W_j j w * C_β).transpose.mulVec (Pi.single 0 1)` vanishes at `0`!
  let F_row : ℂ → (Fin 3 → ℂ) := fun w k =>
    ∑ i : Fin 3, (v_j j w ^ ((i : ℕ) + 1) * hD 0 i (v_j j w ^ 3)) * C_β i k
  have hF_zero : F_row 0 = 0 := by
    ext k
    simp only [F_row, v_j, mul_zero, zero_mul, zero_pow (Nat.succ_ne_zero _), Finset.sum_const_zero, Pi.zero_apply]
  have hF_cont : ContinuousAt F_row 0 := by
    rw [continuousAt_pi]
    intro k
    have hv_cont : ContinuousAt (v_j j) 0 := (differentiableAt_v_j j (by simpa using δ0_pos)).continuousAt
    have hv3_zero : v_j j 0 ^ 3 = 0 := by simp [v_j]
    have hterm : ∀ i : Fin 3, ContinuousAt (fun w => (v_j j w ^ ((i : ℕ) + 1) * hD 0 i (v_j j w ^ 3)) * C_β i k) 0 := by
      intro i
      have hhD_cont : ContinuousAt (hD 0 i) 0 := by
        obtain ⟨d, hd, _⟩ := hasDerivAt_hD (p := 0) (by norm_num) i (Metric.mem_ball_self (by norm_num))
        exact hd.continuousAt
      have hcomp : ContinuousAt (fun w => hD 0 i (v_j j w ^ 3)) 0 :=
        ContinuousAt.comp (g := hD 0 i) (f := fun w => v_j j w ^ 3)
          (by rwa [hv3_zero]) (hv_cont.fun_pow 3)
      exact ((hv_cont.fun_pow ((i : ℕ) + 1)).mul hcomp).mul continuousAt_const
    change ContinuousAt (fun w => ∑ i : Fin 3, (v_j j w ^ ((i : ℕ) + 1) * hD 0 i (v_j j w ^ 3)) * C_β i k) 0
    simp only [Fin.sum_univ_three]
    exact ((hterm 0).add (hterm 1)).add (hterm 2)
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.continuousAt_iff.mp hF_cont ε hε
  let δ : ℝ := min r (η ^ 3)
  have hδ_pos : 0 < δ := lt_min hr_pos (pow_pos hη_pos 3)
  refine ⟨δ, hδ_pos, min_le_left _ _, fun z hz hzU σ hσ => ?_⟩
  -- Extract continuous `ℂ`-valued curve `c(t) = (σ t) - u6 j`:
  let c : unitInterval → ℂ := fun t => Classical.choose (hσ t) - u6 j
  have hc_val : ∀ t : unitInterval, (σ t).1 = ((Classical.choose (hσ t) : ℂ) : OnePoint ℂ) ∧
      Classical.choose (hσ t) ∈ Metric.ball (u6 j) r \ {u6 j} := fun t => Classical.choose_spec (hσ t)
  have hc_cont : Continuous c := by
    have hcoe_cont : Continuous (fun t => Classical.choose (hσ t)) := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
      have heq : ((↑) : ℂ → OnePoint ℂ) ∘ (fun t => Classical.choose (hσ t)) = fun t => (σ t).1 := by
        ext t; exact (hc_val t).1.symm
      rw [heq]
      exact continuous_subtype_val.comp σ.continuous
    exact hcoe_cont.sub continuous_const
  have hc_ne : ∀ t, c t ≠ 0 := fun t => sub_ne_zero.mpr (hc_val t).2.2
  have hc0 : c 0 = z₁ - u6 j := by
    have h0 : (σ 0).1 = ((Classical.choose (hσ 0) : ℂ) : OnePoint ℂ) := (hc_val 0).1
    have hs : (σ 0).1 = (z₁ : OnePoint ℂ) := congrArg Subtype.val σ.source
    have hch : Classical.choose (hσ 0) = z₁ := OnePoint.coe_eq_coe.mp (h0.symm.trans hs)
    simp only [c, hch]
  have hc1 : c 1 = z - u6 j := by
    have h1 : (σ 1).1 = ((Classical.choose (hσ 1) : ℂ) : OnePoint ℂ) := (hc_val 1).1
    have ht : (σ 1).1 = (z : OnePoint ℂ) := congrArg Subtype.val σ.target
    have hch : Classical.choose (hσ 1) = z := OnePoint.coe_eq_coe.mp (h1.symm.trans ht)
    simp only [c, hch]
  obtain ⟨w, hw_cont, hw0, hw3⟩ := exists_cube_root_lift c hc_cont hc_ne w₁ (by rw [hc0, hw₁_cube])
  have hw_norm : ∀ t : unitInterval, w t ≠ 0 ∧ ‖w t‖ < δ0 := fun t => by
    have hne : w t ≠ 0 := by intro h0; have := hw3 t; rw [h0] at this; norm_num at this; exact hc_ne t this.symm
    have hlt3 : ‖w t‖ ^ 3 < δ0 ^ 3 := by
      rw [← norm_pow, hw3 t]
      have hct : ‖c t‖ < r := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp (hc_val t).2.1
      exact lt_of_lt_of_le hct (min_le_left _ _)
    have hlt : ‖w t‖ < δ0 := by
      by_contra hge; push Not at hge
      linarith [pow_le_pow_left₀ δ0_pos.le hge 3]
    exact ⟨hne, hlt⟩
  have hw_proj : ∀ t : unitInterval, (σ t).1 = ((π_j j (w t) : ℂ) : OnePoint ℂ) := fun t => by
    rw [(hc_val t).1]; congr 1
    simp only [π_j, hw3 t, c]; ring
  have htr := transport_eq_W_mul_inv j σ w hw_cont hw_norm hw_proj
  have heval : φ_sol.eval (β.trans σ) = F_row (w 1) := by
    ext k
    simp only [φ_sol]
    rw [row0_eq, odeCocycle.transport_trans, htr, hw0, Matrix.mul_assoc]
    change (W_j j (w 1) * C_β) 0 k = F_row (w 1) k
    rw [W_j, Matrix.mul_assoc, L_mat_row0]
    simp [F_row, Matrix.mul_apply, W_u]
  rw [heval]
  have hw1_lt_η : ‖w 1‖ < η := by
    have hlt3 : ‖w 1‖ ^ 3 < η ^ 3 := by
      rw [← norm_pow, hw3 1, hc1]
      have hz_lt : ‖z - u6 j‖ < δ := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz.1
      exact lt_of_lt_of_le hz_lt (min_le_right _ _)
    by_contra hge; push Not at hge
    linarith [pow_le_pow_left₀ hη_pos.le hge 3]
  have hdist := hη_sub (by simpa [Metric.mem_ball, dist_zero_right] using hw1_lt_η)
  simpa [dist_eq_norm, hF_zero] using hdist

end MO346513Proof

theorem OMA.solution : type_of% @OMA.S_mo_346513.main :=
  ⟨3, 6, by omega, by omega, MO346513Proof.u6, MO346513Proof.u6_injective,
    MO346513Proof.z0_U6, MO346513Proof.φ_sol,
    MO346513Proof.φ_sol_nonzero, MO346513Proof.φ_sol_order_three, MO346513Proof.φ_sol_vanishes⟩
