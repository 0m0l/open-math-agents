import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

open MeasureTheory Set Complex Finset
open scoped FourierTransform Classical

/-!
# Proof of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2`
(Halász–Montgomery inequality for 1-bounded Dirichlet polynomials on `[Z, 2Z]`)

Elementary proof via:
1. Halász–Montgomery duality with degree-4 polynomial bump `w(x) = 2 (1 - ((x - 3Z/2)/Z)^2)^2` on `[Z/2, 5Z/2]`.
2. Mathlib Poisson summation (`Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable`).
3. Twice integration by parts for non-stationary frequencies and van der Corput's second-derivative
   integral bound for stationary frequencies (`|I_k| ≤ 120 Z / √|τ|`).
-/

namespace HalaszMont

/-- Degree-4 `C^1` bump supported on `[Z/2, 5Z/2]`, with `w(x) ≥ 1` on `[Z, 2Z]`. -/
noncomputable def bump (Z x : ℝ) : ℝ :=
  if |x - 3 * Z / 2| ≤ Z then 2 * (1 - ((x - 3 * Z / 2) / Z) ^ 2) ^ 2 else 0

noncomputable def bump' (Z x : ℝ) : ℝ :=
  if |x - 3 * Z / 2| ≤ Z then -(8 / Z) * ((x - 3 * Z / 2) / Z) * (1 - ((x - 3 * Z / 2) / Z) ^ 2) else 0

noncomputable def bump'' (Z x : ℝ) : ℝ :=
  if |x - 3 * Z / 2| ≤ Z then (8 / Z ^ 2) * (3 * ((x - 3 * Z / 2) / Z) ^ 2 - 1) else 0

lemma bump_nonneg (Z x : ℝ) : 0 ≤ bump Z x := by
  unfold bump; split_ifs <;> positivity

lemma bump_le_two (Z x : ℝ) : bump Z x ≤ 2 := by
  unfold bump; split_ifs with h
  · have hu : ((x - 3 * Z / 2) / Z) ^ 2 ≤ 1 := by
      by_cases hZ : Z = 0
      · simp [hZ]
      · have hZ0 : 0 < Z := by
          have : 0 ≤ Z := le_trans (abs_nonneg _) h
          exact lt_of_le_of_ne this (Ne.symm hZ)
        rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hZ0, div_le_one hZ0]
        exact h
    have h1 : 0 ≤ 1 - ((x - 3 * Z / 2) / Z) ^ 2 := by linarith
    have h2 : 1 - ((x - 3 * Z / 2) / Z) ^ 2 ≤ 1 := by linarith [sq_nonneg ((x - 3 * Z / 2) / Z)]
    nlinarith
  · norm_num

lemma bump_ge_one {Z x : ℝ} (hZ : 0 < Z) (hx1 : Z ≤ x) (hx2 : x ≤ 2 * Z) : 1 ≤ bump Z x := by
  have habs : |x - 3 * Z / 2| ≤ Z / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hle : |x - 3 * Z / 2| ≤ Z := by linarith
  unfold bump; rw [if_pos hle]
  have hu : ((x - 3 * Z / 2) / Z) ^ 2 ≤ 1 / 4 := by
    have h1 : |(x - 3 * Z / 2) / Z| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]; linarith
    have h2 : |(x - 3 * Z / 2) / Z| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2; norm_num at h2; exact h2
  nlinarith

lemma bump_eq_zero_of_lt {Z x : ℝ} (hx : x < Z / 2) : bump Z x = 0 := by
  unfold bump; rw [if_neg]; intro h; rw [abs_le] at h; linarith

lemma bump_eq_zero_of_gt {Z x : ℝ} (hx : 5 * Z / 2 < x) : bump Z x = 0 := by
  unfold bump; rw [if_neg]; intro h; rw [abs_le] at h; linarith

lemma bump_abs_deriv_le {Z : ℝ} (hZ : 0 < Z) (x : ℝ) : |bump' Z x| ≤ 8 / Z := by
  unfold bump'; split_ifs with h
  · have hu : |(x - 3 * Z / 2) / Z| ≤ 1 := by rw [abs_div, abs_of_pos hZ, div_le_one hZ]; exact h
    have hu2 : ((x - 3 * Z / 2) / Z) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((x - 3 * Z / 2) / Z)]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 8 / Z),
      abs_of_nonneg (by linarith : 0 ≤ 1 - ((x - 3 * Z / 2) / Z) ^ 2)]
    have h1 : |(x - 3 * Z / 2) / Z| * (1 - ((x - 3 * Z / 2) / Z) ^ 2) ≤ 1 := by
      have : 1 - ((x - 3 * Z / 2) / Z) ^ 2 ≤ 1 := by linarith [sq_nonneg ((x - 3 * Z / 2) / Z)]
      nlinarith [abs_nonneg ((x - 3 * Z / 2) / Z)]
    have : 8 / Z * |(x - 3 * Z / 2) / Z| * (1 - ((x - 3 * Z / 2) / Z) ^ 2) =
        (8 / Z) * (|(x - 3 * Z / 2) / Z| * (1 - ((x - 3 * Z / 2) / Z) ^ 2)) := by ring
    rw [this]; nlinarith [show (0 : ℝ) < 8 / Z by positivity]
  · rw [abs_zero]; positivity

lemma bump_abs_deriv2_le {Z : ℝ} (hZ : 0 < Z) (x : ℝ) : |bump'' Z x| ≤ 24 / Z ^ 2 := by
  unfold bump''; split_ifs with h
  · have hu : |(x - 3 * Z / 2) / Z| ≤ 1 := by rw [abs_div, abs_of_pos hZ, div_le_one hZ]; exact h
    have hu2 : ((x - 3 * Z / 2) / Z) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((x - 3 * Z / 2) / Z)]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 8 / Z ^ 2)]
    have h1 : |3 * ((x - 3 * Z / 2) / Z) ^ 2 - 1| ≤ 3 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((x - 3 * Z / 2) / Z)]
    calc 8 / Z ^ 2 * |3 * ((x - 3 * Z / 2) / Z) ^ 2 - 1|
        ≤ 8 / Z ^ 2 * 3 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 24 / Z ^ 2 := by ring
  · rw [abs_zero]; positivity

/-- Halász–Montgomery duality lemma:
`∑_{t ∈ 𝒯} ‖∑_{m ∈ I} b m * m^{-(1+it)}‖^2 ≤ (∑_{m ∈ I} ‖b m‖^2 / m^2) * max_{t₁ ∈ 𝒯} ∑_{t₂ ∈ 𝒯} ‖∑_{m ∈ J} w m * m^{-i(t₁ - t₂)}‖`. -/
lemma halasz_duality (I J : Finset ℕ) (hIJ : I ⊆ J) (hJpos : ∀ m ∈ J, 0 < m)
    (b : ℕ → ℂ) (w : ℕ → ℝ) (hw_nn : ∀ m ∈ J, 0 ≤ w m) (hw_ge1 : ∀ m ∈ I, 1 ≤ w m)
    (𝒯 : Finset ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hker : ∀ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖ ≤ K) :
    ∑ t ∈ 𝒯, ‖∑ m ∈ I, b m * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      K * ∑ m ∈ I, ‖b m‖ ^ 2 / (m : ℝ) ^ 2 := by
  let D : ℝ → ℂ := fun t => ∑ m ∈ I, b m * (m : ℂ) ^ (-(1 + Complex.I * t))
  set S : ℝ := ∑ t ∈ 𝒯, ‖D t‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hS0 : S = 0
  · rw [hS0]; exact mul_nonneg hK (Finset.sum_nonneg fun _ _ => by positivity)
  have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
  -- Express S as Re(∑ m ∈ I, (b m / m) * (∑ t ∈ 𝒯, conj(D t) * m^{-it}))
  have hcpow_split : ∀ (m : ℕ), 0 < m → ∀ t : ℝ,
      (m : ℂ) ^ (-(1 + Complex.I * t)) = (m : ℂ)⁻¹ * (m : ℂ) ^ (-Complex.I * t) := by
    intro m hm t
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [Complex.cpow_def_of_ne_zero hm0, Complex.cpow_def_of_ne_zero hm0]
    have : Complex.log (m : ℂ) * -(1 + Complex.I * t) = -Complex.log (m : ℂ) + Complex.log (m : ℂ) * (-Complex.I * t) := by ring
    rw [this, Complex.exp_add, Complex.exp_neg, Complex.exp_log hm0]
  have hS_eq : (S : ℂ) = ∑ m ∈ I, (b m * (m : ℂ)⁻¹) * ∑ t ∈ 𝒯, starRingEnd ℂ (D t) * (m : ℂ) ^ (-Complex.I * t) := by
    have h1 : (S : ℂ) = ∑ t ∈ 𝒯, starRingEnd ℂ (D t) * D t := by
      simp only [S, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    rw [h1]
    have h2 : ∑ t ∈ 𝒯, starRingEnd ℂ (D t) * D t =
        ∑ t ∈ 𝒯, ∑ m ∈ I, (b m * (m : ℂ)⁻¹) * (starRingEnd ℂ (D t) * (m : ℂ) ^ (-Complex.I * t)) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [D, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hcpow_split m (hJpos m (hIJ hm)) t]; ring
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum ..).symm
  -- Cauchy–Schwarz on m ∈ I
  have hCS : S ^ 2 ≤ (∑ m ∈ I, ‖b m‖ ^ 2 / (m : ℝ) ^ 2) *
      (∑ m ∈ J, w m * ‖∑ t ∈ 𝒯, starRingEnd ℂ (D t) * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2) := by
    have hS_norm : S ≤ ∑ m ∈ I, (‖b m‖ / (m : ℝ)) * ‖∑ t ∈ 𝒯, starRingEnd ℂ (D t) * (m : ℂ) ^ (-Complex.I * t)‖ := by
      have h1 : S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS_nn]
      rw [h1, hS_eq]
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun m hm => ?_)
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, div_eq_mul_inv]
    have hsq := (pow_le_pow_left₀ hS_nn hS_norm 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq I (fun m => ‖b m‖ / (m : ℝ))
        (fun m => ‖∑ t ∈ 𝒯, starRingEnd ℂ (D t) * (m : ℂ) ^ (-Complex.I * t)‖))
    have h1 : ∑ m ∈ I, (‖b m‖ / (m : ℝ)) ^ 2 = ∑ m ∈ I, ‖b m‖ ^ 2 / (m : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun m _ => div_pow _ _ 2
    have h2 : ∑ m ∈ I, ‖∑ t ∈ 𝒯, starRingEnd ℂ (D t) * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2 ≤
        ∑ m ∈ J, w m * ‖∑ t ∈ 𝒯, starRingEnd ℂ (D t) * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2 := by
      calc ∑ m ∈ I, ‖∑ t ∈ 𝒯, starRingEnd ℂ (D t) * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2
          ≤ ∑ m ∈ I, w m * ‖∑ t ∈ 𝒯, starRingEnd ℂ (D t) * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2 :=
            Finset.sum_le_sum fun m hm => by
              have h := hw_ge1 m hm; nlinarith [sq_nonneg ‖∑ t ∈ 𝒯, starRingEnd ℂ (D t) * (m : ℂ) ^ (-Complex.I * t)‖]
        _ ≤ ∑ m ∈ J, w m * ‖∑ t ∈ 𝒯, starRingEnd ℂ (D t) * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hIJ fun m hm _ => mul_nonneg (hw_nn m hm) (sq_nonneg _)
    rw [h1] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun _ _ => by positivity))
  -- Expand the second factor and bound by K * S
  have hexp : ∑ m ∈ J, w m * ‖∑ t ∈ 𝒯, starRingEnd ℂ (D t) * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2 ≤ K * S := by
    have hC_eq : ((∑ m ∈ J, w m * ‖∑ t ∈ 𝒯, starRingEnd ℂ (D t) * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2 : ℝ) : ℂ) =
        ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, starRingEnd ℂ (D t₁) * D t₂ *
          ∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂)) := by
      push_cast
      have hterm : ∀ m ∈ J,
          (w m : ℂ) * (‖∑ t ∈ 𝒯, starRingEnd ℂ (D t) * (m : ℂ) ^ (-Complex.I * t)‖ : ℂ) ^ 2 =
          ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, starRingEnd ℂ (D t₁) * D t₂ * ((w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))) := by
        intro m hm
        have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hJpos m hm
        have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
        rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        have hconj : starRingEnd ℂ ((m : ℂ) ^ (-Complex.I * t₂)) = (m : ℂ) ^ (Complex.I * t₂) := by
          have hlogR : starRingEnd ℂ (Complex.log (m : ℂ)) = Complex.log (m : ℂ) := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hm0.le, Complex.conj_ofReal]
          rw [Complex.cpow_def_of_ne_zero hmC, Complex.cpow_def_of_ne_zero hmC, ← Complex.exp_conj]
          congr 1; simp [hlogR]
        have hmul_cpow : (m : ℂ) ^ (-Complex.I * t₁) * (m : ℂ) ^ (Complex.I * t₂) =
            (m : ℂ) ^ (-Complex.I * (t₁ - t₂)) := by
          rw [← Complex.cpow_add _ _ hmC]; congr 1; push_cast; ring
        rw [hconj]
        calc (w m : ℂ) * (starRingEnd ℂ (D t₁) * (m : ℂ) ^ (-Complex.I * t₁) * (D t₂ * (m : ℂ) ^ (Complex.I * t₂)))
            = starRingEnd ℂ (D t₁) * D t₂ * ((w m : ℂ) * ((m : ℂ) ^ (-Complex.I * t₁) * (m : ℂ) ^ (Complex.I * t₂))) := by ring
          _ = starRingEnd ℂ (D t₁) * D t₂ * ((w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))) := by rw [hmul_cpow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₂ _ => (Finset.mul_sum ..).symm
    have hnn : 0 ≤ ∑ m ∈ J, w m * ‖∑ t ∈ 𝒯, starRingEnd ℂ (D t) * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2 :=
      Finset.sum_nonneg fun m hm => mul_nonneg (hw_nn m hm) (sq_nonneg _)
    have hnorm : ∑ m ∈ J, w m * ‖∑ t ∈ 𝒯, starRingEnd ℂ (D t) * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2 ≤
        ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ((‖D t₁‖ ^ 2 + ‖D t₂‖ ^ 2) / 2) *
          ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖ := by
      have h1 : ∑ m ∈ J, w m * ‖∑ t ∈ 𝒯, starRingEnd ℂ (D t) * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2 =
          ‖((∑ m ∈ J, w m * ‖∑ t ∈ 𝒯, starRingEnd ℂ (D t) * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      rw [h1, hC_eq]
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun t₁ _ => (norm_sum_le ..).trans (Finset.sum_le_sum fun t₂ _ => ?_))
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      have ham : ‖D t₁‖ * ‖D t₂‖ ≤ (‖D t₁‖ ^ 2 + ‖D t₂‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖D t₁‖ - ‖D t₂‖)]
      exact mul_le_mul_of_nonneg_right ham (norm_nonneg _)
    -- Symmetry of kernel norm: ‖K(t₁ - t₂)‖ = ‖K(t₂ - t₁)‖
    have hsym : ∀ t₁ t₂ : ℝ,
        ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖ =
        ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₂ - t₁))‖ := by
      intro t₁ t₂
      rw [← RCLike.norm_conj (∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))), map_sum]
      congr 1; refine Finset.sum_congr rfl fun m hm => ?_
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hJpos m hm
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      have hlogR : starRingEnd ℂ (Complex.log (m : ℂ)) = Complex.log (m : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hm0.le, Complex.conj_ofReal]
      rw [map_mul, Complex.conj_ofReal, Complex.cpow_def_of_ne_zero hmC, Complex.cpow_def_of_ne_zero hmC,
        ← Complex.exp_conj]
      congr 1; congr 1; simp [hlogR]; ring
    have hsplit : ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ((‖D t₁‖ ^ 2 + ‖D t₂‖ ^ 2) / 2) *
        ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖ =
        ∑ t₁ ∈ 𝒯, ‖D t₁‖ ^ 2 * ∑ t₂ ∈ 𝒯, ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖ := by
      have h1 : ∀ t₁ t₂ : ℝ,
          ((‖D t₁‖ ^ 2 + ‖D t₂‖ ^ 2) / 2) * ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖ =
          (1 / 2) * (‖D t₁‖ ^ 2 * ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖) +
          (1 / 2) * (‖D t₂‖ ^ 2 * ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₂ - t₁))‖) := by
        intro t₁ t₂; rw [hsym t₂ t₁]; ring
      simp_rw [h1, Finset.sum_add_distrib]
      have hswap : ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, (1 / 2) * (‖D t₂‖ ^ 2 * ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₂ - t₁))‖) =
          ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, (1 / 2) * (‖D t₁‖ ^ 2 * ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖) :=
        Finset.sum_comm
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t₂ _ => by ring
    calc ∑ m ∈ J, w m * ‖∑ t ∈ 𝒯, starRingEnd ℂ (D t) * (m : ℂ) ^ (-Complex.I * t)‖ ^ 2
        ≤ ∑ t₁ ∈ 𝒯, ‖D t₁‖ ^ 2 * ∑ t₂ ∈ 𝒯, ‖∑ m ∈ J, (w m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖ := by
          rwa [hsplit] at hnorm
      _ ≤ ∑ t₁ ∈ 𝒯, ‖D t₁‖ ^ 2 * K := Finset.sum_le_sum fun t₁ ht₁ => mul_le_mul_of_nonneg_left (hker t₁ ht₁) (sq_nonneg _)
      _ = K * S := by rw [← Finset.sum_mul, mul_comm]
  have hS_sq : S * S ≤ S * (K * ∑ m ∈ I, ‖b m‖ ^ 2 / (m : ℝ) ^ 2) := by
    have h1 := hCS.trans (mul_le_mul_of_nonneg_left hexp (Finset.sum_nonneg fun _ _ => by positivity))
    linarith [sq S]
  exact le_of_mul_le_mul_left hS_sq hS_pos

/-- First-order integration by parts for an oscillatory integral `∫_a^b w(x) exp(-i Φ(x)) dx`
when `|Φ'(x)| ≥ d > 0` on `[a, b]` and `w(a) = w(b) = 0`. -/
lemma ibp_once_osc {a b d : ℝ} (hab : a ≤ b) (hd : 0 < d)
    {w w' Φ Φ' Φ'' : ℝ → ℝ}
    (hw_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt w (w' x) x)
    (hΦ_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt Φ (Φ' x) x)
    (hΦ'_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt Φ' (Φ'' x) x)
    (hw_cont : ContinuousOn w (Set.uIcc a b))
    (hw'_cont : ContinuousOn w' (Set.uIcc a b))
    (hΦ'_cont : ContinuousOn Φ' (Set.uIcc a b))
    (hΦ''_cont : ContinuousOn Φ'' (Set.uIcc a b))
    (hΦ'_ge : ∀ x ∈ Set.uIcc a b, d ≤ |Φ' x|)
    (hwa : w a = 0) (hwb : w b = 0) :
    ∫ x in a..b, (w x : ℂ) * Complex.exp (-Complex.I * Φ x) =
      -Complex.I * ∫ x in a..b,
        (((w' x / Φ' x - w x * Φ'' x / Φ' x ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * Φ x)) := by
  have hΦ'_ne : ∀ x ∈ Set.uIcc a b, Φ' x ≠ 0 := fun x hx h0 => by
    have := hΦ'_ge x hx; rw [h0, abs_zero] at this; linarith
  let u : ℝ → ℂ := fun x => Complex.I * ((w x / Φ' x : ℝ) : ℂ) * Complex.exp (-Complex.I * Φ x)
  have hu_deriv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt u ((w x : ℂ) * Complex.exp (-Complex.I * Φ x) +
        Complex.I * (((w' x / Φ' x - w x * Φ'' x / Φ' x ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * Φ x))) x := by
    intro x hx
    have hq : HasDerivAt (fun t => w t / Φ' t) ((w' x * Φ' x - w x * Φ'' x) / Φ' x ^ 2) x :=
      (hw_deriv x hx).div (hΦ'_deriv x hx) (hΦ'_ne x hx)
    have hq_eq : (w' x * Φ' x - w x * Φ'' x) / Φ' x ^ 2 = w' x / Φ' x - w x * Φ'' x / Φ' x ^ 2 := by
      have := hΦ'_ne x hx; field_simp
    rw [hq_eq] at hq
    have h1 : HasDerivAt (fun t => Complex.I * ((w t / Φ' t : ℝ) : ℂ))
        (Complex.I * (((w' x / Φ' x - w x * Φ'' x / Φ' x ^ 2 : ℝ) : ℂ))) x :=
      (hq.ofReal_comp).const_mul Complex.I
    have h2 : HasDerivAt (fun t => Complex.exp (-Complex.I * Φ t))
        (Complex.exp (-Complex.I * Φ x) * (-Complex.I * Φ' x)) x := by
      have harg : HasDerivAt (fun t => -Complex.I * (Φ t : ℂ)) (-Complex.I * (Φ' x : ℂ)) x :=
        ((hΦ_deriv x hx).ofReal_comp).const_mul (-Complex.I)
      exact harg.cexp
    have hprod := h1.mul h2
    refine hprod.congr_deriv ?_
    have hneC : (Φ' x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hΦ'_ne x hx)
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    have hterm : Complex.I * ((w x : ℂ) / (Φ' x : ℂ)) * (Complex.exp (-Complex.I * ↑(Φ x)) * (-Complex.I * (Φ' x : ℂ))) =
        (w x : ℂ) * Complex.exp (-Complex.I * ↑(Φ x)) := by
      calc Complex.I * ((w x : ℂ) / (Φ' x : ℂ)) * (Complex.exp (-Complex.I * ↑(Φ x)) * (-Complex.I * (Φ' x : ℂ)))
          = (w x : ℂ) * Complex.exp (-Complex.I * ↑(Φ x)) * (-(Complex.I * Complex.I)) * ((Φ' x : ℂ) / (Φ' x : ℂ)) := by ring
        _ = (w x : ℂ) * Complex.exp (-Complex.I * ↑(Φ x)) := by rw [hI2, div_self hneC]; ring
    rw [hterm]; ring
  have hΦ_cont : ContinuousOn Φ (Set.uIcc a b) := fun x hx => (hΦ_deriv x hx).continuousAt.continuousWithinAt
  have hexp_cont : ContinuousOn (fun x => Complex.exp (-Complex.I * Φ x)) (Set.uIcc a b) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hΦ_cont)).cexp
  have hi1 : IntervalIntegrable (fun x => (w x : ℂ) * Complex.exp (-Complex.I * Φ x)) volume a b :=
    ((Complex.continuous_ofReal.comp_continuousOn hw_cont).mul hexp_cont).intervalIntegrable
  have hpsi_cont : ContinuousOn (fun x => ((w' x / Φ' x - w x * Φ'' x / Φ' x ^ 2 : ℝ) : ℂ)) (Set.uIcc a b) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact (hw'_cont.div hΦ'_cont hΦ'_ne).sub
      ((hw_cont.mul hΦ''_cont).div (hΦ'_cont.pow 2) (fun x hx => pow_ne_zero 2 (hΦ'_ne x hx)))
  have hi2 : IntervalIntegrable (fun x =>
      Complex.I * (((w' x / Φ' x - w x * Φ'' x / Φ' x ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * Φ x))) volume a b :=
    (continuousOn_const.mul (hpsi_cont.mul hexp_cont)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hu_deriv (hi1.add hi2)
  have hua : u a = 0 := by simp [u, hwa]
  have hub : u b = 0 := by simp [u, hwb]
  rw [hua, hub, sub_self, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul] at hftc
  linear_combination hftc

/-- Second-order integration by parts bound when `w(a) = w(b) = w'(a) = w'(b) = 0` and `|Φ'| ≥ d > 0`. -/
lemma ibp_twice_osc_norm {a b d M₀ M₁ M₂ L₂ L₃ : ℝ} (hab : a ≤ b) (hd : 0 < d)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃)
    {w w' w'' Φ Φ' Φ'' Φ''' : ℝ → ℝ}
    (hw_d : ∀ x ∈ Set.uIcc a b, HasDerivAt w (w' x) x)
    (hw'_d : ∀ x ∈ Set.uIcc a b, HasDerivAt w' (w'' x) x)
    (hΦ_d : ∀ x ∈ Set.uIcc a b, HasDerivAt Φ (Φ' x) x)
    (hΦ'_d : ∀ x ∈ Set.uIcc a b, HasDerivAt Φ' (Φ'' x) x)
    (hΦ''_d : ∀ x ∈ Set.uIcc a b, HasDerivAt Φ'' (Φ''' x) x)
    (hw''_c : ContinuousOn w'' (Set.uIcc a b))
    (hΦ'''_c : ContinuousOn Φ''' (Set.uIcc a b))
    (hΦ'_ge : ∀ x ∈ Set.uIcc a b, d ≤ |Φ' x|)
    (hM0_bd : ∀ x ∈ Set.uIcc a b, |w x| ≤ M₀)
    (hM1_bd : ∀ x ∈ Set.uIcc a b, |w' x| ≤ M₁)
    (hM2_bd : ∀ x ∈ Set.uIcc a b, |w'' x| ≤ M₂)
    (hL2_bd : ∀ x ∈ Set.uIcc a b, |Φ'' x| ≤ L₂)
    (hL3_bd : ∀ x ∈ Set.uIcc a b, |Φ''' x| ≤ L₃)
    (hwa : w a = 0) (hwb : w b = 0) (hw'a : w' a = 0) (hw'b : w' b = 0) :
    ‖∫ x in a..b, (w x : ℂ) * Complex.exp (-Complex.I * Φ x)‖ ≤
      ((b - a) / d ^ 2) * (M₂ + 3 * M₁ * L₂ / d + M₀ * L₃ / d + 3 * M₀ * L₂ ^ 2 / d ^ 2) := by
  have hw_c : ContinuousOn w (Set.uIcc a b) := fun x hx => (hw_d x hx).continuousAt.continuousWithinAt
  have hw'_c : ContinuousOn w' (Set.uIcc a b) := fun x hx => (hw'_d x hx).continuousAt.continuousWithinAt
  have hΦ'_c : ContinuousOn Φ' (Set.uIcc a b) := fun x hx => (hΦ'_d x hx).continuousAt.continuousWithinAt
  have hΦ''_c : ContinuousOn Φ'' (Set.uIcc a b) := fun x hx => (hΦ''_d x hx).continuousAt.continuousWithinAt
  have hΦ'_ne : ∀ x ∈ Set.uIcc a b, Φ' x ≠ 0 := fun x hx h0 => by
    have := hΦ'_ge x hx; rw [h0, abs_zero] at this; linarith
  -- Apply ibp_once_osc to w
  have hstep1 := ibp_once_osc hab hd hw_d hΦ_d hΦ'_d hw_c hw'_c hΦ'_c hΦ''_c hΦ'_ge hwa hwb
  -- Define ψ(x) = w'(x) / Φ'(x) - w(x) * Φ''(x) / Φ'(x)^2; notice ψ(a) = ψ(b) = 0!
  let ψ : ℝ → ℝ := fun x => w' x / Φ' x - w x * Φ'' x / Φ' x ^ 2
  let ψ' : ℝ → ℝ := fun x =>
    w'' x / Φ' x - 2 * w' x * Φ'' x / Φ' x ^ 2 - w x * Φ''' x / Φ' x ^ 2 +
      2 * w x * Φ'' x ^ 2 / Φ' x ^ 3
  have hψ_d : ∀ x ∈ Set.uIcc a b, HasDerivAt ψ (ψ' x) x := by
    intro x hx
    have hne := hΦ'_ne x hx
    have h1 : HasDerivAt (fun t => w' t / Φ' t) ((w'' x * Φ' x - w' x * Φ'' x) / Φ' x ^ 2) x :=
      (hw'_d x hx).div (hΦ'_d x hx) hne
    have h2 : HasDerivAt (fun t => w t * Φ'' t / Φ' t ^ 2)
        (((w' x * Φ'' x + w x * Φ''' x) * Φ' x ^ 2 - (w x * Φ'' x) * (2 * Φ' x ^ 1 * Φ'' x)) / (Φ' x ^ 2) ^ 2) x := by
      -- clean direct derivation:
      have hnum : HasDerivAt (fun t => w t * Φ'' t) (w' x * Φ'' x + w x * Φ''' x) x :=
        (hw_d x hx).mul (hΦ''_d x hx)
      have hden : HasDerivAt (fun t => Φ' t ^ 2) (2 * Φ' x ^ 1 * Φ'' x) x := by
        simpa using (hΦ'_d x hx).fun_pow 2
      exact hnum.div hden (pow_ne_zero 2 hne)
    refine (h1.sub h2).congr_deriv ?_
    simp only [ψ']; field_simp [hne]; ring
  have hψ_c : ContinuousOn ψ (Set.uIcc a b) := fun x hx => (hψ_d x hx).continuousAt.continuousWithinAt
  have hψ'_c : ContinuousOn ψ' (Set.uIcc a b) := by
    refine (((hw''_c.div hΦ'_c hΦ'_ne).sub
      (((continuousOn_const.mul hw'_c).mul hΦ''_c).div (hΦ'_c.pow 2) (fun x hx => pow_ne_zero 2 (hΦ'_ne x hx)))).sub
      ((hw_c.mul hΦ'''_c).div (hΦ'_c.pow 2) (fun x hx => pow_ne_zero 2 (hΦ'_ne x hx)))).add
      (((continuousOn_const.mul hw_c).mul (hΦ''_c.pow 2)).div (hΦ'_c.pow 3) (fun x hx => pow_ne_zero 3 (hΦ'_ne x hx)))
  have hψa : ψ a = 0 := by simp [ψ, hwa, hw'a]
  have hψb : ψ b = 0 := by simp [ψ, hwb, hw'b]
  have hstep2 := ibp_once_osc hab hd hψ_d hΦ_d hΦ'_d hψ_c hψ'_c hΦ'_c hΦ''_c hΦ'_ge hψa hψb
  rw [hstep1, hstep2, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
  -- Bound the integrand pointwise on uIoc a b ⊆ uIcc a b
  have hpt : ∀ x ∈ Set.uIoc a b,
      ‖((ψ' x / Φ' x - ψ x * Φ'' x / Φ' x ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * Φ x)‖ ≤
        (M₂ + 3 * M₁ * L₂ / d + M₀ * L₃ / d + 3 * M₀ * L₂ ^ 2 / d ^ 2) / d ^ 2 := by
    intro x hx
    have hxm : x ∈ Set.uIcc a b := Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hab] at hx) |> fun h => by rwa [Set.uIcc_of_le hab]
    have hexp1 : ‖Complex.exp (-Complex.I * Φ x)‖ = 1 := by
      have : -Complex.I * (Φ x : ℂ) = ↑(-Φ x) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp1, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hΦ1 := hΦ'_ge x hxm
    have hΦpos : 0 < |Φ' x| := lt_of_lt_of_le hd hΦ1
    have hw0 := hM0_bd x hxm
    have hw1 := hM1_bd x hxm
    have hw2 := hM2_bd x hxm
    have hL2x := hL2_bd x hxm
    have hL3x := hL3_bd x hxm
    have hne := hΦ'_ne x hxm
    have hexpr : ψ' x / Φ' x - ψ x * Φ'' x / Φ' x ^ 2 =
        w'' x / Φ' x ^ 2 - 3 * (w' x * Φ'' x) / Φ' x ^ 3 - w x * Φ''' x / Φ' x ^ 3 +
          3 * (w x * Φ'' x ^ 2) / Φ' x ^ 4 := by
      simp only [ψ, ψ']; field_simp [hne]; ring
    rw [hexpr]
    have hb1 : |w'' x / Φ' x ^ 2| ≤ M₂ / d ^ 2 := by
      rw [abs_div, abs_pow]; exact div_le_div₀ hM₂ hw2 (sq_pos_of_pos hd) (pow_le_pow_left₀ hd.le hΦ1 2)
    have hb2 : |3 * (w' x * Φ'' x) / Φ' x ^ 3| ≤ 3 * M₁ * L₂ / d ^ 3 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_pow]
      exact div_le_div₀ (by positivity)
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul hw1 hL2x (abs_nonneg _) hM₁) (by norm_num))
        (pow_pos hd 3) (pow_le_pow_left₀ hd.le hΦ1 3)
    have hb3 : |w x * Φ''' x / Φ' x ^ 3| ≤ M₀ * L₃ / d ^ 3 := by
      rw [abs_div, abs_mul, abs_pow]
      exact div_le_div₀ (by positivity) (mul_le_mul hw0 hL3x (abs_nonneg _) hM₀) (pow_pos hd 3) (pow_le_pow_left₀ hd.le hΦ1 3)
    have hb4 : |3 * (w x * Φ'' x ^ 2) / Φ' x ^ 4| ≤ 3 * M₀ * L₂ ^ 2 / d ^ 4 := by
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_pow, abs_pow]
      have hsq : |Φ'' x| ^ 2 ≤ L₂ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hL2x 2
      exact div_le_div₀ (by positivity)
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul hw0 hsq (sq_nonneg _) hM₀) (by norm_num))
        (pow_pos hd 4) (pow_le_pow_left₀ hd.le hΦ1 4)
    have htri : |w'' x / Φ' x ^ 2 - 3 * (w' x * Φ'' x) / Φ' x ^ 3 - w x * Φ''' x / Φ' x ^ 3 +
        3 * (w x * Φ'' x ^ 2) / Φ' x ^ 4| ≤
        |w'' x / Φ' x ^ 2| + |3 * (w' x * Φ'' x) / Φ' x ^ 3| + |w x * Φ''' x / Φ' x ^ 3| +
        |3 * (w x * Φ'' x ^ 2) / Φ' x ^ 4| := by
      have h1 := abs_add_le (w'' x / Φ' x ^ 2 - 3 * (w' x * Φ'' x) / Φ' x ^ 3 - w x * Φ''' x / Φ' x ^ 3)
        (3 * (w x * Φ'' x ^ 2) / Φ' x ^ 4)
      have h2 := abs_sub (w'' x / Φ' x ^ 2 - 3 * (w' x * Φ'' x) / Φ' x ^ 3) (w x * Φ''' x / Φ' x ^ 3)
      have h3 := abs_sub (w'' x / Φ' x ^ 2) (3 * (w' x * Φ'' x) / Φ' x ^ 3)
      linarith
    have heq_rhs : M₂ / d ^ 2 + 3 * M₁ * L₂ / d ^ 3 + M₀ * L₃ / d ^ 3 + 3 * M₀ * L₂ ^ 2 / d ^ 4 =
        (M₂ + 3 * M₁ * L₂ / d + M₀ * L₃ / d + 3 * M₀ * L₂ ^ 2 / d ^ 2) / d ^ 2 := by
      field_simp [hd.ne']
    linarith
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_nonneg (sub_nonneg.2 hab)] at hbound
  calc _ ≤ (M₂ + 3 * M₁ * L₂ / d + M₀ * L₃ / d + 3 * M₀ * L₂ ^ 2 / d ^ 2) / d ^ 2 * (b - a) := hbound
    _ = ((b - a) / d ^ 2) * (M₂ + 3 * M₁ * L₂ / d + M₀ * L₃ / d + 3 * M₀ * L₂ ^ 2 / d ^ 2) := by ring

/-- First-order IBP bound on `[c, d]` WITH boundary terms when `Φ'` is monotone and `|Φ'| ≥ δ > 0`. -/
lemma ibp_once_monotone_bd {c d δ M₀ M₁ : ℝ} (hcd : c ≤ d) (hδ : 0 < δ) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    {w w' Φ Φ' Φ'' : ℝ → ℝ}
    (hw_d : ∀ x ∈ Set.uIcc c d, HasDerivAt w (w' x) x)
    (hΦ_d : ∀ x ∈ Set.uIcc c d, HasDerivAt Φ (Φ' x) x)
    (hΦ'_d : ∀ x ∈ Set.uIcc c d, HasDerivAt Φ' (Φ'' x) x)
    (hw'_c : ContinuousOn w' (Set.uIcc c d))
    (hΦ''_c : ContinuousOn Φ'' (Set.uIcc c d))
    (hΦ''_nn : ∀ x ∈ Set.uIcc c d, 0 ≤ Φ'' x)
    (hΦ'_ge : ∀ x ∈ Set.uIcc c d, δ ≤ |Φ' x|)
    (hM0_bd : ∀ x ∈ Set.uIcc c d, |w x| ≤ M₀)
    (hM1_bd : ∀ x ∈ Set.uIcc c d, |w' x| ≤ M₁) :
    ‖∫ x in c..d, (w x : ℂ) * Complex.exp (-Complex.I * Φ x)‖ ≤
      (4 * M₀ + M₁ * (d - c)) / δ := by
  have hw_c : ContinuousOn w (Set.uIcc c d) := fun x hx => (hw_d x hx).continuousAt.continuousWithinAt
  have hΦ_c : ContinuousOn Φ (Set.uIcc c d) := fun x hx => (hΦ_d x hx).continuousAt.continuousWithinAt
  have hΦ'_c : ContinuousOn Φ' (Set.uIcc c d) := fun x hx => (hΦ'_d x hx).continuousAt.continuousWithinAt
  have hΦ'_ne : ∀ x ∈ Set.uIcc c d, Φ' x ≠ 0 := fun x hx h0 => by
    have := hΦ'_ge x hx; rw [h0, abs_zero] at this; linarith
  let u : ℝ → ℂ := fun x => Complex.I * ((w x / Φ' x : ℝ) : ℂ) * Complex.exp (-Complex.I * Φ x)
  have hu_d : ∀ x ∈ Set.uIcc c d,
      HasDerivAt u ((w x : ℂ) * Complex.exp (-Complex.I * Φ x) +
        Complex.I * (((w' x / Φ' x - w x * Φ'' x / Φ' x ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * Φ x))) x := by
    intro x hx
    have hq : HasDerivAt (fun t => w t / Φ' t) (w' x / Φ' x - w x * Φ'' x / Φ' x ^ 2) x := by
      refine ((hw_d x hx).div (hΦ'_d x hx) (hΦ'_ne x hx)).congr_deriv ?_
      rw [sub_div, sq, mul_div_mul_right _ _ (hΦ'_ne x hx)]
    have h1 := (hq.ofReal_comp).const_mul Complex.I
    have h2 : HasDerivAt (fun t => Complex.exp (-Complex.I * Φ t))
        (Complex.exp (-Complex.I * Φ x) * (-Complex.I * Φ' x)) x :=
      (((hΦ_d x hx).ofReal_comp).const_mul (-Complex.I)).cexp
    refine (h1.mul h2).congr_deriv ?_
    have hneC : (Φ' x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hΦ'_ne x hx)
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    have hterm : Complex.I * ((w x : ℂ) / (Φ' x : ℂ)) * (Complex.exp (-Complex.I * ↑(Φ x)) * (-Complex.I * (Φ' x : ℂ))) =
        (w x : ℂ) * Complex.exp (-Complex.I * ↑(Φ x)) := by
      calc Complex.I * ((w x : ℂ) / (Φ' x : ℂ)) * (Complex.exp (-Complex.I * ↑(Φ x)) * (-Complex.I * (Φ' x : ℂ)))
          = (w x : ℂ) * Complex.exp (-Complex.I * ↑(Φ x)) * (-(Complex.I * Complex.I)) * ((Φ' x : ℂ) / (Φ' x : ℂ)) := by ring
        _ = (w x : ℂ) * Complex.exp (-Complex.I * ↑(Φ x)) := by rw [hI2, div_self hneC]; ring
    rw [hterm]; ring
  have hexp_c : ContinuousOn (fun x => Complex.exp (-Complex.I * Φ x)) (Set.uIcc c d) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hΦ_c)).cexp
  have hi1 : IntervalIntegrable (fun x => (w x : ℂ) * Complex.exp (-Complex.I * Φ x)) volume c d :=
    ((Complex.continuous_ofReal.comp_continuousOn hw_c).mul hexp_c).intervalIntegrable
  have hpsi_c : ContinuousOn (fun x => ((w' x / Φ' x - w x * Φ'' x / Φ' x ^ 2 : ℝ) : ℂ)) (Set.uIcc c d) :=
    Complex.continuous_ofReal.comp_continuousOn ((hw'_c.div hΦ'_c hΦ'_ne).sub
      ((hw_c.mul hΦ''_c).div (hΦ'_c.pow 2) (fun x hx => pow_ne_zero 2 (hΦ'_ne x hx))))
  have hi2 : IntervalIntegrable (fun x =>
      Complex.I * (((w' x / Φ' x - w x * Φ'' x / Φ' x ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * Φ x))) volume c d :=
    (continuousOn_const.mul (hpsi_c.mul hexp_c)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hu_d (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul] at hftc
  have heq : ∫ x in c..d, (w x : ℂ) * Complex.exp (-Complex.I * Φ x) =
      (u d - u c) - Complex.I * ∫ x in c..d,
        (((w' x / Φ' x - w x * Φ'' x / Φ' x ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * Φ x)) := by
    linear_combination hftc
  rw [heq]
  have hu_bd : ∀ x ∈ Set.uIcc c d, ‖u x‖ ≤ M₀ / δ := by
    intro x hx
    have hexp1 : ‖Complex.exp (-Complex.I * Φ x)‖ = 1 := by
      have : -Complex.I * (Φ x : ℂ) = ↑(-Φ x) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    simp only [u, norm_mul, Complex.norm_I, one_mul, hexp1, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_div]
    exact div_le_div₀ hM₀ (hM0_bd x hx) hδ (hΦ'_ge x hx)
  have hbdry : ‖u d - u c‖ ≤ 2 * M₀ / δ := by
    have h1 := hu_bd d (Set.right_mem_uIcc)
    have h2 := hu_bd c (Set.left_mem_uIcc)
    have := norm_sub_le (u d) (u c)
    linarith [show M₀ / δ + M₀ / δ = 2 * M₀ / δ by ring]
  -- Bound integral of |w' / Φ'| + |w * Φ'' / Φ'^2|
  have hint_bd : ‖∫ x in c..d, (((w' x / Φ' x - w x * Φ'' x / Φ' x ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * Φ x))‖ ≤
      (2 * M₀ + M₁ * (d - c)) / δ := by
    have hle_norm : ‖∫ x in c..d, (((w' x / Φ' x - w x * Φ'' x / Φ' x ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * Φ x))‖ ≤
        ∫ x in c..d, (M₁ / δ + M₀ * (Φ'' x / Φ' x ^ 2)) := by
      refine (intervalIntegral.norm_integral_le_integral_norm hcd).trans ?_
      refine intervalIntegral.integral_mono_on hcd
        ((hpsi_c.mul hexp_c).norm.intervalIntegrable)
        ((continuousOn_const.add (continuousOn_const.mul (hΦ''_c.div (hΦ'_c.pow 2)
          (fun x hx => pow_ne_zero 2 (hΦ'_ne x hx))))).intervalIntegrable)
        fun x hx => ?_
      have hxm : x ∈ Set.uIcc c d := by rwa [Set.uIcc_of_le hcd]
      have hexp1 : ‖Complex.exp (-Complex.I * Φ x)‖ = 1 := by
        have : -Complex.I * (Φ x : ℂ) = ↑(-Φ x) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp1, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |w' x / Φ' x| ≤ M₁ / δ := by
        rw [abs_div]; exact div_le_div₀ hM₁ (hM1_bd x hxm) hδ (hΦ'_ge x hxm)
      have h2 : |w x * Φ'' x / Φ' x ^ 2| ≤ M₀ * (Φ'' x / Φ' x ^ 2) := by
        rw [abs_div, abs_mul, abs_of_nonneg (hΦ''_nn x hxm), abs_of_nonneg (sq_nonneg (Φ' x)), mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (hM0_bd x hxm) (div_nonneg (hΦ''_nn x hxm) (sq_nonneg _))
      linarith [abs_sub (w' x / Φ' x) (w x * Φ'' x / Φ' x ^ 2)]
    -- FTC for ∫_c^d Φ''(x) / Φ'(x)^2 dx = -1/Φ'(d) - (-1/Φ'(c)) = 1/Φ'(c) - 1/Φ'(d) ≤ 2 / δ
    have hftc2 : ∫ x in c..d, Φ'' x / Φ' x ^ 2 = 1 / Φ' c - 1 / Φ' d := by
      have hd_inv : ∀ x ∈ Set.uIcc c d, HasDerivAt (fun t => -(1 / Φ' t)) (Φ'' x / Φ' x ^ 2) x := by
        intro x hx
        have h : HasDerivAt (fun t => -(Φ' t)⁻¹) (Φ'' x / Φ' x ^ 2) x :=
          (((hΦ'_d x hx).inv (hΦ'_ne x hx)).neg).congr_deriv (by ring)
        simpa [one_div] using h
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_inv
        ((hΦ''_c.div (hΦ'_c.pow 2) (fun x hx => pow_ne_zero 2 (hΦ'_ne x hx))).intervalIntegrable)
      linarith
    have hinv_le : 1 / Φ' c - 1 / Φ' d ≤ 2 / δ := by
      have h1 : |1 / Φ' c| ≤ 1 / δ := by rw [abs_div, abs_one]; exact one_div_le_one_div_of_le hδ (hΦ'_ge c Set.left_mem_uIcc)
      have h2 : |1 / Φ' d| ≤ 1 / δ := by rw [abs_div, abs_one]; exact one_div_le_one_div_of_le hδ (hΦ'_ge d Set.right_mem_uIcc)
      linarith [(le_abs_self _).trans (abs_sub (1 / Φ' c) (1 / Φ' d)), show 1 / δ + 1 / δ = 2 / δ by ring]
    have hval : ∫ x in c..d, (M₁ / δ + M₀ * (Φ'' x / Φ' x ^ 2)) =
        (d - c) * (M₁ / δ) + M₀ * (1 / Φ' c - 1 / Φ' d) := by
      have hcont2 : ContinuousOn (fun x => M₀ * (Φ'' x / Φ' x ^ 2)) (Set.uIcc c d) :=
        continuousOn_const.mul (hΦ''_c.div (hΦ'_c.pow 2) (fun x hx => pow_ne_zero 2 (hΦ'_ne x hx)))
      rw [intervalIntegral.integral_add intervalIntegrable_const hcont2.intervalIntegrable,
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, hftc2]
    rw [hval] at hle_norm
    calc _ ≤ (d - c) * (M₁ / δ) + M₀ * (2 / δ) := hle_norm.trans (by gcongr)
      _ = (2 * M₀ + M₁ * (d - c)) / δ := by ring
  calc ‖(u d - u c) - Complex.I * ∫ x in c..d, (((w' x / Φ' x - w x * Φ'' x / Φ' x ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * Φ x))‖
      ≤ ‖u d - u c‖ + ‖Complex.I * ∫ x in c..d, (((w' x / Φ' x - w x * Φ'' x / Φ' x ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * Φ x))‖ :=
        norm_sub_le _ _
    _ = ‖u d - u c‖ + ‖∫ x in c..d, (((w' x / Φ' x - w x * Φ'' x / Φ' x ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * Φ x))‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ 2 * M₀ / δ + (2 * M₀ + M₁ * (d - c)) / δ := add_le_add hbdry hint_bd
    _ = (4 * M₀ + M₁ * (d - c)) / δ := by ring

/-- Van der Corput second-derivative integral bound: when `Φ'' ≥ λ > 0` on `[a, b]`,
`‖∫_a^b w(x) exp(-i Φ(x)) dx‖ ≤ (10 * M₀ + 2 * M₁ * (b - a)) / √λ`. -/
lemma vdc_second_deriv {a b lam M₀ M₁ : ℝ} (hab : a ≤ b) (hlam : 0 < lam) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    {w w' Φ Φ' Φ'' : ℝ → ℝ}
    (hw_d : ∀ x ∈ Set.uIcc a b, HasDerivAt w (w' x) x)
    (hΦ_d : ∀ x ∈ Set.uIcc a b, HasDerivAt Φ (Φ' x) x)
    (hΦ'_d : ∀ x ∈ Set.uIcc a b, HasDerivAt Φ' (Φ'' x) x)
    (hw'_c : ContinuousOn w' (Set.uIcc a b))
    (hΦ''_c : ContinuousOn Φ'' (Set.uIcc a b))
    (hΦ''_ge : ∀ x ∈ Set.uIcc a b, lam ≤ Φ'' x)
    (hM0_bd : ∀ x ∈ Set.uIcc a b, |w x| ≤ M₀)
    (hM1_bd : ∀ x ∈ Set.uIcc a b, |w' x| ≤ M₁) :
    ‖∫ x in a..b, (w x : ℂ) * Complex.exp (-Complex.I * Φ x)‖ ≤
      (10 * M₀ + 2 * M₁ * (b - a)) / Real.sqrt lam := by
  have hw_c : ContinuousOn w (Set.uIcc a b) := fun x hx => (hw_d x hx).continuousAt.continuousWithinAt
  have hΦ_c : ContinuousOn Φ (Set.uIcc a b) := fun x hx => (hΦ_d x hx).continuousAt.continuousWithinAt
  have hΦ'_c : ContinuousOn Φ' (Set.uIcc a b) := fun x hx => (hΦ'_d x hx).continuousAt.continuousWithinAt
  have hΦ'_c_Icc : ContinuousOn Φ' (Set.Icc a b) := by rwa [Set.uIcc_of_le hab] at hΦ'_c
  have hint_full : ∀ u v, u ∈ Set.Icc a b → v ∈ Set.Icc a b →
      IntervalIntegrable (fun x => (w x : ℂ) * Complex.exp (-Complex.I * Φ x)) volume u v := by
    intro u v hu hv
    have hsub : Set.uIcc u v ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab]; exact Set.uIcc_subset_Icc hu hv
    have hexp_c : ContinuousOn (fun x => Complex.exp (-Complex.I * Φ x)) (Set.uIcc u v) :=
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hΦ_c.mono hsub))).cexp
    exact ContinuousOn.intervalIntegrable (μ := volume) ((Complex.continuous_ofReal.comp_continuousOn (hw_c.mono hsub)).mul hexp_c)
  -- Growth of Φ': for a ≤ x ≤ y ≤ b, Φ' y - Φ' x ≥ lam * (y - x)
  have hΦ'_grow : ∀ x y, a ≤ x → x ≤ y → y ≤ b → lam * (y - x) ≤ Φ' y - Φ' x := by
    intro x y hax hxy hyb
    have hsub : Set.uIcc x y ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab]; exact Set.uIcc_subset_Icc ⟨hax, hxy.trans hyb⟩ ⟨hax.trans hxy, hyb⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hΦ'_d t (hsub ht)) (ContinuousOn.intervalIntegrable (μ := volume) (hΦ''_c.mono hsub))
    rw [← hftc]
    have hle := intervalIntegral.integral_mono_on hxy intervalIntegrable_const
      (ContinuousOn.intervalIntegrable (μ := volume) (hΦ''_c.mono hsub))
      fun t ht => hΦ''_ge t (hsub (by rwa [Set.uIcc_of_le hxy]))
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle
  set δ : ℝ := Real.sqrt lam
  have hδ : 0 < δ := Real.sqrt_pos.2 hlam
  -- Define cut points x₁, x₂ ∈ [a, b] where Φ' crosses -δ and +δ
  set S₁ : Set ℝ := {x ∈ Set.Icc a b | -δ ≤ Φ' x}
  set S₂ : Set ℝ := {x ∈ Set.Icc a b | δ ≤ Φ' x}
  set x₁ : ℝ := if S₁.Nonempty then sInf S₁ else b
  set x₂ : ℝ := if S₂.Nonempty then sInf S₂ else b
  have hx1_mem : x₁ ∈ Set.Icc a b := by
    by_cases h : S₁.Nonempty
    · simp only [x₁, if_pos h]
      exact ⟨le_csInf h (fun x hx => hx.1.1), csInf_le ⟨a, fun x hx => hx.1.1⟩ h.some_mem |>.trans h.some_mem.1.2⟩
    · simp only [x₁, if_neg h]; exact ⟨hab, le_rfl⟩
  have hx2_mem : x₂ ∈ Set.Icc a b := by
    by_cases h : S₂.Nonempty
    · simp only [x₂, if_pos h]
      exact ⟨le_csInf h (fun x hx => hx.1.1), csInf_le ⟨a, fun x hx => hx.1.1⟩ h.some_mem |>.trans h.some_mem.1.2⟩
    · simp only [x₂, if_neg h]; exact ⟨hab, le_rfl⟩
  have hx12 : x₁ ≤ x₂ := by
    by_cases h2 : S₂.Nonempty
    · have h1 : S₁.Nonempty := ⟨h2.some, h2.some_mem.1, by linarith [h2.some_mem.2]⟩
      simp only [x₁, x₂, if_pos h1, if_pos h2]
      exact csInf_le_csInf ⟨a, fun x hx => hx.1.1⟩ h2 (fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
    · simp only [x₂, if_neg h2]; exact hx1_mem.2
  -- Cleanly bound Piece 1: ‖∫_a^{x₁} ...‖ ≤ (4 M₀ + M₁ (x₁ - a)) / δ
  have hbd1 : ‖∫ x in a..x₁, (w x : ℂ) * Complex.exp (-Complex.I * Φ x)‖ ≤ (4 * M₀ + M₁ * (x₁ - a)) / δ := by
    by_cases hax1 : a = x₁
    · rw [hax1, intervalIntegral.integral_same, norm_zero, sub_self, mul_zero, add_zero]; positivity
    · have hax1_lt : a < x₁ := lt_of_le_of_ne hx1_mem.1 hax1
      have hsub : Set.uIcc a x₁ ⊆ Set.uIcc a b := by
        rw [Set.uIcc_of_le hab]; exact Set.uIcc_subset_Icc ⟨le_rfl, hab⟩ hx1_mem
      have hge_abs : ∀ x ∈ Set.uIcc a x₁, δ ≤ |Φ' x| := by
        intro x hx
        rw [Set.uIcc_of_le hx1_mem.1] at hx
        have hle : Φ' x ≤ -δ := by
          by_cases h1 : S₁.Nonempty
          · by_cases hlt : x < x₁
            · by_contra hgt; push_neg at hgt
              simp only [x₁, if_pos h1] at hlt
              exact not_le.2 hlt (csInf_le ⟨a, fun y hy => hy.1.1⟩ ⟨⟨hx.1, hx.2.trans hx1_mem.2⟩, hgt.le⟩)
            · have heq : x = x₁ := le_antisymm hx.2 (not_lt.1 hlt)
              by_contra hgt; push_neg at hgt
              have hcont_at : ContinuousWithinAt Φ' (Set.Icc a b) x := hΦ'_c_Icc x ⟨hx.1, hx.2.trans hx1_mem.2⟩
              rcases Metric.continuousWithinAt_iff.1 hcont_at ((Φ' x - (-δ)) / 2) (by linarith) with ⟨r, hr, hball⟩
              set y := max a (x - r / 2)
              have hy_mem : y ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (by linarith [hx.2.trans hx1_mem.2, hr])⟩
              have hy_lt : y < x := max_lt (heq ▸ hax1_lt) (by linarith)
              have hydist : dist y x < r := by
                rw [Real.dist_eq, abs_of_neg (sub_neg.2 hy_lt)]; linarith [le_max_right a (x - r / 2)]
              have hclose := hball hy_mem hydist
              rw [Real.dist_eq, abs_lt] at hclose
              have hylim : Φ' y ≤ -δ := by
                by_contra hygt; push_neg at hygt
                have hylt' : y < sInf S₁ := by simpa [heq, x₁, if_pos h1] using hy_lt
                exact not_le.2 hylt' (csInf_le ⟨a, fun z hz => hz.1.1⟩ ⟨hy_mem, hygt.le⟩)
              linarith
          · by_contra hgt; push_neg at hgt
            exact h1 ⟨x, ⟨hx.1, hx.2.trans hx1_mem.2⟩, hgt.le⟩
        rw [abs_of_neg (by linarith)]; linarith
      exact ibp_once_monotone_bd hx1_mem.1 hδ hM₀ hM₁
        (fun x hx => hw_d x (hsub hx)) (fun x hx => hΦ_d x (hsub hx)) (fun x hx => hΦ'_d x (hsub hx))
        (hw'_c.mono hsub) (hΦ''_c.mono hsub) (fun x hx => le_trans hlam.le (hΦ''_ge x (hsub hx)))
        hge_abs (fun x hx => hM0_bd x (hsub hx)) (fun x hx => hM1_bd x (hsub hx))
  -- Piece 3: ‖∫_{x₂}^b ...‖ ≤ (4 M₀ + M₁ (b - x₂)) / δ
  have hbd3 : ‖∫ x in x₂..b, (w x : ℂ) * Complex.exp (-Complex.I * Φ x)‖ ≤ (4 * M₀ + M₁ * (b - x₂)) / δ := by
    by_cases hx2b : x₂ = b
    · rw [hx2b, intervalIntegral.integral_same, norm_zero, sub_self, mul_zero, add_zero]; positivity
    · have hx2b_lt : x₂ < b := lt_of_le_of_ne hx2_mem.2 hx2b
      have h2_ne : S₂.Nonempty := by
        by_contra h; apply hx2b; simp [x₂, if_neg h]
      have hsub : Set.uIcc x₂ b ⊆ Set.uIcc a b := by
        rw [Set.uIcc_of_le hab]; exact Set.uIcc_subset_Icc hx2_mem ⟨hab, le_rfl⟩
      have hge_abs : ∀ x ∈ Set.uIcc x₂ b, δ ≤ |Φ' x| := by
        intro x hx
        rw [Set.uIcc_of_le hx2_mem.2] at hx
        have hΦx : δ ≤ Φ' x := by
          -- Φ' is increasing and for every ε > 0 there is y ∈ S₂ with y < x₂ + ε, so Φ' x₂ ≥ δ by continuity
          have hΦx2 : δ ≤ Φ' x₂ := by
            by_contra hlt; push_neg at hlt
            have hcont_at : ContinuousWithinAt Φ' (Set.Icc a b) x₂ := hΦ'_c_Icc x₂ hx2_mem
            rcases Metric.continuousWithinAt_iff.1 hcont_at ((δ - Φ' x₂) / 2) (by linarith) with ⟨r, hr, hball⟩
            have hex : ∃ y ∈ S₂, y < x₂ + r := by
              have hlt' : sInf S₂ < sInf S₂ + r := by linarith
              obtain ⟨y, hyS, hylt⟩ := exists_lt_of_csInf_lt h2_ne hlt'
              exact ⟨y, hyS, by simpa [x₂, if_pos h2_ne] using hylt⟩
            rcases hex with ⟨y, hyS, hylt⟩
            have hyge : x₂ ≤ y := by simp only [x₂, if_pos h2_ne]; exact csInf_le ⟨a, fun z hz => hz.1.1⟩ hyS
            have hydist : dist y x₂ < r := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hyge)]; linarith
            have hclose := hball hyS.1 hydist
            rw [Real.dist_eq, abs_lt] at hclose
            linarith [hyS.2]
          have hgrow := hΦ'_grow x₂ x hx2_mem.1 hx.1 hx.2
          have : 0 ≤ lam * (x - x₂) := mul_nonneg hlam.le (sub_nonneg.2 hx.1)
          linarith
        exact hΦx.trans (le_abs_self _)
      exact ibp_once_monotone_bd hx2_mem.2 hδ hM₀ hM₁
        (fun x hx => hw_d x (hsub hx)) (fun x hx => hΦ_d x (hsub hx)) (fun x hx => hΦ'_d x (hsub hx))
        (hw'_c.mono hsub) (hΦ''_c.mono hsub) (fun x hx => le_trans hlam.le (hΦ''_ge x (hsub hx)))
        hge_abs (fun x hx => hM0_bd x (hsub hx)) (fun x hx => hM1_bd x (hsub hx))
  -- Piece 2: x₂ - x₁ ≤ 2 δ / lam, so ‖∫_{x₁}^{x₂} ...‖ ≤ 2 M₀ δ / lam = 2 M₀ / δ
  have hbd2 : ‖∫ x in x₁..x₂, (w x : ℂ) * Complex.exp (-Complex.I * Φ x)‖ ≤ 2 * M₀ / δ := by
    by_cases hx12_eq : x₁ = x₂
    · rw [hx12_eq, intervalIntegral.integral_same, norm_zero]; positivity
    · have hx12_lt : x₁ < x₂ := lt_of_le_of_ne hx12 hx12_eq
      -- Since x₁ < x₂ ≤ b, S₁ is nonempty (otherwise x₁ = b ≥ x₂), so Φ' x₁ ≥ -δ;
      -- and for every y ∈ [x₁, x₂), y ∉ S₂ so Φ' y < δ, hence Φ' x₂ ≤ δ by continuity!
      have h1_ne : S₁.Nonempty := by
        by_contra h; simp only [x₁, if_neg h] at hx12_lt; linarith [hx2_mem.2]
      have hΦx1 : -δ ≤ Φ' x₁ := by
        by_contra hlt; push_neg at hlt
        have hcont_at : ContinuousWithinAt Φ' (Set.Icc a b) x₁ := hΦ'_c_Icc x₁ hx1_mem
        rcases Metric.continuousWithinAt_iff.1 hcont_at ((-δ - Φ' x₁) / 2) (by linarith) with ⟨r, hr, hball⟩
        obtain ⟨y, hyS, hylt⟩ := exists_lt_of_csInf_lt h1_ne (by linarith : sInf S₁ < sInf S₁ + r)
        have hyge : x₁ ≤ y := by simp only [x₁, if_pos h1_ne]; exact csInf_le ⟨a, fun z hz => hz.1.1⟩ hyS
        have hydist : dist y x₁ < r := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hyge)]
          have : y < x₁ + r := by simpa [x₁, if_pos h1_ne] using hylt
          linarith
        have hclose := hball hyS.1 hydist
        rw [Real.dist_eq, abs_lt] at hclose
        linarith [hyS.2]
      have hΦx2 : Φ' x₂ ≤ δ := by
        by_contra hgt; push_neg at hgt
        have hcont_at : ContinuousWithinAt Φ' (Set.Icc a b) x₂ := hΦ'_c_Icc x₂ hx2_mem
        rcases Metric.continuousWithinAt_iff.1 hcont_at ((Φ' x₂ - δ) / 2) (by linarith) with ⟨r, hr, hball⟩
        set y := max x₁ (x₂ - r / 2)
        have hy_mem : y ∈ Set.Icc a b := ⟨le_trans hx1_mem.1 (le_max_left _ _), max_le hx1_mem.2 (by linarith [hx2_mem.2, hr])⟩
        have hy_lt : y < x₂ := max_lt hx12_lt (by linarith)
        have hydist : dist y x₂ < r := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.2 hy_lt)]; linarith [le_max_right x₁ (x₂ - r / 2)]
        have hclose := hball hy_mem hydist
        rw [Real.dist_eq, abs_lt] at hclose
        have hy_lt_δ : Φ' y < δ := by
          by_contra hyge; push_neg at hyge
          have h2_ne : S₂.Nonempty := ⟨y, hy_mem, hyge⟩
          have hyle : x₂ ≤ y := by simp only [x₂, if_pos h2_ne]; exact csInf_le ⟨a, fun z hz => hz.1.1⟩ ⟨hy_mem, hyge⟩
          linarith
        linarith
      have hlen : x₂ - x₁ ≤ 2 * δ / lam := by
        have hg := hΦ'_grow x₁ x₂ hx1_mem.1 hx12 hx2_mem.2
        rw [le_div_iff₀ hlam]; nlinarith
      have hpt : ∀ x ∈ Set.uIoc x₁ x₂, ‖(w x : ℂ) * Complex.exp (-Complex.I * Φ x)‖ ≤ M₀ := by
        intro x hx
        rw [Set.uIoc_of_le hx12] at hx
        have hxm : x ∈ Set.uIcc a b := by
          rw [Set.uIcc_of_le hab]; exact ⟨hx1_mem.1.trans hx.1.le, hx.2.trans hx2_mem.2⟩
        have hexp1 : ‖Complex.exp (-Complex.I * Φ x)‖ = 1 := by
          have : -Complex.I * (Φ x : ℂ) = ↑(-Φ x) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hexp1, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hM0_bd x hxm
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [abs_of_nonneg (sub_nonneg.2 hx12)] at hb
      have hlam_eq : 2 * δ / lam = 2 / δ := by
        have hsq : δ * δ = lam := Real.mul_self_sqrt hlam.le
        field_simp [hlam.ne', hδ.ne']; nlinarith
      calc ‖∫ x in x₁..x₂, (w x : ℂ) * Complex.exp (-Complex.I * Φ x)‖
          ≤ M₀ * (x₂ - x₁) := hb
        _ ≤ M₀ * (2 * δ / lam) := mul_le_mul_of_nonneg_left hlen hM₀
        _ = 2 * M₀ / δ := by rw [hlam_eq]; ring
  -- Split ∫_a^b = ∫_a^{x₁} + ∫_{x₁}^{x₂} + ∫_{x₂}^b
  have hsplit : ∫ x in a..b, (w x : ℂ) * Complex.exp (-Complex.I * Φ x) =
      (∫ x in a..x₁, (w x : ℂ) * Complex.exp (-Complex.I * Φ x)) +
      (∫ x in x₁..x₂, (w x : ℂ) * Complex.exp (-Complex.I * Φ x)) +
      (∫ x in x₂..b, (w x : ℂ) * Complex.exp (-Complex.I * Φ x)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint_full a x₁ ⟨le_rfl, hab⟩ hx1_mem)
      (hint_full x₁ x₂ hx1_mem hx2_mem),
      intervalIntegral.integral_add_adjacent_intervals (hint_full a x₂ ⟨le_rfl, hab⟩ hx2_mem)
      (hint_full x₂ b hx2_mem ⟨hab, le_rfl⟩)]
  rw [hsplit]
  have htri : ‖((∫ x in a..x₁, (w x : ℂ) * Complex.exp (-Complex.I * Φ x)) +
      (∫ x in x₁..x₂, (w x : ℂ) * Complex.exp (-Complex.I * Φ x))) +
      (∫ x in x₂..b, (w x : ℂ) * Complex.exp (-Complex.I * Φ x))‖ ≤
      ‖∫ x in a..x₁, (w x : ℂ) * Complex.exp (-Complex.I * Φ x)‖ +
      ‖∫ x in x₁..x₂, (w x : ℂ) * Complex.exp (-Complex.I * Φ x)‖ +
      ‖∫ x in x₂..b, (w x : ℂ) * Complex.exp (-Complex.I * Φ x)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hsub_sum : (x₁ - a) + (b - x₂) ≤ b - a := by linarith
  have hcomb : (4 * M₀ + M₁ * (x₁ - a)) / δ + 2 * M₀ / δ + (4 * M₀ + M₁ * (b - x₂)) / δ ≤
      (10 * M₀ + 2 * M₁ * (b - a)) / δ := by
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hδ.le
    nlinarith [sub_nonneg.2 hab]
  linarith

/-- Smooth polynomial coinciding with `bump Z` on `[Z/2, 5Z/2]`. -/
noncomputable def bumpPoly (Z x : ℝ) : ℝ :=
  2 * (1 - ((x - 3 * Z / 2) / Z) ^ 2) ^ 2

noncomputable def bumpPoly' (Z x : ℝ) : ℝ :=
  -(8 / Z) * ((x - 3 * Z / 2) / Z) * (1 - ((x - 3 * Z / 2) / Z) ^ 2)

noncomputable def bumpPoly'' (Z x : ℝ) : ℝ :=
  (8 / Z ^ 2) * (3 * ((x - 3 * Z / 2) / Z) ^ 2 - 1)

lemma bump_eq_bumpPoly {Z x : ℝ} (hx1 : Z / 2 ≤ x) (hx2 : x ≤ 5 * Z / 2) :
    bump Z x = bumpPoly Z x := by
  unfold bump bumpPoly
  rw [if_pos (abs_le.2 ⟨by linarith, by linarith⟩)]

lemma bumpPoly_hasDerivAt {Z : ℝ} (hZ : 0 < Z) (x : ℝ) :
    HasDerivAt (bumpPoly Z) (bumpPoly' Z x) x := by
  have hu : HasDerivAt (fun y : ℝ => (y - 3 * Z / 2) / Z) (1 / Z) x := by
    simpa using ((hasDerivAt_id x).sub_const (3 * Z / 2)).div_const Z
  have hu2 : HasDerivAt (fun y : ℝ => 1 - ((y - 3 * Z / 2) / Z) ^ 2)
      (-(2 * ((x - 3 * Z / 2) / Z) * (1 / Z))) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hu.fun_pow 2)).congr_deriv (by ring)
  have hp : HasDerivAt (bumpPoly Z)
      (2 * (2 * (1 - ((x - 3 * Z / 2) / Z) ^ 2) *
        (-(2 * ((x - 3 * Z / 2) / Z) * (1 / Z))))) x :=
    ((hu2.fun_pow 2).const_mul 2).congr_deriv (by ring)
  refine hp.congr_deriv ?_
  unfold bumpPoly'; norm_num; field_simp [hZ.ne']; ring

lemma bumpPoly'_hasDerivAt {Z : ℝ} (hZ : 0 < Z) (x : ℝ) :
    HasDerivAt (bumpPoly' Z) (bumpPoly'' Z x) x := by
  have hu : HasDerivAt (fun y : ℝ => (y - 3 * Z / 2) / Z) (1 / Z) x := by
    simpa using ((hasDerivAt_id x).sub_const (3 * Z / 2)).div_const Z
  have hu2 : HasDerivAt (fun y : ℝ => 1 - ((y - 3 * Z / 2) / Z) ^ 2)
      (-(2 * ((x - 3 * Z / 2) / Z) * (1 / Z))) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hu.fun_pow 2)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun y : ℝ => -(8 / Z) * ((y - 3 * Z / 2) / Z)) (-(8 / Z) * (1 / Z)) x :=
    hu.const_mul (-(8 / Z))
  have hp : HasDerivAt (bumpPoly' Z)
      ((-(8 / Z) * (1 / Z)) * (1 - ((x - 3 * Z / 2) / Z) ^ 2) +
        (-(8 / Z) * ((x - 3 * Z / 2) / Z)) * (-(2 * ((x - 3 * Z / 2) / Z) * (1 / Z)))) x :=
    h1.mul hu2
  refine hp.congr_deriv ?_
  unfold bumpPoly''; norm_num; field_simp [hZ.ne']; ring

lemma bumpPoly_endpoints {Z : ℝ} (hZ : 0 < Z) :
    bumpPoly Z (Z / 2) = 0 ∧ bumpPoly Z (5 * Z / 2) = 0 ∧
    bumpPoly' Z (Z / 2) = 0 ∧ bumpPoly' Z (5 * Z / 2) = 0 := by
  unfold bumpPoly bumpPoly'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp [hZ.ne']; ring)

lemma bump_continuous {Z : ℝ} (hZ : 0 < Z) : Continuous (bump Z) := by
  have hcont_poly : Continuous (bumpPoly Z) := by unfold bumpPoly; fun_prop
  have heq : bump Z = fun x => if |x - 3 * Z / 2| ≤ Z then bumpPoly Z x else 0 := rfl
  rw [heq]
  refine Continuous.if_le hcont_poly continuous_const (by fun_prop) continuous_const fun x hx => ?_
  have hsq : ((x - 3 * Z / 2) / Z) ^ 2 = 1 := by
    rw [← sq_abs, abs_div, abs_of_pos hZ, hx, div_self hZ.ne', one_pow]
  simp [bumpPoly, hsq]

/-- Smoothly bumped oscillatory kernel `F Z u x = bump Z x * exp(i * u * log(max x (Z/4)))`. -/
noncomputable def bumpOsc (Z u x : ℝ) : ℂ :=
  (bump Z x : ℂ) * Complex.exp (Complex.I * (u * Real.log (max x (Z / 4))))

lemma bumpOsc_continuous {Z u : ℝ} (hZ : 0 < Z) : Continuous (bumpOsc Z u) := by
  have hpos : ∀ x : ℝ, max x (Z / 4) ≠ 0 := fun x => by
    have : 0 < max x (Z / 4) := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    exact this.ne'
  have hlog : Continuous (fun x : ℝ => Real.log (max x (Z / 4))) :=
    Continuous.log (continuous_id.max continuous_const) hpos
  have hexp : Continuous (fun x : ℝ => Complex.exp (Complex.I * ((u : ℂ) * (Real.log (max x (Z / 4)) : ℂ)))) := by
    exact Complex.continuous_exp.comp (continuous_const.mul (continuous_const.mul (Complex.continuous_ofReal.comp hlog)))
  exact (Complex.continuous_ofReal.comp (bump_continuous hZ)).mul hexp

lemma bumpOsc_isBigO_cocompact {Z u : ℝ} (hZ : 0 < Z) :
    (bumpOsc Z u) =O[Filter.cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  rw [Filter.eventually_iff, Filter.mem_cocompact]
  refine ⟨Set.Icc (Z / 2) (5 * Z / 2), isCompact_Icc, fun x hx => ?_⟩
  have h0 : bump Z x = 0 := by
    unfold bump; rw [if_neg]; intro h; rw [abs_le] at h; exact hx ⟨by linarith, by linarith⟩
  simp [bumpOsc, h0]
  positivity

lemma fourier_bumpOsc_eq_intervalIntegral {Z u : ℝ} (hZ : 0 < Z) (ξ : ℝ) :
    𝓕 (bumpOsc Z u) ξ =
      ∫ x in (Z / 2)..(5 * Z / 2),
        (bumpPoly Z x : ℂ) * Complex.exp (-Complex.I * ((2 * Real.pi * ξ * x - u * Real.log x : ℝ) : ℂ)) := by
  have hfeq : 𝓕 (bumpOsc Z u) ξ = ∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) • bumpOsc Z u x := by
    rw [Real.fourier_eq']
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    congr 2; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
  rw [hfeq]
  have hzero : ∀ x ∉ Set.Ioc (Z / 2) (5 * Z / 2),
      Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) • bumpOsc Z u x = 0 := by
    intro x hx
    have hb0 : bump Z x = 0 := by
      by_cases h1 : x < Z / 2
      · exact bump_eq_zero_of_lt h1
      · by_cases h2 : x = Z / 2
        · rw [h2, bump_eq_bumpPoly le_rfl (by linarith)]; exact (bumpPoly_endpoints hZ).1
        · have hgt : 5 * Z / 2 < x := by
            by_contra hle; push_neg at hle
            exact hx ⟨lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2), hle⟩
          exact bump_eq_zero_of_gt hgt
    simp [bumpOsc, hb0]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← intervalIntegral.integral_of_le (by linarith : Z / 2 ≤ 5 * Z / 2)]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => ?_)
  rw [Set.uIoc_of_le (by linarith : Z / 2 ≤ 5 * Z / 2)] at hx
  have hmax : max x (Z / 4) = x := max_eq_left (by linarith [hx.1])
  rw [smul_eq_mul, bumpOsc, bump_eq_bumpPoly hx.1.le hx.2, hmax]
  have hexp : Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) *
      ((bumpPoly Z x : ℂ) * Complex.exp (Complex.I * ((u : ℂ) * (Real.log x : ℂ)))) =
      (bumpPoly Z x : ℂ) * Complex.exp (-Complex.I * ↑(2 * Real.pi * ξ * x - u * Real.log x)) := by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  exact hexp

lemma fourier_bumpOsc_nonstat_bound {Z u : ℝ} (hZ : 1 ≤ Z) (hu : 1 ≤ u) {ξ d : ℝ} (hd : 0 < d)
    (hΦ'_ge : ∀ x ∈ Set.uIcc (Z / 2) (5 * Z / 2), d ≤ |2 * Real.pi * ξ - u / x|) :
    ‖𝓕 (bumpOsc Z u) ξ‖ ≤
      (2 * Z / d ^ 2) * (24 / Z ^ 2 + 96 * u / (Z ^ 3 * d) + 32 * u / (Z ^ 3 * d) +
        96 * u ^ 2 / (Z ^ 4 * d ^ 2)) := by
  have hZ0 : 0 < Z := by linarith
  rw [fourier_bumpOsc_eq_intervalIntegral hZ0]
  let Φ : ℝ → ℝ := fun x => 2 * Real.pi * ξ * x - u * Real.log x
  let Φ' : ℝ → ℝ := fun x => 2 * Real.pi * ξ - u / x
  let Φ'' : ℝ → ℝ := fun x => u / x ^ 2
  let Φ''' : ℝ → ℝ := fun x => -(2 * u / x ^ 3)
  have hIcc : ∀ x ∈ Set.uIcc (Z / 2) (5 * Z / 2), Z / 2 ≤ x ∧ x ≤ 5 * Z / 2 := by
    intro x hx; rwa [Set.uIcc_of_le (by linarith)] at hx
  have hΦ_d : ∀ x ∈ Set.uIcc (Z / 2) (5 * Z / 2), HasDerivAt Φ (Φ' x) x := fun x hx => by
    have hx0 : x ≠ 0 := by linarith [(hIcc x hx).1]
    have h1 : HasDerivAt (fun y : ℝ => 2 * Real.pi * ξ * y) (2 * Real.pi * ξ) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * ξ)
    have h2 : HasDerivAt (fun y : ℝ => u * Real.log y) (u / x) x := by
      simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hx0).const_mul u
    exact h1.sub h2
  have hΦ'_d : ∀ x ∈ Set.uIcc (Z / 2) (5 * Z / 2), HasDerivAt Φ' (Φ'' x) x := fun x hx => by
    have hx0 : x ≠ 0 := by linarith [(hIcc x hx).1]
    have h1 := (hasDerivAt_const x (2 * Real.pi * ξ)).sub (((hasDerivAt_inv hx0).const_mul u))
    refine h1.congr_deriv ?_; simp only [Φ'']; field_simp [hx0]; ring
  have hΦ''_d : ∀ x ∈ Set.uIcc (Z / 2) (5 * Z / 2), HasDerivAt Φ'' (Φ''' x) x := fun x hx => by
    have hx0 : x ≠ 0 := by linarith [(hIcc x hx).1]
    have h1 : HasDerivAt (fun y : ℝ => u * (y ^ 2)⁻¹) (u * (-(2 * x ^ (2 - 1)) / (x ^ 2) ^ 2)) x :=
      ((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx0)).const_mul u
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
      simp [Φ'', div_eq_mul_inv])).congr_deriv ?_
    simp only [Φ''']; norm_num; field_simp [hx0]
  have hbd := ibp_twice_osc_norm (a := Z / 2) (b := 5 * Z / 2) (d := d)
    (M₀ := 2) (M₁ := 8 / Z) (M₂ := 24 / Z ^ 2) (L₂ := 4 * u / Z ^ 2) (L₃ := 16 * u / Z ^ 3)
    (by linarith) hd (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (fun x _ => bumpPoly_hasDerivAt hZ0 x) (fun x _ => bumpPoly'_hasDerivAt hZ0 x)
    hΦ_d hΦ'_d hΦ''_d
    (by unfold bumpPoly''; fun_prop)
    (continuousOn_iff_continuous_restrict.2 (by
      have : Continuous (fun x : Set.uIcc (Z / 2) (5 * Z / 2) => -(2 * u / (x : ℝ) ^ 3)) := by
        refine Continuous.neg (continuous_const.div (continuous_subtype_val.pow 3) fun x => ?_)
        exact pow_ne_zero 3 (by linarith [(hIcc x.1 x.2).1])
      exact this))
    hΦ'_ge
    (fun x hx => by
      have ⟨h1, h2⟩ := hIcc x hx
      rw [← bump_eq_bumpPoly h1 h2, abs_of_nonneg (bump_nonneg Z x)]; exact bump_le_two Z x)
    (fun x hx => by
      have ⟨h1, h2⟩ := hIcc x hx
      have heq : bumpPoly' Z x = bump' Z x := by
        unfold bump' bumpPoly'; rw [if_pos (abs_le.2 ⟨by linarith, by linarith⟩)]
      rw [heq]; exact bump_abs_deriv_le hZ0 x)
    (fun x hx => by
      have ⟨h1, h2⟩ := hIcc x hx
      have heq : bumpPoly'' Z x = bump'' Z x := by
        unfold bump'' bumpPoly''; rw [if_pos (abs_le.2 ⟨by linarith, by linarith⟩)]
      rw [heq]; exact bump_abs_deriv2_le hZ0 x)
    (fun x hx => by
      have ⟨h1, _⟩ := hIcc x hx
      have hx0 : 0 < x := by linarith
      simp only [Φ'']
      rw [abs_of_pos (by positivity)]
      rw [div_le_div_iff₀ (sq_pos_of_pos hx0) (sq_pos_of_pos hZ0)]
      have hsq : (Z / 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have : Z ^ 2 ≤ 4 * x ^ 2 := by linarith [show (Z / 2) ^ 2 = Z ^ 2 / 4 by ring]
      nlinarith)
    (fun x hx => by
      have ⟨h1, _⟩ := hIcc x hx
      have hx0 : 0 < x := by linarith
      simp only [Φ''']
      rw [abs_neg, abs_of_pos (by positivity)]
      rw [div_le_div_iff₀ (pow_pos hx0 3) (pow_pos hZ0 3)]
      have hcube : (Z / 2) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      have : Z ^ 3 ≤ 8 * x ^ 3 := by linarith [show (Z / 2) ^ 3 = Z ^ 3 / 8 by ring]
      nlinarith)
    (bumpPoly_endpoints hZ0).1 (bumpPoly_endpoints hZ0).2.1
    (bumpPoly_endpoints hZ0).2.2.1 (bumpPoly_endpoints hZ0).2.2.2
  refine hbd.trans (le_of_eq ?_)
  field_simp [hZ0.ne', hd.ne']; ring

lemma fourier_bumpOsc_stat_bound {Z u : ℝ} (hZ : 1 ≤ Z) (hu : 1 ≤ u) (ξ : ℝ) :
    ‖𝓕 (bumpOsc Z u) ξ‖ ≤ 130 * Z / Real.sqrt u := by
  have hZ0 : 0 < Z := by linarith
  have hu0 : 0 < u := by linarith
  rw [fourier_bumpOsc_eq_intervalIntegral hZ0]
  let Φ : ℝ → ℝ := fun x => 2 * Real.pi * ξ * x - u * Real.log x
  let Φ' : ℝ → ℝ := fun x => 2 * Real.pi * ξ - u / x
  let Φ'' : ℝ → ℝ := fun x => u / x ^ 2
  have hIcc : ∀ x ∈ Set.uIcc (Z / 2) (5 * Z / 2), Z / 2 ≤ x ∧ x ≤ 5 * Z / 2 := by
    intro x hx; rwa [Set.uIcc_of_le (by linarith)] at hx
  have hΦ_d : ∀ x ∈ Set.uIcc (Z / 2) (5 * Z / 2), HasDerivAt Φ (Φ' x) x := fun x hx => by
    have hx0 : x ≠ 0 := by linarith [(hIcc x hx).1]
    have h1 : HasDerivAt (fun y : ℝ => 2 * Real.pi * ξ * y) (2 * Real.pi * ξ) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * ξ)
    have h2 : HasDerivAt (fun y : ℝ => u * Real.log y) (u / x) x := by
      simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hx0).const_mul u
    exact h1.sub h2
  have hΦ'_d : ∀ x ∈ Set.uIcc (Z / 2) (5 * Z / 2), HasDerivAt Φ' (Φ'' x) x := fun x hx => by
    have hx0 : x ≠ 0 := by linarith [(hIcc x hx).1]
    have h1 := (hasDerivAt_const x (2 * Real.pi * ξ)).sub (((hasDerivAt_inv hx0).const_mul u))
    refine h1.congr_deriv ?_; simp only [Φ'']; field_simp [hx0]; ring
  have hbd := vdc_second_deriv (a := Z / 2) (b := 5 * Z / 2) (lam := 4 * u / (25 * Z ^ 2))
    (M₀ := 2) (M₁ := 8 / Z)
    (by linarith) (by positivity) (by positivity) (by positivity)
    (fun x _ => bumpPoly_hasDerivAt hZ0 x) hΦ_d hΦ'_d
    (by unfold bumpPoly'; fun_prop)
    (continuousOn_iff_continuous_restrict.2 (by
      have : Continuous (fun x : Set.uIcc (Z / 2) (5 * Z / 2) => u / (x : ℝ) ^ 2) := by
        refine continuous_const.div (continuous_subtype_val.pow 2) fun x => ?_
        exact pow_ne_zero 2 (by linarith [(hIcc x.1 x.2).1])
      exact this))
    (fun x hx => by
      have ⟨h1, h2⟩ := hIcc x hx
      have hx0 : 0 < x := by linarith
      simp only [Φ'']
      rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hx0)]
      have hsq : x ^ 2 ≤ (5 * Z / 2) ^ 2 := pow_le_pow_left₀ hx0.le h2 2
      have : 4 * x ^ 2 ≤ 25 * Z ^ 2 := by linarith [show (5 * Z / 2) ^ 2 = 25 * Z ^ 2 / 4 by ring]
      nlinarith)
    (fun x hx => by
      have ⟨h1, h2⟩ := hIcc x hx
      rw [← bump_eq_bumpPoly h1 h2, abs_of_nonneg (bump_nonneg Z x)]; exact bump_le_two Z x)
    (fun x hx => by
      have ⟨h1, h2⟩ := hIcc x hx
      have heq : bumpPoly' Z x = bump' Z x := by
        unfold bump' bumpPoly'; rw [if_pos (abs_le.2 ⟨by linarith, by linarith⟩)]
      rw [heq]; exact bump_abs_deriv_le hZ0 x)
  have hsq : Real.sqrt (4 * u / (25 * Z ^ 2)) = 2 * Real.sqrt u / (5 * Z) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity),
      show (25 * Z ^ 2 : ℝ) = (5 * Z) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hsq] at hbd
  refine hbd.trans (le_of_eq ?_)
  have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.2 hu0).ne'
  field_simp [hZ0.ne', hsu]; ring

/-- Pointwise Fourier bound on `𝓕 (bumpOsc Z u) k` for every integer `k : ℤ`. -/
lemma fourier_bumpOsc_int_bounds {Z u : ℝ} (hZ : 1 ≤ Z) (hu : 1 ≤ u) (k : ℤ) :
    (k = 0 → ‖𝓕 (bumpOsc Z u) (k : ℝ)‖ ≤ 11800 * Z / u ^ 2) ∧
    (k ≤ -1 → ‖𝓕 (bumpOsc Z u) (k : ℝ)‖ ≤ 50 / (Z * (k : ℝ) ^ 2)) ∧
    (1 ≤ k → (k : ℝ) < u / (10 * Real.pi * Z) → ‖𝓕 (bumpOsc Z u) (k : ℝ)‖ ≤ 153200 * Z / u ^ 2) ∧
    (1 ≤ k → 2 * u / (Real.pi * Z) < (k : ℝ) → ‖𝓕 (bumpOsc Z u) (k : ℝ)‖ ≤ 25 / (Z * (k : ℝ) ^ 2)) := by
  have hZ0 : 0 < Z := by linarith
  have hu0 : 0 < u := by linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi0 : 0 < Real.pi := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hk0; rw [hk0]; simp only [Int.cast_zero]
    have hd : 0 < 2 * u / (5 * Z) := by positivity
    have hge : ∀ x ∈ Set.uIcc (Z / 2) (5 * Z / 2), 2 * u / (5 * Z) ≤ |2 * Real.pi * 0 - u / x| := by
      intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      simp only [mul_zero, zero_sub, abs_neg, abs_of_pos (by positivity : 0 < u / x)]
      rw [div_le_div_iff₀ (by positivity) hx0]; nlinarith [hx.2]
    have hb := fourier_bumpOsc_nonstat_bound hZ hu hd hge
    refine hb.trans (le_of_eq ?_)
    field_simp [hZ0.ne', hu0.ne']; ring
  · intro hk
    have hkn : (k : ℝ) ≤ -1 := by exact_mod_cast hk
    have hpos_ux : (0 : ℝ) < 2 * u / (5 * Z) := by positivity
    have hd : 0 < 2 * Real.pi * (-(k : ℝ)) + 2 * u / (5 * Z) := by nlinarith
    have hge : ∀ x ∈ Set.uIcc (Z / 2) (5 * Z / 2),
        2 * Real.pi * (-(k : ℝ)) + 2 * u / (5 * Z) ≤ |2 * Real.pi * (k : ℝ) - u / x| := by
      intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hux : 2 * u / (5 * Z) ≤ u / x := by
        rw [div_le_div_iff₀ (by positivity) hx0]; nlinarith [hx.2]
      rw [abs_of_neg (by nlinarith [show 0 < u / x by positivity])]; linarith
    have hb := fourier_bumpOsc_nonstat_bound hZ hu hd hge
    set d := 2 * Real.pi * (-(k : ℝ)) + 2 * u / (5 * Z)
    have hd1 : 2 * u / (5 * Z) ≤ d := by nlinarith
    have hd2 : 2 * Real.pi * (-(k : ℝ)) ≤ d := by linarith [show (0 : ℝ) ≤ 2 * u / (5 * Z) by positivity]
    have h1 : 96 * u / (Z ^ 3 * d) ≤ 240 / Z ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hZ0)]
      have : 2 * u * Z ^ 2 ≤ 5 * Z ^ 3 * d := by
        have := mul_le_mul_of_nonneg_left hd1 (by positivity : 0 ≤ 5 * Z ^ 3)
        have hEq : 5 * Z ^ 3 * (2 * u / (5 * Z)) = 2 * u * Z ^ 2 := by field_simp [hZ0.ne']
        linarith
      linarith
    have h2 : 32 * u / (Z ^ 3 * d) ≤ 80 / Z ^ 2 := by
      have ha : 32 * u / (Z ^ 3 * d) = (96 * u / (Z ^ 3 * d)) / 3 := by ring
      have hb' : 80 / Z ^ 2 = (240 / Z ^ 2) / 3 := by ring
      linarith [h1, ha, hb']
    have h3 : 96 * u ^ 2 / (Z ^ 4 * d ^ 2) ≤ 600 / Z ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hZ0)]
      have hsq : (2 * u / (5 * Z)) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hd1 2
      have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 25 * Z ^ 4)
      have hEq : 25 * Z ^ 4 * (2 * u / (5 * Z)) ^ 2 = 4 * u ^ 2 * Z ^ 2 := by field_simp [hZ0.ne']; ring
      linarith
    have hinner : 24 / Z ^ 2 + 96 * u / (Z ^ 3 * d) + 32 * u / (Z ^ 3 * d) + 96 * u ^ 2 / (Z ^ 4 * d ^ 2) ≤
        944 / Z ^ 2 := by
      linarith [h1, h2, h3, show 24 / Z ^ 2 + 240 / Z ^ 2 + 80 / Z ^ 2 + 600 / Z ^ 2 = 944 / Z ^ 2 by ring]
    have houter : (2 * Z / d ^ 2) * (944 / Z ^ 2) ≤ 50 / (Z * (k : ℝ) ^ 2) := by
      have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by nlinarith
      have hstep : (2 * Z / d ^ 2) * (944 / Z ^ 2) = 1888 / (Z * d ^ 2) := by field_simp [hZ0.ne', hd.ne']; ring
      rw [hstep, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpi314 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have h628 : 6.28 * (-(k : ℝ)) ≤ d := by nlinarith
      have hsq' : (6.28 * (-(k : ℝ))) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by nlinarith) h628 2
      have : 39.4 * (k : ℝ) ^ 2 ≤ d ^ 2 := by nlinarith
      nlinarith
    exact hb.trans ((mul_le_mul_of_nonneg_left hinner (by positivity)).trans houter)
  · intro hk hlt
    have hd : 0 < u / (5 * Z) := by positivity
    have hge : ∀ x ∈ Set.uIcc (Z / 2) (5 * Z / 2), u / (5 * Z) ≤ |2 * Real.pi * (k : ℝ) - u / x| := by
      intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      have h2pk : 2 * Real.pi * (k : ℝ) < u / (5 * Z) := by
        have := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2 * Real.pi)
        have hEq : 2 * Real.pi * (u / (10 * Real.pi * Z)) = u / (5 * Z) := by field_simp [hpi0.ne', hZ0.ne']; ring
        linarith
      have hux : 2 * u / (5 * Z) ≤ u / x := by
        rw [div_le_div_iff₀ (by positivity) hx0]; nlinarith [hx.2]
      have hux2 : 2 * (u / (5 * Z)) = 2 * u / (5 * Z) := by ring
      rw [abs_of_neg (by linarith [h2pk, hux, hux2, hd])]; linarith [h2pk, hux, hux2]
    have hb := fourier_bumpOsc_nonstat_bound hZ hu hd hge
    refine hb.trans (le_of_eq ?_)
    field_simp [hZ0.ne', hu0.ne']; ring
  · intro hk hgt
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hd : 0 < Real.pi * (k : ℝ) := by positivity
    have hge : ∀ x ∈ Set.uIcc (Z / 2) (5 * Z / 2), Real.pi * (k : ℝ) ≤ |2 * Real.pi * (k : ℝ) - u / x| := by
      intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hux : u / x ≤ 2 * u / Z := by
        rw [div_le_div_iff₀ hx0 hZ0]; nlinarith [hx.1]
      have hlt : 2 * u / Z < Real.pi * (k : ℝ) := by
        have := mul_lt_mul_of_pos_left hgt hpi0
        have hEq : Real.pi * (2 * u / (Real.pi * Z)) = 2 * u / Z := by field_simp [hpi0.ne', hZ0.ne']
        linarith
      rw [abs_of_pos (by linarith)]; linarith
    have hb := fourier_bumpOsc_nonstat_bound hZ hu hd hge
    set d := Real.pi * (k : ℝ)
    have hud : 2 * u / Z ≤ d := by
      have := mul_lt_mul_of_pos_left hgt hpi0
      have hEq : Real.pi * (2 * u / (Real.pi * Z)) = 2 * u / Z := by field_simp [hpi0.ne', hZ0.ne']
      linarith
    have h1 : 96 * u / (Z ^ 3 * d) ≤ 48 / Z ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hZ0)]
      have := mul_le_mul_of_nonneg_left hud (by positivity : 0 ≤ Z ^ 3)
      have hEq : Z ^ 3 * (2 * u / Z) = 2 * u * Z ^ 2 := by field_simp [hZ0.ne']
      linarith
    have h2 : 32 * u / (Z ^ 3 * d) ≤ 16 / Z ^ 2 := by
      have ha : 32 * u / (Z ^ 3 * d) = (96 * u / (Z ^ 3 * d)) / 3 := by ring
      have hb' : 16 / Z ^ 2 = (48 / Z ^ 2) / 3 := by ring
      linarith [h1, ha, hb']
    have h3 : 96 * u ^ 2 / (Z ^ 4 * d ^ 2) ≤ 24 / Z ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hZ0)]
      have hsq : (2 * u / Z) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hud 2
      have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ Z ^ 4)
      have hEq : Z ^ 4 * (2 * u / Z) ^ 2 = 4 * u ^ 2 * Z ^ 2 := by field_simp [hZ0.ne']; ring
      linarith
    have hinner : 24 / Z ^ 2 + 96 * u / (Z ^ 3 * d) + 32 * u / (Z ^ 3 * d) + 96 * u ^ 2 / (Z ^ 4 * d ^ 2) ≤
        112 / Z ^ 2 := by
      linarith [h1, h2, h3, show 24 / Z ^ 2 + 48 / Z ^ 2 + 16 / Z ^ 2 + 24 / Z ^ 2 = 112 / Z ^ 2 by ring]
    have houter : (2 * Z / d ^ 2) * (112 / Z ^ 2) ≤ 25 / (Z * (k : ℝ) ^ 2) := by
      have hstep : (2 * Z / d ^ 2) * (112 / Z ^ 2) = 224 / (Z * (Real.pi ^ 2 * (k : ℝ) ^ 2)) := by
        simp only [d]; field_simp [hZ0.ne', hpi0.ne', (by linarith : (k : ℝ) ≠ 0)]; ring
      rw [hstep, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
      have hZk2 : (0 : ℝ) < Z * (k : ℝ) ^ 2 := by positivity
      have hmul : 9 * (Z * (k : ℝ) ^ 2) ≤ Real.pi ^ 2 * (Z * (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hpi2 hZk2.le
      linarith [show 25 * (Z * (Real.pi ^ 2 * (k : ℝ) ^ 2)) = 25 * (Real.pi ^ 2 * (Z * (k : ℝ) ^ 2)) by ring]
    exact hb.trans ((mul_le_mul_of_nonneg_left hinner (by positivity)).trans houter)

/-- Elementary `∑_{n=1}^N 1 / n^2 ≤ 2` via telescoping `1 / n^2 ≤ 1 / (n - 1) - 1 / n`. -/
lemma inv_sq_sum_le_two (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
      -- Actually prove the stronger `≤ 2 - 1 / N` for `N ≥ 1`!
      suffices h : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) by
        have := h (n + 1) (by omega)
        have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
        linarith
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp; norm_num
      | succ k hk ihk =>
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp)]
        have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
        have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast
          have hsub : 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
            field_simp [hk0.ne', (by linarith : (k : ℝ) + 1 ≠ 0)]; ring
          rw [hsub]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
        linarith

lemma tsum_inv_sq_pos_le_two : ∑' n : ℕ, (if 1 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) ≤ 2 := by
  have hsumm : Summable (fun n : ℕ => if 1 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) := by
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
      (Real.summable_one_div_nat_pow.2 one_lt_two)
    split_ifs <;> [exact le_rfl; positivity]
  refine hsumm.tsum_le_of_sum_le fun s => ?_
  let N := s.sup id
  calc ∑ n ∈ s, (if 1 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0)
      ≤ ∑ n ∈ Finset.range (N + 1), (if 1 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => Finset.mem_range.2
          (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))) (fun _ _ _ => by split_ifs <;> positivity)
    _ = ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun n hn => by simp [(Finset.mem_Icc.1 hn).1])
        ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    _ ≤ 2 := inv_sq_sum_le_two N

/-- Poisson summation kernel bound for `u ≥ 1`, `Z ≥ 1`:
`‖∑_{m ∈ J} bump Z m * m^{i u}‖ ≤ 11800 Z / u^2 + 5250 √u`. -/
lemma kernel_bound_pos {Z u : ℝ} (hZ : 1 ≤ Z) (hu : 1 ≤ u) :
    ‖∑ m ∈ Finset.Icc ⌈Z / 2⌉₊ ⌊5 * Z / 2⌋₊, (bump Z m : ℂ) * (m : ℂ) ^ (Complex.I * u)‖ ≤
      11800 * Z / u ^ 2 + 5250 * Real.sqrt u := by
  have hZ0 : 0 < Z := by linarith
  have hu0 : 0 < u := by linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi0 : 0 < Real.pi := by linarith
  set J := Finset.Icc ⌈Z / 2⌉₊ ⌊5 * Z / 2⌋₊
  set K_hi : ℕ := ⌊2 * u / (Real.pi * Z)⌋₊
  -- Majorant `M : ℤ → ℝ` for `‖𝓕 (bumpOsc Z u) k‖`, summable over `ℤ`
  let M : ℤ → ℝ := fun k =>
    if k = 0 then 11800 * Z / u ^ 2
    else if k ≤ -1 then 50 / (Z * (k : ℝ) ^ 2)
    else if (k : ℝ) < u / (10 * Real.pi * Z) then 153200 * Z / u ^ 2
    else if (k : ℝ) ≤ 2 * u / (Real.pi * Z) then 130 * Z / Real.sqrt u
    else 25 / (Z * (k : ℝ) ^ 2)
  have hM_nn : ∀ k : ℤ, 0 ≤ M k := fun k => by simp only [M]; split_ifs <;> positivity
  have hF_le_M : ∀ k : ℤ, ‖𝓕 (bumpOsc Z u) (k : ℝ)‖ ≤ M k := fun k => by
    have ⟨h0, hneg, hlow, hhigh⟩ := fourier_bumpOsc_int_bounds hZ hu k
    simp only [M]
    split_ifs with c0 c1 c2 c3
    · exact h0 c0
    · exact hneg c1
    · exact hlow (by omega) c2
    · exact fourier_bumpOsc_stat_bound hZ hu (k : ℝ)
    · exact hhigh (by omega) (lt_of_not_ge c3)
  -- `M` is summable over `ℤ` (agrees with `O(1/k^2)` outside `[-1, K_hi]`)
  have htail_summ : Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else 50 / (Z * (k : ℝ) ^ 2)) := by
    have hbase : Summable (fun k : ℤ => (|((k : ℝ))| ^ (-(2 : ℝ)))) :=
      Real.summable_abs_int_rpow one_lt_two
    refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
      (hbase.mul_left (50 / Z))
    split_ifs with hk
    · positivity
    · have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have hpow : |(k : ℝ)| ^ (-(2 : ℝ)) = 1 / (k : ℝ) ^ 2 := by
        rw [Real.rpow_neg (abs_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, sq_abs, one_div]
      rw [hpow]; ring_nf; exact le_rfl
  have hM_summ : Summable M := by
    refine Summable.of_norm_bounded_eventually htail_summ ?_
    rw [Filter.eventually_cofinite]
    refine ((Finset.Icc (0 : ℤ) (K_hi : ℤ)).finite_toSet).subset fun k hk => ?_
    simp only [Set.mem_setOf_eq, not_le] at hk
    simp only [Finset.mem_coe, Finset.mem_Icc]
    by_contra hout
    have hle : ‖M k‖ ≤ if k = 0 then (0 : ℝ) else 50 / (Z * (k : ℝ) ^ 2) := by
      rw [Real.norm_of_nonneg (hM_nn k)]
      by_cases hkn : k ≤ -1
      · simp only [M, if_neg (by omega : k ≠ 0), if_pos hkn]; exact le_rfl
      · have hk_gt : (K_hi : ℤ) < k := by omega
        have hk_gt_r : 2 * u / (Real.pi * Z) < (k : ℝ) := by
          have h1 : 2 * u / (Real.pi * Z) < (K_hi : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : (K_hi : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : (K_hi : ℤ) + 1 ≤ k)
          linarith
        have hnot1 : ¬ (k : ℝ) < u / (10 * Real.pi * Z) := by
          push_neg
          have : u / (10 * Real.pi * Z) ≤ 2 * u / (Real.pi * Z) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [mul_pos hpi0 hZ0]
          linarith
        simp only [M, if_neg (by omega : k ≠ 0), if_neg hkn, if_neg hnot1,
          if_neg (not_le.2 hk_gt_r)]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact not_lt.2 hle hk
  have hFf_summ : Summable (fun k : ℤ => 𝓕 (bumpOsc Z u) (k : ℝ)) :=
    Summable.of_norm_bounded hM_summ hF_le_M
  -- Apply Mathlib's Poisson summation at x = 0
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (bumpOsc_continuous hZ0) one_lt_two (bumpOsc_isBigO_cocompact hZ0) hFf_summ 0
  -- LHS of Poisson equals our finite sum over J
  have hlhs : ∑' n : ℤ, bumpOsc Z u (0 + (n : ℝ)) =
      ∑ m ∈ J, (bump Z m : ℂ) * (m : ℂ) ^ (Complex.I * u) := by
    have hsupp : ∀ n : ℤ, n ∉ J.image (Nat.cast : ℕ → ℤ) → bumpOsc Z u (0 + (n : ℝ)) = 0 := by
      intro n hn
      simp only [zero_add, bumpOsc]
      have hb0 : bump Z (n : ℝ) = 0 := by
        by_cases h1 : (n : ℝ) < Z / 2
        · exact bump_eq_zero_of_lt h1
        · by_cases h2 : 5 * Z / 2 < (n : ℝ)
          · exact bump_eq_zero_of_gt h2
          · exfalso; push_neg at h1 h2
            have hn_nn : 0 ≤ n := by
              have : (0 : ℝ) < (n : ℝ) := by linarith
              exact_mod_cast this.le
            lift n to ℕ using hn_nn
            apply hn
            exact Finset.mem_image.2 ⟨n, Finset.mem_Icc.2 ⟨Nat.ceil_le.2 h1, Nat.le_floor h2⟩, rfl⟩
      simp [hb0]
    rw [tsum_eq_sum hsupp, Finset.sum_image (fun a _ b _ hab => by exact_mod_cast hab)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_ge : Z / 2 ≤ (m : ℝ) := Nat.le_of_ceil_le (Finset.mem_Icc.1 hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    simp only [zero_add, bumpOsc, Int.cast_natCast, max_eq_left (by linarith : Z / 4 ≤ (m : ℝ))]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hmC, ← Complex.ofReal_natCast, ← Complex.ofReal_log hm_pos.le]
    congr 1; push_cast; ring
  -- RHS of Poisson has `fourier k 0 = 1`
  have hrhs : ∑' k : ℤ, 𝓕 (bumpOsc Z u) (k : ℝ) * fourier k ((0 : ℝ) : UnitAddCircle) =
      ∑' k : ℤ, 𝓕 (bumpOsc Z u) (k : ℝ) := by
    refine tsum_congr fun k => ?_
    simp [fourier_apply]
  rw [hlhs, hrhs] at hpois
  rw [hpois]
  -- Bound `‖∑' k, 𝓕 f k‖ ≤ ∑' k, M k ≤ 11800 Z / u^2 + 5250 √u`
  have hnorm_le : ‖∑' k : ℤ, 𝓕 (bumpOsc Z u) (k : ℝ)‖ ≤ ∑' k : ℤ, M k :=
    (norm_tsum_le_tsum_norm hFf_summ.norm).trans (hFf_summ.norm.tsum_le_tsum hF_le_M hM_summ)
  refine hnorm_le.trans (hM_summ.tsum_le_of_sum_le fun s => ?_)
  -- Partition `s : Finset ℤ` into the 5 cases
  let s0 := s.filter (fun k : ℤ => k = 0)
  let s1 := s.filter (fun k : ℤ => k ≤ -1)
  let s2 := s.filter (fun k : ℤ => 1 ≤ k ∧ (k : ℝ) < u / (10 * Real.pi * Z))
  let s3 := s.filter (fun k : ℤ => 1 ≤ k ∧ u / (10 * Real.pi * Z) ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 * u / (Real.pi * Z))
  let s4 := s.filter (fun k : ℤ => 1 ≤ k ∧ 2 * u / (Real.pi * Z) < (k : ℝ))
  have hsplit : ∑ k ∈ s, M k ≤
      (∑ k ∈ s0, M k) + (∑ k ∈ s1, M k) + (∑ k ∈ s2, M k) + (∑ k ∈ s3, M k) + (∑ k ∈ s4, M k) := by
    have hsub : s ⊆ s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4 := by
      intro k hk
      simp only [Finset.mem_union, Finset.mem_filter, s0, s1, s2, s3, s4]
      by_cases h0 : k = 0
      · left; left; left; left; exact ⟨hk, h0⟩
      · by_cases hneg : k ≤ -1
        · left; left; left; right; exact ⟨hk, hneg⟩
        · have hk1 : 1 ≤ k := by omega
          by_cases hlow : (k : ℝ) < u / (10 * Real.pi * Z)
          · left; left; right; exact ⟨hk, hk1, hlow⟩
          · by_cases hmid : (k : ℝ) ≤ 2 * u / (Real.pi * Z)
            · left; right; exact ⟨hk, hk1, not_lt.1 hlow, hmid⟩
            · right; exact ⟨hk, hk1, not_le.1 hmid⟩
    calc ∑ k ∈ s, M k ≤ ∑ k ∈ s0 ∪ s1 ∪ s2 ∪ s3 ∪ s4, M k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hM_nn k)
      _ ≤ _ := by
          have u_le : ∀ a b : Finset ℤ, ∑ k ∈ a ∪ b, M k ≤ ∑ k ∈ a, M k + ∑ k ∈ b, M k := fun a b => by
            have hi := Finset.sum_union_inter (s₁ := a) (s₂ := b) (f := M)
            have hnn : 0 ≤ ∑ k ∈ a ∩ b, M k := Finset.sum_nonneg fun k _ => hM_nn k
            linarith
          have u1 := u_le (s0 ∪ s1 ∪ s2 ∪ s3) s4
          have u2 := u_le (s0 ∪ s1 ∪ s2) s3
          have u3 := u_le (s0 ∪ s1) s2
          have u4 := u_le s0 s1
          linarith
  have hsu1 : 1 ≤ Real.sqrt u := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu
  have hb0 : ∑ k ∈ s0, M k ≤ 11800 * Z / u ^ 2 := by
    have hsub0 : s0 ⊆ {0} := fun k hk => Finset.mem_singleton.2 (Finset.mem_filter.1 hk).2
    calc ∑ k ∈ s0, M k ≤ ∑ k ∈ ({0} : Finset ℤ), M k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub0 (fun k _ _ => hM_nn k)
      _ = 11800 * Z / u ^ 2 := by simp [M]
  have hb1 : ∑ k ∈ s1, M k ≤ 100 := by
    let N := s1.sup (fun k : ℤ => k.natAbs)
    have hsum_eq : ∑ k ∈ s1, M k = ∑ k ∈ s1, (50 / Z) * (1 / (k.natAbs : ℝ) ^ 2) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ -1 := (Finset.mem_filter.1 hk).2
      simp only [M, if_neg (by omega : k ≠ 0), if_pos hkn]
      have hsq : (k : ℝ) ^ 2 = (k.natAbs : ℝ) ^ 2 := by
        rw [← Int.cast_pow, ← Int.natAbs_sq k, Int.cast_pow, Int.cast_natCast]
      rw [hsq]; ring
    rw [hsum_eq, ← Finset.mul_sum]
    have hmap : ∑ k ∈ s1, (1 : ℝ) / (k.natAbs : ℝ) ^ 2 ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 := by
      have hinj : Set.InjOn Int.natAbs (s1 : Set ℤ) := fun a ha b hb hab => by
        have ha' : a ≤ -1 := (Finset.mem_filter.1 ha).2
        have hb' : b ≤ -1 := (Finset.mem_filter.1 hb).2
        omega
      rw [← Finset.sum_image (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity)
      rcases Finset.mem_image.1 hn with ⟨k, hk, rfl⟩
      have hkn : k ≤ -1 := (Finset.mem_filter.1 hk).2
      exact Finset.mem_Icc.2 ⟨by omega, Finset.le_sup (f := fun k : ℤ => k.natAbs) hk⟩
    have h50Z : 50 / Z ≤ 50 := div_le_self (by norm_num) hZ
    calc (50 / Z) * ∑ k ∈ s1, (1 : ℝ) / (k.natAbs : ℝ) ^ 2
        ≤ (50 / Z) * 2 := mul_le_mul_of_nonneg_left (hmap.trans (inv_sq_sum_le_two N)) (by positivity)
      _ ≤ 50 * 2 := by linarith
      _ = 100 := by norm_num
  have hb2 : ∑ k ∈ s2, M k ≤ 5000 * Real.sqrt u := by
    have hsub2 : s2 ⊆ (Finset.Icc 1 ⌊u / (10 * Real.pi * Z)⌋₊).image (Nat.cast : ℕ → ℤ) := by
      intro k hk
      have ⟨hk1, hlt⟩ := (Finset.mem_filter.1 hk).2
      lift k to ℕ using (by omega : 0 ≤ k)
      exact Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨by omega, Nat.le_floor hlt.le⟩, rfl⟩
    have hcard2 : (s2.card : ℝ) ≤ u / (10 * Real.pi * Z) := by
      have hc1 : s2.card ≤ ⌊u / (10 * Real.pi * Z)⌋₊ :=
        (Finset.card_le_card hsub2).trans (Finset.card_image_le.trans (by simp))
      exact (by exact_mod_cast hc1 : (s2.card : ℝ) ≤ (⌊u / (10 * Real.pi * Z)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hval2 : ∀ k ∈ s2, M k = 153200 * Z / u ^ 2 := fun k hk => by
      have ⟨hk1, hlt⟩ := (Finset.mem_filter.1 hk).2
      simp only [M, if_neg (by omega : k ≠ 0), if_neg (by omega : ¬ k ≤ -1), if_pos hlt]
    rw [Finset.sum_congr rfl hval2, Finset.sum_const, nsmul_eq_mul]
    calc (s2.card : ℝ) * (153200 * Z / u ^ 2)
        ≤ (u / (10 * Real.pi * Z)) * (153200 * Z / u ^ 2) :=
          mul_le_mul_of_nonneg_right hcard2 (by positivity)
      _ = 15320 / (Real.pi * u) := by field_simp [hZ0.ne', hu0.ne', hpi0.ne']; ring
      _ ≤ 15320 / (3.14 * 1) := by
          have hpi314 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
      _ ≤ 5000 * 1 := by norm_num
      _ ≤ 5000 * Real.sqrt u := by nlinarith
  have hb3 : ∑ k ∈ s3, M k ≤ 100 * Real.sqrt u := by
    have hsub3 : s3 ⊆ (Finset.Icc 1 K_hi).image (Nat.cast : ℕ → ℤ) := by
      intro k hk
      have ⟨hk1, _, hle⟩ := (Finset.mem_filter.1 hk).2
      lift k to ℕ using (by omega : 0 ≤ k)
      exact Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨by omega, Nat.le_floor hle⟩, rfl⟩
    have hcard3 : (s3.card : ℝ) ≤ 2 * u / (Real.pi * Z) := by
      have hc1 : s3.card ≤ K_hi :=
        (Finset.card_le_card hsub3).trans (Finset.card_image_le.trans (by simp))
      exact (by exact_mod_cast hc1 : (s3.card : ℝ) ≤ (K_hi : ℝ)).trans (Nat.floor_le (by positivity))
    have hval3 : ∀ k ∈ s3, M k = 130 * Z / Real.sqrt u := fun k hk => by
      have ⟨hk1, hge, hle⟩ := (Finset.mem_filter.1 hk).2
      simp only [M, if_neg (by omega : k ≠ 0), if_neg (by omega : ¬ k ≤ -1),
        if_neg (not_lt.2 hge), if_pos hle]
    rw [Finset.sum_congr rfl hval3, Finset.sum_const, nsmul_eq_mul]
    have hsu_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.2 hu0).ne'
    calc (s3.card : ℝ) * (130 * Z / Real.sqrt u)
        ≤ (2 * u / (Real.pi * Z)) * (130 * Z / Real.sqrt u) :=
          mul_le_mul_of_nonneg_right hcard3 (by positivity)
      _ = (260 / Real.pi) * Real.sqrt u := by
          have hsq : u = Real.sqrt u * Real.sqrt u := (Real.mul_self_sqrt hu0.le).symm
          field_simp [hZ0.ne', hpi0.ne', hsu_ne]; nlinarith
      _ ≤ 100 * Real.sqrt u := by
          have : 260 / Real.pi ≤ 100 := by rw [div_le_iff₀ hpi0]; linarith
          nlinarith [Real.sqrt_nonneg u]
  have hb4 : ∑ k ∈ s4, M k ≤ 50 := by
    let N := s4.sup (fun k : ℤ => k.natAbs)
    have hsum_eq : ∑ k ∈ s4, M k = ∑ k ∈ s4, (25 / Z) * (1 / (k.natAbs : ℝ) ^ 2) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have ⟨hk1, hgt⟩ := (Finset.mem_filter.1 hk).2
      have hnot_low : ¬ (k : ℝ) < u / (10 * Real.pi * Z) := by
        push_neg
        have : u / (10 * Real.pi * Z) ≤ 2 * u / (Real.pi * Z) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_pos hpi0 hZ0]
        linarith
      simp only [M, if_neg (by omega : k ≠ 0), if_neg (by omega : ¬ k ≤ -1),
        if_neg hnot_low, if_neg (not_le.2 hgt)]
      have hsq : (k : ℝ) ^ 2 = (k.natAbs : ℝ) ^ 2 := by
        rw [← Int.cast_pow, ← Int.natAbs_sq k, Int.cast_pow, Int.cast_natCast]
      rw [hsq]; ring
    rw [hsum_eq, ← Finset.mul_sum]
    have hmap : ∑ k ∈ s4, (1 : ℝ) / (k.natAbs : ℝ) ^ 2 ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 := by
      have hinj : Set.InjOn Int.natAbs (s4 : Set ℤ) := fun a ha b hb hab => by
        have ha' : 1 ≤ a := (Finset.mem_filter.1 ha).2.1
        have hb' : 1 ≤ b := (Finset.mem_filter.1 hb).2.1
        omega
      rw [← Finset.sum_image (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity)
      rcases Finset.mem_image.1 hn with ⟨k, hk, rfl⟩
      have hk1 : 1 ≤ k := (Finset.mem_filter.1 hk).2.1
      exact Finset.mem_Icc.2 ⟨by omega, Finset.le_sup (f := fun k : ℤ => k.natAbs) hk⟩
    have h25Z : 25 / Z ≤ 25 := div_le_self (by norm_num) hZ
    calc (25 / Z) * ∑ k ∈ s4, (1 : ℝ) / (k.natAbs : ℝ) ^ 2
        ≤ (25 / Z) * 2 := mul_le_mul_of_nonneg_left (hmap.trans (inv_sq_sum_le_two N)) (by positivity)
      _ ≤ 25 * 2 := by linarith
      _ = 50 := by norm_num
  linarith

/-- Kernel bound for any `|τ| ≥ 1`, using conjugation for `τ > 0`. -/
lemma kernel_bound_abs {Z τ : ℝ} (hZ : 1 ≤ Z) (hτ : 1 ≤ |τ|) :
    ‖∑ m ∈ Finset.Icc ⌈Z / 2⌉₊ ⌊5 * Z / 2⌋₊, (bump Z m : ℂ) * (m : ℂ) ^ (-Complex.I * τ)‖ ≤
      11800 * Z / |τ| ^ 2 + 5250 * Real.sqrt |τ| := by
  by_cases hneg : τ < 0
  · have hu : 1 ≤ -τ := by rw [abs_of_neg hneg] at hτ; exact hτ
    have habs : |τ| = -τ := abs_of_neg hneg
    rw [habs]
    have hcongr : ∑ m ∈ Finset.Icc ⌈Z / 2⌉₊ ⌊5 * Z / 2⌋₊, (bump Z m : ℂ) * (m : ℂ) ^ (-Complex.I * (τ : ℂ)) =
        ∑ m ∈ Finset.Icc ⌈Z / 2⌉₊ ⌊5 * Z / 2⌋₊, (bump Z m : ℂ) * (m : ℂ) ^ (Complex.I * ((-τ : ℝ) : ℂ)) := by
      refine Finset.sum_congr rfl fun m _ => ?_; congr 2; push_cast; ring
    rw [hcongr]
    exact kernel_bound_pos hZ hu
  · push_neg at hneg
    have hu : 1 ≤ τ := by rw [abs_of_nonneg hneg] at hτ; exact hτ
    have habs : |τ| = τ := abs_of_nonneg hneg
    rw [habs, ← Complex.norm_conj, map_sum]
    have hcongr : ∑ m ∈ Finset.Icc ⌈Z / 2⌉₊ ⌊5 * Z / 2⌋₊,
          (starRingEnd ℂ) ((bump Z m : ℂ) * (m : ℂ) ^ (-Complex.I * (τ : ℂ))) =
        ∑ m ∈ Finset.Icc ⌈Z / 2⌉₊ ⌊5 * Z / 2⌋₊, (bump Z m : ℂ) * (m : ℂ) ^ (Complex.I * (τ : ℂ)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have := Nat.le_of_ceil_le (Finset.mem_Icc.1 hm).1; linarith
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      rw [map_mul, Complex.conj_ofReal, Complex.cpow_def_of_ne_zero hmC,
        Complex.cpow_def_of_ne_zero hmC, ← Complex.exp_conj, map_mul,
        ← Complex.ofReal_natCast, ← Complex.ofReal_log hm_pos.le, Complex.conj_ofReal]
      congr 2; simp [mul_comm]
    rw [hcongr]
    exact kernel_bound_pos hZ hu

/-- For 1-well-spaced `𝒯` and `t₁ ∈ 𝒯`, `∑_{t₂ ∈ 𝒯.erase t₁} 1 / |t₁ - t₂|^2 ≤ 4`. -/
lemma well_spaced_inv_sq_sum {𝒯 : Finset ℝ}
    (hws : ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|)
    {t₁ : ℝ} (ht₁ : t₁ ∈ 𝒯) :
    ∑ t₂ ∈ 𝒯.erase t₁, (1 : ℝ) / |t₁ - t₂| ^ 2 ≤ 4 := by
  let S_pos := (𝒯.erase t₁).filter (fun t₂ => t₁ < t₂)
  let S_neg := (𝒯.erase t₁).filter (fun t₂ => t₂ < t₁)
  have hdisj : Disjoint S_pos S_neg := Finset.disjoint_filter.2 fun _ _ h1 h2 => by linarith
  have hunion : 𝒯.erase t₁ = S_pos ∪ S_neg := by
    ext t₂; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, S_pos, S_neg]
    constructor
    · intro ⟨hne, ht₂⟩
      rcases lt_or_gt_of_ne hne with h | h
      · right; exact ⟨⟨hne, ht₂⟩, h⟩
      · left; exact ⟨⟨hne, ht₂⟩, h⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hside : ∀ (S : Finset ℝ), S ⊆ 𝒯.erase t₁ →
      ((∀ t₂ ∈ S, t₁ < t₂) ∨ (∀ t₂ ∈ S, t₂ < t₁)) →
      ∑ t₂ ∈ S, (1 : ℝ) / |t₁ - t₂| ^ 2 ≤ 2 := by
    intro S hS hdir
    let N := S.sup (fun t₂ => ⌊|t₁ - t₂|⌋₊)
    have hinj : Set.InjOn (fun t₂ : ℝ => ⌊|t₁ - t₂|⌋₊) (S : Set ℝ) := by
      intro a ha b hb hab
      by_contra hne
      have haT : a ∈ 𝒯 := Finset.mem_of_mem_erase (hS ha)
      have hbT : b ∈ 𝒯 := Finset.mem_of_mem_erase (hS hb)
      have hsep : 1 ≤ |a - b| := hws a haT b hbT hne
      have ha1 : (⌊|t₁ - a|⌋₊ : ℝ) ≤ |t₁ - a| := Nat.floor_le (abs_nonneg _)
      have ha2 : |t₁ - a| < (⌊|t₁ - a|⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hb1 : (⌊|t₁ - b|⌋₊ : ℝ) ≤ |t₁ - b| := Nat.floor_le (abs_nonneg _)
      have hb2 : |t₁ - b| < (⌊|t₁ - b|⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      dsimp only at hab
      have hm : (⌊|t₁ - a|⌋₊ : ℝ) = (⌊|t₁ - b|⌋₊ : ℝ) := by exact_mod_cast hab
      rcases hdir with hgt | hlt
      · have ha' := hgt a ha; have hb' := hgt b hb
        rw [abs_of_neg (by linarith)] at ha1 ha2
        rw [abs_of_neg (by linarith)] at hb1 hb2
        rw [abs_of_neg (by linarith : t₁ - a < 0), abs_of_neg (by linarith : t₁ - b < 0)] at hm
        rcases le_or_gt 0 (a - b) with h | h
        · rw [abs_of_nonneg h] at hsep; linarith
        · rw [abs_of_neg h] at hsep; linarith
      · have ha' := hlt a ha; have hb' := hlt b hb
        rw [abs_of_pos (by linarith)] at ha1 ha2
        rw [abs_of_pos (by linarith)] at hb1 hb2
        rw [abs_of_pos (by linarith : 0 < t₁ - a), abs_of_pos (by linarith : 0 < t₁ - b)] at hm
        rcases le_or_gt 0 (a - b) with h | h
        · rw [abs_of_nonneg h] at hsep; linarith
        · rw [abs_of_neg h] at hsep; linarith
    calc ∑ t₂ ∈ S, (1 : ℝ) / |t₁ - t₂| ^ 2
        ≤ ∑ t₂ ∈ S, (1 : ℝ) / (⌊|t₁ - t₂|⌋₊ : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun t₂ ht₂ => ?_
          have hge1 : 1 ≤ |t₁ - t₂| := hws t₁ ht₁ t₂ (Finset.mem_of_mem_erase (hS ht₂))
            (Finset.ne_of_mem_erase (hS ht₂)).symm
          have hfl1 : (1 : ℝ) ≤ (⌊|t₁ - t₂|⌋₊ : ℝ) := by
            exact_mod_cast (Nat.le_floor_iff (abs_nonneg _)).2 (by exact_mod_cast hge1)
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (pow_le_pow_left₀ (by positivity) (Nat.floor_le (abs_nonneg _)) 2)
      _ = ∑ n ∈ S.image (fun t₂ => ⌊|t₁ - t₂|⌋₊), (1 : ℝ) / (n : ℝ) ^ 2 :=
          (Finset.sum_image (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) hinj).symm
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity)
          rcases Finset.mem_image.1 hn with ⟨t₂, ht₂, rfl⟩
          have hge1 : 1 ≤ |t₁ - t₂| := hws t₁ ht₁ t₂ (Finset.mem_of_mem_erase (hS ht₂))
            (Finset.ne_of_mem_erase (hS ht₂)).symm
          exact Finset.mem_Icc.2 ⟨(Nat.le_floor_iff (abs_nonneg _)).2 (by exact_mod_cast hge1), Finset.le_sup (f := fun t => ⌊|t₁ - t|⌋₊) ht₂⟩
      _ ≤ 2 := inv_sq_sum_le_two N
  rw [hunion, Finset.sum_union hdisj]
  linarith [hside S_pos (Finset.filter_subset _ _) (Or.inl fun _ h => (Finset.mem_filter.1 h).2),
    hside S_neg (Finset.filter_subset _ _) (Or.inr fun _ h => (Finset.mem_filter.1 h).2)]

theorem main_proof : OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  refine ⟨200000, by norm_num, fun Z T hZ hT b hb 𝒯 h𝒯 hws => ?_⟩
  have hZ0 : 0 < Z := by linarith
  have hT0 : 0 < T := by linarith
  set I := Finset.Icc ⌈Z⌉₊ ⌊2 * Z⌋₊
  set J := Finset.Icc ⌈Z / 2⌉₊ ⌊5 * Z / 2⌋₊
  have hIJ : I ⊆ J := fun m hm => by
    have ⟨h1, h2⟩ := Finset.mem_Icc.1 hm
    exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith [Nat.le_of_ceil_le h1]),
      Nat.le_floor (by
        have h2' : (m : ℝ) ≤ (⌊2 * Z⌋₊ : ℝ) := by exact_mod_cast h2
        linarith [Nat.floor_le (by positivity : 0 ≤ 2 * Z)])⟩
  have hJpos : ∀ m ∈ J, 0 < m := fun m hm => by
    have : Z / 2 ≤ (m : ℝ) := Nat.le_of_ceil_le (Finset.mem_Icc.1 hm).1
    exact_mod_cast (by linarith : (0 : ℝ) < (m : ℝ))
  have hw_nn : ∀ m ∈ J, 0 ≤ bump Z m := fun m _ => bump_nonneg Z m
  have hw_ge1 : ∀ m ∈ I, 1 ≤ bump Z m := fun m hm => by
    have ⟨h1, h2⟩ := Finset.mem_Icc.1 hm
    exact bump_ge_one hZ0 (Nat.le_of_ceil_le h1)
      ((by exact_mod_cast h2 : (m : ℝ) ≤ (⌊2 * Z⌋₊ : ℝ)).trans (Nat.floor_le (by positivity)))
  -- Kernel row sum bound
  have hker : ∀ t₁ ∈ 𝒯,
      ∑ t₂ ∈ 𝒯, ‖∑ m ∈ J, (bump Z m : ℂ) * (m : ℂ) ^ (-Complex.I * (t₁ - t₂))‖ ≤
        50000 * Z + 8000 * (𝒯.card : ℝ) * Real.sqrt T := by
    intro t₁ ht₁
    rw [← Finset.add_sum_erase _ _ ht₁]
    -- Diagonal term `t₂ = t₁`
    have hdiag : ‖∑ m ∈ J, (bump Z m : ℂ) * (m : ℂ) ^ (-Complex.I * ((t₁ : ℂ) - (t₁ : ℂ)))‖ ≤ 6 * Z := by
      have hcardJ : (J.card : ℝ) ≤ 3 * Z := by
        rw [Nat.card_Icc]
        have h1 : (⌊5 * Z / 2⌋₊ + 1 - ⌈Z / 2⌉₊ : ℕ) ≤ ⌊5 * Z / 2⌋₊ + 1 - 1 := by
          have : 1 ≤ ⌈Z / 2⌉₊ := Nat.one_le_iff_ne_zero.2 (by
            intro h; have := Nat.le_ceil (Z / 2); rw [h] at this; simp at this; linarith)
          omega
        have h2 : (⌊5 * Z / 2⌋₊ : ℝ) ≤ 5 * Z / 2 := Nat.floor_le (by positivity)
        calc ((⌊5 * Z / 2⌋₊ + 1 - ⌈Z / 2⌉₊ : ℕ) : ℝ)
            ≤ (⌊5 * Z / 2⌋₊ : ℝ) := by exact_mod_cast (by omega : ⌊5 * Z / 2⌋₊ + 1 - ⌈Z / 2⌉₊ ≤ ⌊5 * Z / 2⌋₊)
          _ ≤ 5 * Z / 2 := h2
          _ ≤ 3 * Z := by linarith
      calc ‖∑ m ∈ J, (bump Z m : ℂ) * (m : ℂ) ^ (-Complex.I * ((t₁ : ℂ) - (t₁ : ℂ)))‖
          ≤ ∑ m ∈ J, ‖(bump Z m : ℂ) * (m : ℂ) ^ (-Complex.I * ((t₁ : ℂ) - (t₁ : ℂ)))‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ J, (2 : ℝ) := Finset.sum_le_sum fun m _ => by
            simp only [sub_self, mul_zero, Complex.cpow_zero, mul_one, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (bump_nonneg Z m)]
            exact bump_le_two Z m
        _ = (J.card : ℝ) * 2 := by simp
        _ ≤ (3 * Z) * 2 := by linarith
        _ = 6 * Z := by ring
    -- Off-diagonal terms `t₂ ∈ 𝒯.erase t₁`
    have hoff : ∑ t₂ ∈ 𝒯.erase t₁, ‖∑ m ∈ J, (bump Z m : ℂ) * (m : ℂ) ^ (-Complex.I * ((t₁ : ℂ) - (t₂ : ℂ)))‖ ≤
        47200 * Z + 8000 * (𝒯.card : ℝ) * Real.sqrt T := by
      have hterm : ∀ t₂ ∈ 𝒯.erase t₁,
          ‖∑ m ∈ J, (bump Z m : ℂ) * (m : ℂ) ^ (-Complex.I * ((t₁ : ℂ) - (t₂ : ℂ)))‖ ≤
            11800 * Z * (1 / |t₁ - t₂| ^ 2) + 8000 * Real.sqrt T := by
        intro t₂ ht₂
        have ht₂T : t₂ ∈ 𝒯 := Finset.mem_of_mem_erase ht₂
        have hne : t₁ ≠ t₂ := (Finset.ne_of_mem_erase ht₂).symm
        have hsep : 1 ≤ |t₁ - t₂| := hws t₁ ht₁ t₂ ht₂T hne
        have hle2T : |t₁ - t₂| ≤ 2 * T := by
          have h1 := h𝒯 t₁ ht₁; have h2 := h𝒯 t₂ ht₂T
          rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        have hkb := kernel_bound_abs hZ hsep
        have hcast : ∀ m ∈ J, (m : ℂ) ^ (-Complex.I * ((t₁ : ℂ) - (t₂ : ℂ))) =
            (m : ℂ) ^ (-Complex.I * ((t₁ - t₂ : ℝ) : ℂ)) := fun _ _ => by push_cast; rfl
        rw [Finset.sum_congr rfl fun m hm => by rw [hcast m hm]]
        have hsq2 : 5250 * Real.sqrt |t₁ - t₂| ≤ 8000 * Real.sqrt T := by
          have h1 : Real.sqrt |t₁ - t₂| ≤ Real.sqrt (2 * T) := Real.sqrt_le_sqrt hle2T
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
          have h2 : Real.sqrt 2 ≤ 3 / 2 := by
            rw [Real.sqrt_le_iff]; constructor <;> norm_num
          nlinarith [Real.sqrt_nonneg T]
        calc _ ≤ 11800 * Z / |t₁ - t₂| ^ 2 + 5250 * Real.sqrt |t₁ - t₂| := hkb
          _ = 11800 * Z * (1 / |t₁ - t₂| ^ 2) + 5250 * Real.sqrt |t₁ - t₂| := by ring
          _ ≤ 11800 * Z * (1 / |t₁ - t₂| ^ 2) + 8000 * Real.sqrt T := by linarith
      calc ∑ t₂ ∈ 𝒯.erase t₁, ‖∑ m ∈ J, (bump Z m : ℂ) * (m : ℂ) ^ (-Complex.I * ((t₁ : ℂ) - (t₂ : ℂ)))‖
          ≤ ∑ t₂ ∈ 𝒯.erase t₁, (11800 * Z * (1 / |t₁ - t₂| ^ 2) + 8000 * Real.sqrt T) :=
            Finset.sum_le_sum hterm
        _ = 11800 * Z * (∑ t₂ ∈ 𝒯.erase t₁, (1 : ℝ) / |t₁ - t₂| ^ 2) +
              ((𝒯.erase t₁).card : ℝ) * (8000 * Real.sqrt T) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ ≤ 11800 * Z * 4 + (𝒯.card : ℝ) * (8000 * Real.sqrt T) := by
            have hc : ((𝒯.erase t₁).card : ℝ) ≤ (𝒯.card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.erase_subset t₁ 𝒯)
            nlinarith [well_spaced_inv_sq_sum hws ht₁, Real.sqrt_nonneg T]
        _ = 47200 * Z + 8000 * (𝒯.card : ℝ) * Real.sqrt T := by ring
    linarith
  have hdual := halasz_duality I J hIJ hJpos b (fun m : ℕ => bump Z m) hw_nn hw_ge1 𝒯
    (50000 * Z + 8000 * (𝒯.card : ℝ) * Real.sqrt T) (by positivity) hker
  -- Bound `∑_{m ∈ I} ‖b m‖^2 / m^2 ≤ 2 / Z`
  have hL2 : ∑ m ∈ I, ‖b m‖ ^ 2 / (m : ℝ) ^ 2 ≤ 2 / Z := by
    have hcardI : (I.card : ℝ) ≤ 2 * Z := by
      rw [Nat.card_Icc]
      have h1 : 1 ≤ ⌈Z⌉₊ := Nat.one_le_iff_ne_zero.2 (by
        intro h; have := Nat.le_ceil Z; rw [h] at this; simp at this; linarith)
      have h2 : (⌊2 * Z⌋₊ : ℝ) ≤ 2 * Z := Nat.floor_le (by positivity)
      calc ((⌊2 * Z⌋₊ + 1 - ⌈Z⌉₊ : ℕ) : ℝ)
          ≤ (⌊2 * Z⌋₊ : ℝ) := by exact_mod_cast (by omega : ⌊2 * Z⌋₊ + 1 - ⌈Z⌉₊ ≤ ⌊2 * Z⌋₊)
        _ ≤ 2 * Z := h2
    calc ∑ m ∈ I, ‖b m‖ ^ 2 / (m : ℝ) ^ 2
        ≤ ∑ _m ∈ I, (1 / Z ^ 2 : ℝ) := Finset.sum_le_sum fun m hm => by
          have hmZ : Z ≤ (m : ℝ) := Nat.le_of_ceil_le (Finset.mem_Icc.1 hm).1
          have hb2 : ‖b m‖ ^ 2 ≤ 1 := by
            have := hb m; nlinarith [norm_nonneg (b m)]
          exact div_le_div₀ (by norm_num) hb2 (sq_pos_of_pos hZ0)
            (pow_le_pow_left₀ hZ0.le hmZ 2)
      _ = (I.card : ℝ) * (1 / Z ^ 2) := by simp
      _ ≤ (2 * Z) * (1 / Z ^ 2) := mul_le_mul_of_nonneg_right hcardI (by positivity)
      _ = 2 / Z := by field_simp [hZ0.ne']
  -- Combine with `log(2 T) ≥ 1/2`
  have hlog2T : (1 / 2 : ℝ) ≤ Real.log (2 * T) := by
    have h1 : Real.log 2 ≤ Real.log (2 * T) := Real.log_le_log (by norm_num) (by linarith)
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith
  calc ∑ t ∈ 𝒯, ‖∑ m ∈ I, b m * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2
      ≤ (50000 * Z + 8000 * (𝒯.card : ℝ) * Real.sqrt T) * (2 / Z) :=
        hdual.trans (mul_le_mul_of_nonneg_left hL2 (by positivity))
    _ = 100000 + 16000 * ((𝒯.card : ℝ) * Real.sqrt T / Z) := by field_simp [hZ0.ne']; ring
    _ ≤ 100000 + 32000 * ((𝒯.card : ℝ) * Real.sqrt T * Real.log (2 * T) / Z) := by
        have hpos : 0 ≤ (𝒯.card : ℝ) * Real.sqrt T / Z := by positivity
        have hmul : (𝒯.card : ℝ) * Real.sqrt T / Z ≤ 2 * ((𝒯.card : ℝ) * Real.sqrt T * Real.log (2 * T) / Z) := by
          have h1 : (𝒯.card : ℝ) * Real.sqrt T * (1 / 2) / Z ≤ (𝒯.card : ℝ) * Real.sqrt T * Real.log (2 * T) / Z := by
            gcongr
          have h2 : (𝒯.card : ℝ) * Real.sqrt T * (1 / 2) / Z = (1 / 2) * ((𝒯.card : ℝ) * Real.sqrt T / Z) := by ring
          linarith
        linarith
    _ ≤ 200000 * (1 + (𝒯.card : ℝ) * Real.sqrt T * Real.log (2 * T) / Z) := by
        have hpos : 0 ≤ (𝒯.card : ℝ) * Real.sqrt T * Real.log (2 * T) / Z := by positivity
        linarith

end HalaszMont

theorem OMA.solution : OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 :=
  HalaszMont.main_proof
