import OMAStatements.S_arxiv_2208_11465
import Mathlib

/-!
# Proof of arxiv-2208.11465: Continuity and structure of the fractional conductivity bilinear form

Direct proof using elementary properties of the Gamma function, `Matrix.IsHermitian`,
`EuclideanSpace` inner products, Cauchy-Schwarz via quadratic discriminant, `MemLp`
integrability bounds, a.e.-Fubini on the product measure, and non-compactness of `ℝ^n`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace OMA.S_arxiv_2208_11465

private lemma dotProduct_eq_inner_euc {n : ℕ} (x y : Euc n) :
    dotProduct x.ofLp y.ofLp = inner ℝ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

private lemma dotProduct_self_eq_norm_sq {n : ℕ} (x : Euc n) :
    dotProduct x.ofLp x.ofLp = ‖x‖ ^ 2 := by
  rw [dotProduct_eq_inner_euc, real_inner_self_eq_norm_sq]

private lemma abs_dotProduct_le_norm_mul {n : ℕ} (x y : Euc n) :
    |dotProduct x.ofLp y.ofLp| ≤ ‖x‖ * ‖y‖ := by
  rw [dotProduct_eq_inner_euc]
  exact abs_real_inner_le_norm x y

private lemma cNS_pos {n : ℕ} (hn : 0 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < cNS n s := by
  unfold cNS
  have hGamma_num : 0 < Real.Gamma ((n : ℝ) / 2 + s) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hGamma_ne : Real.Gamma (-s) ≠ 0 := by
    apply Real.Gamma_ne_zero
    intro m hm
    have hsm : s = (m : ℝ) := by linarith
    cases m with
    | zero => simp at hsm; linarith
    | succ k =>
      have hk : (1 : ℝ) ≤ (k.succ : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith
  have hGamma_den : 0 < |Real.Gamma (-s)| := abs_pos.mpr hGamma_ne
  have h4 : 0 < (4 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have hpi : 0 < Real.pi ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  positivity

private lemma condMatrix_isHermitian_and_psd {n : ℕ} (γ : Euc n → ℝ) (p : Euc n × Euc n) :
    (condMatrix n γ p).IsHermitian ∧
      ∀ w : Euc n, 0 ≤ dotProduct ((condMatrix n γ p).mulVec w.ofLp) w.ofLp := by
  constructor
  · simp [condMatrix, Matrix.IsHermitian]
  · intro w
    have hmul : (condMatrix n γ p).mulVec w.ofLp =
        (Real.sqrt (γ p.1) * Real.sqrt (γ p.2)) • w.ofLp := by
      simp [condMatrix, Matrix.smul_mulVec]
    rw [hmul, smul_dotProduct, dotProduct_self_eq_norm_sq, smul_eq_mul]
    positivity

private lemma condIntegrand_eq_mul_dot {n : ℕ} (s : ℝ) (γ : Euc n → ℝ) (u v : Euc n → ℝ)
    (p : Euc n × Euc n) :
    condIntegrand n s γ u v p =
      (Real.sqrt (γ p.1) * Real.sqrt (γ p.2)) *
        dotProduct (fracGrad n s u p).ofLp (fracGrad n s v p).ofLp := by
  unfold condIntegrand condMatrix
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]

private lemma condIntegrand_eq_energy {n : ℕ} (hn : 0 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (γ u v : Euc n → ℝ) (p : Euc n × Euc n) :
    condIntegrand n s γ u v p =
      (cNS n s / 2) *
        ((Real.sqrt (γ p.1) * Real.sqrt (γ p.2) / ‖p.1 - p.2‖ ^ ((n : ℝ) + 2 * s)) *
          ((u p.1 - u p.2) * (v p.1 - v p.2))) := by
  rw [condIntegrand_eq_mul_dot]
  by_cases h : p.1 = p.2
  · simp [fracGrad, h]
  · have hr : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hc : 0 ≤ cNS n s / 2 := (div_pos (cNS_pos hn hs0 hs1) two_pos).le
    have hdot : dotProduct (fracGrad n s u p).ofLp (fracGrad n s v p).ofLp =
        (cNS n s / 2) *
          (((u p.1 - u p.2) * (v p.1 - v p.2)) / ‖p.1 - p.2‖ ^ ((n : ℝ) + 2 * s)) := by
      unfold fracGrad
      simp only [WithLp.ofLp_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_self_eq_norm_sq]
      have hsq : Real.sqrt (cNS n s / 2) * Real.sqrt (cNS n s / 2) = cNS n s / 2 :=
        Real.mul_self_sqrt hc
      have hpow : ‖p.1 - p.2‖ ^ ((n : ℝ) / 2 + s + 1) * ‖p.1 - p.2‖ ^ ((n : ℝ) / 2 + s + 1) =
          ‖p.1 - p.2‖ ^ ((n : ℝ) + 2 * s) * ‖p.1 - p.2‖ ^ 2 := by
        rw [← Real.rpow_add hr, ← Real.rpow_two, ← Real.rpow_add hr]
        congr 1
        ring
      have hp1 : ‖p.1 - p.2‖ ^ ((n : ℝ) / 2 + s + 1) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      have hp2 : ‖p.1 - p.2‖ ^ ((n : ℝ) + 2 * s) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      have hr2 : ‖p.1 - p.2‖ ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
      calc
        Real.sqrt (cNS n s / 2) *
            ((v p.1 - v p.2) / ‖p.1 - p.2‖ ^ ((n : ℝ) / 2 + s + 1) *
              (Real.sqrt (cNS n s / 2) *
                ((u p.1 - u p.2) / ‖p.1 - p.2‖ ^ ((n : ℝ) / 2 + s + 1) * ‖p.1 - p.2‖ ^ 2)))
            = (Real.sqrt (cNS n s / 2) * Real.sqrt (cNS n s / 2)) *
                ((u p.1 - u p.2) * (v p.1 - v p.2) * ‖p.1 - p.2‖ ^ 2) /
                (‖p.1 - p.2‖ ^ ((n : ℝ) / 2 + s + 1) * ‖p.1 - p.2‖ ^ ((n : ℝ) / 2 + s + 1)) := by
              ring
        _ = (cNS n s / 2) * ((u p.1 - u p.2) * (v p.1 - v p.2) * ‖p.1 - p.2‖ ^ 2) /
              (‖p.1 - p.2‖ ^ ((n : ℝ) + 2 * s) * ‖p.1 - p.2‖ ^ 2) := by
              rw [hsq, hpow]
        _ = (cNS n s / 2) *
              (((u p.1 - u p.2) * (v p.1 - v p.2)) / ‖p.1 - p.2‖ ^ ((n : ℝ) + 2 * s)) := by
              field_simp [hp2, hr2]
    rw [hdot]
    ring

private lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  set A := ∫ x, f x ^ 2 ∂μ
  set B := ∫ x, g x ^ 2 ∂μ
  set C := ∫ x, f x * g x ∂μ
  have hA_int : Integrable (fun x => f x ^ 2) μ := hf.integrable_sq
  have hB_int : Integrable (fun x => g x ^ 2) μ := hg.integrable_sq
  have hC_int : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun x => sq_nonneg _
  have hC0 : 0 ≤ C := integral_nonneg fun x => mul_nonneg (hf0 x) (hg0 x)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    intro t
    have h0 : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have h1 : (fun x => (t * f x - g x) ^ 2) =
        fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x) + g x ^ 2 := by
      ext x; ring
    have hsub_int : Integrable (fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) μ :=
      (hA_int.const_mul (t ^ 2)).sub (hC_int.const_mul (2 * t))
    rw [h1, integral_add hsub_int hB_int,
      integral_sub (hA_int.const_mul (t ^ 2)) (hC_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at h0
    exact h0
  have hCS : C ^ 2 ≤ A * B := by
    by_cases hA : A = 0
    · have hCeq : C = 0 := by
        by_contra hCne
        have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hCne)
        have := hquad ((B + 1) / (2 * C))
        rw [hA] at this
        have hsimp : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hCpos.ne']
        linarith
      simp [hA, hCeq]
    · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
      have := hquad (C / A)
      have hcalc : (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A := by
        field_simp [hApos.ne']; ring
      rw [hcalc] at this
      have := (div_nonneg_iff.mp this).resolve_right (fun ⟨_, h⟩ => by linarith)
      linarith
  calc
    C = Real.sqrt (C ^ 2) := (Real.sqrt_sq hC0).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hCS
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA0 B

private lemma fracGrad_add {n : ℕ} (s : ℝ) (u₁ u₂ : Euc n → ℝ) (p : Euc n × Euc n) :
    fracGrad n s (u₁ + u₂) p = fracGrad n s u₁ p + fracGrad n s u₂ p := by
  unfold fracGrad
  have h : (u₁ + u₂) p.1 - (u₁ + u₂) p.2 = (u₁ p.1 - u₁ p.2) + (u₂ p.1 - u₂ p.2) := by
    simp only [Pi.add_apply]; ring
  rw [h, add_div, add_smul, smul_add]

private lemma fracGrad_sub {n : ℕ} (s : ℝ) (u₁ u₂ : Euc n → ℝ) (p : Euc n × Euc n) :
    fracGrad n s (u₁ - u₂) p = fracGrad n s u₁ p - fracGrad n s u₂ p := by
  unfold fracGrad
  have h : (u₁ - u₂) p.1 - (u₁ - u₂) p.2 = (u₁ p.1 - u₁ p.2) - (u₂ p.1 - u₂ p.2) := by
    simp only [Pi.sub_apply]; ring
  rw [h, sub_div, sub_smul, smul_sub]

private lemma fracGrad_smul {n : ℕ} (s c : ℝ) (u : Euc n → ℝ) (p : Euc n × Euc n) :
    fracGrad n s (c • u) p = c • fracGrad n s u p := by
  unfold fracGrad
  have h : (c • u) p.1 - (c • u) p.2 = c * (u p.1 - u p.2) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [h, mul_div_assoc, mul_smul, smul_comm]

private lemma inHs_sub {n : ℕ} {s : ℝ} {u v : Euc n → ℝ} (hu : InHs n s u) (hv : InHs n s v) :
    InHs n s (u - v) := by
  constructor
  · exact hu.1.sub hv.1
  · have h : fracGrad n s (u - v) = fracGrad n s u - fracGrad n s v :=
      funext fun p => fracGrad_sub s u v p
    rw [h]
    exact hu.2.sub hv.2

private lemma sqrt_mul_ae_le {n : ℕ} {γ : Euc n → ℝ}
    (hγ_mem : MemLp γ ⊤ (volume : Measure (Euc n))) (hγ_nn : 0 ≤ᵐ[volume] γ) :
    ∀ᵐ p : Euc n × Euc n ∂(volume.prod volume),
      Real.sqrt (γ p.1) * Real.sqrt (γ p.2) ≤
        (eLpNorm γ ⊤ (volume : Measure (Euc n))).toReal := by
  set M := (eLpNorm γ ⊤ (volume : Measure (Euc n))).toReal
  have hlt : eLpNorm γ ⊤ (volume : Measure (Euc n)) < ⊤ := hγ_mem.eLpNorm_lt_top
  have hγ_le : ∀ᵐ x : Euc n ∂volume, γ x ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := γ) (μ := volume), hγ_nn] with x hx hnn
    rw [← eLpNorm_exponent_top] at hx
    have h1 : ‖γ x‖ₑ.toReal ≤ M := ENNReal.toReal_mono hlt.ne hx
    have h2 : ‖γ x‖ₑ.toReal = |γ x| := by
      simp [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
    rw [h2, abs_of_nonneg hnn] at h1
    exact h1
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hγ_le,
    Measure.quasiMeasurePreserving_snd.ae hγ_le] with p h1 h2
  calc
    Real.sqrt (γ p.1) * Real.sqrt (γ p.2) ≤ Real.sqrt M * Real.sqrt M :=
      mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
    _ = M := Real.mul_self_sqrt hM0

private lemma condIntegrand_integrable {n : ℕ} {s : ℝ} {γ u v : Euc n → ℝ}
    (hγ_mem : MemLp γ ⊤ (volume : Measure (Euc n))) (hγ_nn : 0 ≤ᵐ[volume] γ)
    (hu : InHs n s u) (hv : InHs n s v) :
    Integrable (condIntegrand n s γ u v) (volume.prod volume) := by
  set M := (eLpNorm γ ⊤ (volume : Measure (Euc n))).toReal
  have hγ_aesm : AEStronglyMeasurable γ volume := hγ_mem.aestronglyMeasurable
  have hsqrt_aesm : AEStronglyMeasurable
      (fun p : Euc n × Euc n => Real.sqrt (γ p.1) * Real.sqrt (γ p.2)) (volume.prod volume) :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      (hγ_aesm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).mul
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      (hγ_aesm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  have hdot_aesm : AEStronglyMeasurable
      (fun p : Euc n × Euc n => dotProduct (fracGrad n s u p).ofLp (fracGrad n s v p).ofLp)
      (volume.prod volume) := by
    have : (fun p : Euc n × Euc n => dotProduct (fracGrad n s u p).ofLp (fracGrad n s v p).ofLp) =
        fun p => inner ℝ (fracGrad n s u p) (fracGrad n s v p) := by
      ext p; exact dotProduct_eq_inner_euc _ _
    rw [this]
    exact hu.2.aestronglyMeasurable.inner hv.2.aestronglyMeasurable
  have hci_aesm : AEStronglyMeasurable (condIntegrand n s γ u v) (volume.prod volume) := by
    have : condIntegrand n s γ u v = fun p => (Real.sqrt (γ p.1) * Real.sqrt (γ p.2)) *
        dotProduct (fracGrad n s u p).ofLp (fracGrad n s v p).ofLp := by
      ext p; exact condIntegrand_eq_mul_dot s γ u v p
    rw [this]
    exact hsqrt_aesm.mul hdot_aesm
  have hdom_int : Integrable
      (fun p : Euc n × Euc n => M * (‖fracGrad n s u p‖ * ‖fracGrad n s v p‖))
      (volume.prod volume) :=
    (hu.2.norm.integrable_mul hv.2.norm).const_mul M
  refine hdom_int.mono' hci_aesm ?_
  filter_upwards [sqrt_mul_ae_le hγ_mem hγ_nn] with p hp
  rw [condIntegrand_eq_mul_dot, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact mul_le_mul hp (abs_dotProduct_le_norm_mul _ _) (abs_nonneg _) ENNReal.toReal_nonneg

private lemma condForm_symm {n : ℕ} (s : ℝ) (γ u v : Euc n → ℝ) :
    condForm n s γ u v = condForm n s γ v u := by
  unfold condForm
  congr 1; ext p
  rw [condIntegrand_eq_mul_dot, condIntegrand_eq_mul_dot, dotProduct_comm]

private lemma condForm_add_left {n : ℕ} {s : ℝ} {γ u₁ u₂ v : Euc n → ℝ}
    (hγ_mem : MemLp γ ⊤ (volume : Measure (Euc n))) (hγ_nn : 0 ≤ᵐ[volume] γ)
    (hu₁ : InHs n s u₁) (hu₂ : InHs n s u₂) (hv : InHs n s v) :
    condForm n s γ (u₁ + u₂) v = condForm n s γ u₁ v + condForm n s γ u₂ v := by
  unfold condForm
  have hpt : condIntegrand n s γ (u₁ + u₂) v =
      fun p => condIntegrand n s γ u₁ v p + condIntegrand n s γ u₂ v p := by
    ext p
    simp only [condIntegrand_eq_mul_dot, fracGrad_add, WithLp.ofLp_add, add_dotProduct, mul_add]
  rw [hpt]
  exact integral_add (condIntegrand_integrable hγ_mem hγ_nn hu₁ hv)
    (condIntegrand_integrable hγ_mem hγ_nn hu₂ hv)

private lemma condForm_add_right {n : ℕ} {s : ℝ} {γ u v₁ v₂ : Euc n → ℝ}
    (hγ_mem : MemLp γ ⊤ (volume : Measure (Euc n))) (hγ_nn : 0 ≤ᵐ[volume] γ)
    (hu : InHs n s u) (hv₁ : InHs n s v₁) (hv₂ : InHs n s v₂) :
    condForm n s γ u (v₁ + v₂) = condForm n s γ u v₁ + condForm n s γ u v₂ := by
  rw [condForm_symm, condForm_add_left hγ_mem hγ_nn hv₁ hv₂ hu, condForm_symm s γ v₁ u,
    condForm_symm s γ v₂ u]

private lemma condForm_smul_left {n : ℕ} (s c : ℝ) (γ u v : Euc n → ℝ) :
    condForm n s γ (c • u) v = c * condForm n s γ u v := by
  unfold condForm
  have hpt : condIntegrand n s γ (c • u) v = fun p => c * condIntegrand n s γ u v p := by
    ext p
    simp only [condIntegrand_eq_mul_dot, fracGrad_smul, WithLp.ofLp_smul, smul_dotProduct,
      smul_eq_mul]
    ring
  rw [hpt, integral_const_mul]

private lemma condForm_smul_right {n : ℕ} (s c : ℝ) (γ u v : Euc n → ℝ) :
    condForm n s γ u (c • v) = c * condForm n s γ u v := by
  rw [condForm_symm, condForm_smul_left, condForm_symm]

private lemma condForm_congr_ae {n : ℕ} (s : ℝ) (γ : Euc n → ℝ) {u u' v v' : Euc n → ℝ}
    (hu : u =ᵐ[volume] u') (hv : v =ᵐ[volume] v') :
    condForm n s γ u v = condForm n s γ u' v' := by
  unfold condForm
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu,
    Measure.quasiMeasurePreserving_snd.ae hu,
    Measure.quasiMeasurePreserving_fst.ae hv,
    Measure.quasiMeasurePreserving_snd.ae hv] with p hu1 hu2 hv1 hv2
  simp [condIntegrand_eq_mul_dot, fracGrad, hu1, hu2, hv1, hv2]

private lemma condForm_abs_le_grad {n : ℕ} {s : ℝ} {γ u v : Euc n → ℝ}
    (hγ_mem : MemLp γ ⊤ (volume : Measure (Euc n))) (hγ_nn : 0 ≤ᵐ[volume] γ)
    (hu : InHs n s u) (hv : InHs n s v) :
    |condForm n s γ u v| ≤
      (eLpNorm γ ⊤ (volume : Measure (Euc n))).toReal *
        gradL2Norm n s u * gradL2Norm n s v := by
  set M := (eLpNorm γ ⊤ (volume : Measure (Euc n))).toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hint := condIntegrand_integrable hγ_mem hγ_nn hu hv
  have hdom_int : Integrable
      (fun p : Euc n × Euc n => M * (‖fracGrad n s u p‖ * ‖fracGrad n s v p‖))
      (volume.prod volume) :=
    (hu.2.norm.integrable_mul hv.2.norm).const_mul M
  have hbd : ∀ᵐ p : Euc n × Euc n ∂(volume.prod volume),
      |condIntegrand n s γ u v p| ≤ M * (‖fracGrad n s u p‖ * ‖fracGrad n s v p‖) := by
    filter_upwards [sqrt_mul_ae_le hγ_mem hγ_nn] with p hp
    rw [condIntegrand_eq_mul_dot, abs_mul,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact mul_le_mul hp (abs_dotProduct_le_norm_mul _ _) (abs_nonneg _) hM0
  calc
    |condForm n s γ u v|
        ≤ ∫ p, |condIntegrand n s γ u v p| ∂(volume.prod volume) :=
          abs_integral_le_integral_abs
    _ ≤ ∫ p, M * (‖fracGrad n s u p‖ * ‖fracGrad n s v p‖) ∂(volume.prod volume) :=
          integral_mono_ae hint.abs hdom_int hbd
    _ = M * ∫ p, ‖fracGrad n s u p‖ * ‖fracGrad n s v p‖ ∂(volume.prod volume) :=
          integral_const_mul _ _
    _ ≤ M * (gradL2Norm n s u * gradL2Norm n s v) :=
          mul_le_mul_of_nonneg_left
            (integral_mul_le_sqrt_mul_sqrt hu.2.norm hv.2.norm
              (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)) hM0
    _ = M * gradL2Norm n s u * gradL2Norm n s v := by ring

private lemma gradL2Norm_le_hsNorm {n : ℕ} (s : ℝ) (u : Euc n → ℝ) :
    gradL2Norm n s u ≤ hsNorm n s u :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_left (integral_nonneg fun x => sq_nonneg (u x)))

private lemma ae_ne_prod_euc {n : ℕ} (hn : 0 < n) :
    ∀ᵐ p : Euc n × Euc n ∂((volume : Measure (Euc n)).prod (volume : Measure (Euc n))),
      p.1 ≠ p.2 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hmeas : MeasurableSet {p : Euc n × Euc n | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [ae_iff]
  change (volume.prod volume) {p : Euc n × Euc n | ¬ p.1 ≠ p.2} = 0
  simp only [not_not]
  rw [Measure.prod_apply hmeas]
  simp

private lemma eq_zero_ae_of_condForm_eq_zero {n : ℕ} (hn : 0 < n) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {γ u : Euc n → ℝ}
    (hγ_mem : MemLp γ ⊤ (volume : Measure (Euc n))) (hγ_nn : 0 ≤ᵐ[volume] γ)
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hγ_lb : (fun _ : Euc n => γ₀) ≤ᵐ[volume] γ)
    (hu : InHs n s u) (hzero : condForm n s γ u u = 0) :
    u =ᵐ[volume] 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hsqrt_lb : ∀ᵐ p : Euc n × Euc n ∂(volume.prod volume),
      γ₀ ≤ Real.sqrt (γ p.1) * Real.sqrt (γ p.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hγ_lb,
      Measure.quasiMeasurePreserving_snd.ae hγ_lb] with p h1 h2
    calc
      γ₀ = Real.sqrt γ₀ * Real.sqrt γ₀ := (Real.mul_self_sqrt hγ₀.le).symm
      _ ≤ Real.sqrt (γ p.1) * Real.sqrt (γ p.2) :=
        mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
  have hcoerc_pt : ∀ᵐ p : Euc n × Euc n ∂(volume.prod volume),
      γ₀ * ‖fracGrad n s u p‖ ^ 2 ≤ condIntegrand n s γ u u p := by
    filter_upwards [hsqrt_lb] with p hp
    rw [condIntegrand_eq_mul_dot, dotProduct_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
  have hint_sq : Integrable (fun p : Euc n × Euc n => ‖fracGrad n s u p‖ ^ 2)
      (volume.prod volume) := hu.2.norm.integrable_sq
  have hle : γ₀ * ∫ p, ‖fracGrad n s u p‖ ^ 2 ∂(volume.prod volume) ≤ condForm n s γ u u := by
    calc
      γ₀ * ∫ p, ‖fracGrad n s u p‖ ^ 2 ∂(volume.prod volume)
          = ∫ p, γ₀ * ‖fracGrad n s u p‖ ^ 2 ∂(volume.prod volume) := (integral_const_mul _ _).symm
      _ ≤ condForm n s γ u u :=
          integral_mono_ae (hint_sq.const_mul γ₀)
            (condIntegrand_integrable hγ_mem hγ_nn hu hu) hcoerc_pt
  have hint_zero : ∫ p, ‖fracGrad n s u p‖ ^ 2 ∂(volume.prod volume) = 0 := by
    have h0 : 0 ≤ ∫ p, ‖fracGrad n s u p‖ ^ 2 ∂(volume.prod volume) :=
      integral_nonneg fun _ => sq_nonneg _
    nlinarith
  have hfg_zero : ∀ᵐ p : Euc n × Euc n ∂(volume.prod volume), fracGrad n s u p = 0 := by
    have h := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _) hint_sq).mp hint_zero
    filter_upwards [h] with p hp
    have : ‖fracGrad n s u p‖ = 0 := by simpa using hp
    exact norm_eq_zero.mp this
  set u' : Euc n → ℝ := hu.1.aestronglyMeasurable.mk u
  have hu'_ae : u =ᵐ[volume] u' := hu.1.aestronglyMeasurable.ae_eq_mk
  have hu'_sm : StronglyMeasurable u' := hu.1.aestronglyMeasurable.stronglyMeasurable_mk
  have hconst_prod : ∀ᵐ p : Euc n × Euc n ∂(volume.prod volume), u' p.1 = u' p.2 := by
    have hc : 0 < Real.sqrt (cNS n s / 2) :=
      Real.sqrt_pos.mpr (div_pos (cNS_pos hn hs0 hs1) two_pos)
    filter_upwards [hfg_zero, ae_ne_prod_euc hn,
      Measure.quasiMeasurePreserving_fst.ae hu'_ae,
      Measure.quasiMeasurePreserving_snd.ae hu'_ae] with p hfg hne hu1 hu2
    unfold fracGrad at hfg
    rw [smul_smul] at hfg
    have hsub_ne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hne
    have hsc : Real.sqrt (cNS n s / 2) *
        ((u p.1 - u p.2) / ‖p.1 - p.2‖ ^ ((n : ℝ) / 2 + s + 1)) = 0 :=
      (smul_eq_zero.mp hfg).resolve_right hsub_ne
    have hdiv : (u p.1 - u p.2) / ‖p.1 - p.2‖ ^ ((n : ℝ) / 2 + s + 1) = 0 :=
      (mul_eq_zero.mp hsc).resolve_left hc.ne'
    have hrp : ‖p.1 - p.2‖ ^ ((n : ℝ) / 2 + s + 1) ≠ 0 :=
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hsub_ne) _).ne'
    have heq : u p.1 = u p.2 := sub_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right hrp)
    rw [← hu1, ← hu2]
    exact heq
  have hmeas_eq : MeasurableSet {p : Euc n × Euc n | u' p.1 = u' p.2} :=
    measurableSet_eq_fun (hu'_sm.measurable.comp measurable_fst)
      (hu'_sm.measurable.comp measurable_snd)
  have hiter : ∀ᵐ x : Euc n ∂volume, ∀ᵐ y : Euc n ∂volume, u' x = u' y :=
    (Measure.ae_prod_iff_ae_ae hmeas_eq).mp hconst_prod
  obtain ⟨x₀, hx₀⟩ := hiter.exists
  have hmem_u' : MemLp u' 2 (volume : Measure (Euc n)) := hu.1.ae_eq hu'_ae
  have hc0 : u' x₀ = 0 := by
    by_contra hne
    have hlt : eLpNorm u' 2 (volume : Measure (Euc n)) < ⊤ := hmem_u'.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hlt
    have hpos : (0 : ℝ≥0∞) < ‖u' x₀‖ₑ ^ (2 : ℝ) := by
      exact ENNReal.rpow_pos (enorm_pos.mpr hne) (by norm_num)
    have hlint_eq : ∫⁻ y : Euc n, ‖u' y‖ₑ ^ (2 : ℝ) ∂volume =
        ‖u' x₀‖ₑ ^ (2 : ℝ) * (volume : Measure (Euc n)) Set.univ := by
      have hae : (fun y : Euc n => ‖u' y‖ₑ ^ (2 : ℝ)) =ᵐ[volume] fun _ => ‖u' x₀‖ₑ ^ (2 : ℝ) := by
        filter_upwards [hx₀] with y hy
        rw [← hy]
      rw [lintegral_congr_ae hae, lintegral_const]
    have huniv : (volume : Measure (Euc n)) Set.univ = ⊤ :=
      measure_univ_of_isAddLeftInvariant volume
    rw [show ((2 : ℝ≥0∞).toReal) = (2 : ℝ) by norm_num, hlint_eq, huniv,
      ENNReal.mul_top hpos.ne',
      ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hlt
    exact lt_irrefl ⊤ hlt
  filter_upwards [hu'_ae, hx₀] with y hy1 hy2
  change u y = 0
  rw [hy1, ← hy2, hc0]

end OMA.S_arxiv_2208_11465

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_11465.main := by
  intro n hn s hs0 hs1 γ hγ_mem hγ_nn
  open OMA.S_arxiv_2208_11465 in
  refine ⟨cNS_pos hn hs0 hs1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- condMatrix Hermitian & PSD
    exact fun p => condMatrix_isHermitian_and_psd γ p
  · -- Main bilinear form properties for u, v ∈ H^s
    intro u v hu hv
    have hint := condIntegrand_integrable hγ_mem hγ_nn hu hv
    have hbound_grad := condForm_abs_le_grad hγ_mem hγ_nn hu hv
    have hM0 : 0 ≤ (eLpNorm γ ⊤ (volume : Measure (Euc n))).toReal := ENNReal.toReal_nonneg
    refine ⟨hint, ?_, condForm_symm s γ u v, gradL2Norm_le_hsNorm s u, hbound_grad, ?_, ?_⟩
    · -- Equality with nonlocal energy formula
      unfold condForm
      rw [← integral_const_mul]
      congr 1; ext p
      exact condIntegrand_eq_energy hn hs0 hs1 γ u v p
    · -- H^s operator-norm bound
      calc
        |condForm n s γ u v|
            ≤ (eLpNorm γ ⊤ (volume : Measure (Euc n))).toReal *
                gradL2Norm n s u * gradL2Norm n s v := hbound_grad
        _ ≤ (eLpNorm γ ⊤ (volume : Measure (Euc n))).toReal *
              hsNorm n s u * hsNorm n s v := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left (gradL2Norm_le_hsNorm s u) hM0
            · exact gradL2Norm_le_hsNorm s v
            · exact Real.sqrt_nonneg _
            · exact mul_nonneg hM0 (Real.sqrt_nonneg _)
    · -- Positive semidefiniteness
      exact integral_nonneg fun p => (condMatrix_isHermitian_and_psd γ p).2 (fracGrad n s u p)
  · -- Additivity in first argument
    intro u₁ u₂ v hu₁ hu₂ hv
    exact condForm_add_left hγ_mem hγ_nn hu₁ hu₂ hv
  · -- Additivity in second argument
    intro u v₁ v₂ hu hv₁ hv₂
    exact condForm_add_right hγ_mem hγ_nn hu hv₁ hv₂
  · -- Scalar multiplication
    intro c u v
    exact ⟨condForm_smul_left s c γ u v, condForm_smul_right s c γ u v⟩
  · -- a.e.-congruence
    intro u u' v v' hu hv
    exact condForm_congr_ae s γ hu hv
  · -- Joint ε-δ continuity in hsNorm
    intro u v hu hv ε hε
    set M := (eLpNorm γ ⊤ (volume : Measure (Euc n))).toReal
    have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
    set S := hsNorm n s u + hsNorm n s v + 1
    have hS0 : 0 < S := by
      have : 0 ≤ hsNorm n s u := Real.sqrt_nonneg _
      have : 0 ≤ hsNorm n s v := Real.sqrt_nonneg _
      linarith
    set δ := min 1 (ε / ((M + 1) * S))
    have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (mul_pos (by linarith) hS0))
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδe : δ ≤ ε / ((M + 1) * S) := min_le_right _ _
    refine ⟨δ, hδ0, fun u' v' hu' hv' hdu hdv => ?_⟩
    have hdu_hs : InHs n s (u' - u) := inHs_sub hu' hu
    have hdv_hs : InHs n s (v' - v) := inHs_sub hv' hv
    have hdiff : condForm n s γ u' v' - condForm n s γ u v =
        condForm n s γ (u' - u) (v' - v) + condForm n s γ (u' - u) v +
          condForm n s γ u (v' - v) := by
      have hu'_eq : u' = (u' - u) + u := by ext x; simp
      have hv'_eq : v' = (v' - v) + v := by ext x; simp
      conv_lhs => rw [hu'_eq, hv'_eq]
      rw [condForm_add_left hγ_mem hγ_nn hdu_hs hu (by rwa [← hv'_eq]),
        condForm_add_right hγ_mem hγ_nn hdu_hs hdv_hs hv,
        condForm_add_right hγ_mem hγ_nn hu hdv_hs hv]
      ring
    have hhs_bd : ∀ a b : Euc n → ℝ, InHs n s a → InHs n s b →
        |condForm n s γ a b| ≤ M * hsNorm n s a * hsNorm n s b := fun a b ha hb => by
      calc
        |condForm n s γ a b| ≤ M * gradL2Norm n s a * gradL2Norm n s b :=
          condForm_abs_le_grad hγ_mem hγ_nn ha hb
        _ ≤ M * hsNorm n s a * hsNorm n s b := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (gradL2Norm_le_hsNorm s a) hM0
          · exact gradL2Norm_le_hsNorm s b
          · exact Real.sqrt_nonneg _
          · exact mul_nonneg hM0 (Real.sqrt_nonneg _)
    have hnu0 : 0 ≤ hsNorm n s (u' - u) := Real.sqrt_nonneg _
    have hnv0 : 0 ≤ hsNorm n s (v' - v) := Real.sqrt_nonneg _
    have hu0 : 0 ≤ hsNorm n s u := Real.sqrt_nonneg _
    have hv0 : 0 ≤ hsNorm n s v := Real.sqrt_nonneg _
    have h1 := hhs_bd (u' - u) (v' - v) hdu_hs hdv_hs
    have h2 := hhs_bd (u' - u) v hdu_hs hv
    have h3 := hhs_bd u (v' - v) hu hdv_hs
    calc
      |condForm n s γ u' v' - condForm n s γ u v|
          = |condForm n s γ (u' - u) (v' - v) + condForm n s γ (u' - u) v +
              condForm n s γ u (v' - v)| := by rw [hdiff]
      _ ≤ |condForm n s γ (u' - u) (v' - v) + condForm n s γ (u' - u) v| +
            |condForm n s γ u (v' - v)| := abs_add_le _ _
      _ ≤ |condForm n s γ (u' - u) (v' - v)| + |condForm n s γ (u' - u) v| +
            |condForm n s γ u (v' - v)| := by linarith [abs_add_le (condForm n s γ (u' - u) (v' - v)) (condForm n s γ (u' - u) v)]
      _ ≤ M * hsNorm n s (u' - u) * hsNorm n s (v' - v) +
            M * hsNorm n s (u' - u) * hsNorm n s v +
            M * hsNorm n s u * hsNorm n s (v' - v) := by linarith
      _ ≤ M * δ * δ + M * δ * hsNorm n s v + M * hsNorm n s u * δ := by
          have ha : M * hsNorm n s (u' - u) * hsNorm n s (v' - v) ≤ M * δ * δ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdu.le hM0) hdv.le hnv0 (mul_nonneg hM0 hδ0.le)
          have hb : M * hsNorm n s (u' - u) * hsNorm n s v ≤ M * δ * hsNorm n s v :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdu.le hM0) hv0
          have hc : M * hsNorm n s u * hsNorm n s (v' - v) ≤ M * hsNorm n s u * δ :=
            mul_le_mul_of_nonneg_left hdv.le (mul_nonneg hM0 hu0)
          linarith
      _ = M * δ * (δ + hsNorm n s u + hsNorm n s v) := by ring
      _ ≤ M * δ * S := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hM0 hδ0.le)
      _ < (M + 1) * δ * S := by nlinarith [mul_pos hδ0 hS0]
      _ ≤ (M + 1) * (ε / ((M + 1) * S)) * S := by
          apply mul_le_mul_of_nonneg_right _ hS0.le
          exact mul_le_mul_of_nonneg_left hδe (by linarith)
      _ = ε := by field_simp [(show (M + 1 : ℝ) ≠ 0 by linarith), hS0.ne']
  · -- Coercivity and vanishing under γ ≥ γ₀ > 0 a.e.
    intro γ₀ hγ₀ hγ_lb u hu
    constructor
    · have hsqrt_lb : ∀ᵐ p : Euc n × Euc n ∂(volume.prod volume),
          γ₀ ≤ Real.sqrt (γ p.1) * Real.sqrt (γ p.2) := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hγ_lb,
          Measure.quasiMeasurePreserving_snd.ae hγ_lb] with p h1 h2
        calc
          γ₀ = Real.sqrt γ₀ * Real.sqrt γ₀ := (Real.mul_self_sqrt hγ₀.le).symm
          _ ≤ Real.sqrt (γ p.1) * Real.sqrt (γ p.2) :=
            mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
              (Real.sqrt_nonneg _)
      have hcoerc_pt : ∀ᵐ p : Euc n × Euc n ∂(volume.prod volume),
          γ₀ * ‖fracGrad n s u p‖ ^ 2 ≤ condIntegrand n s γ u u p := by
        filter_upwards [hsqrt_lb] with p hp
        rw [condIntegrand_eq_mul_dot, dotProduct_self_eq_norm_sq]
        exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
      have hsq : gradL2Norm n s u ^ 2 =
          ∫ p : Euc n × Euc n, ‖fracGrad n s u p‖ ^ 2 ∂(volume.prod volume) :=
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
      rw [hsq]
      calc
        γ₀ * ∫ p, ‖fracGrad n s u p‖ ^ 2 ∂(volume.prod volume)
            = ∫ p, γ₀ * ‖fracGrad n s u p‖ ^ 2 ∂(volume.prod volume) :=
              (integral_const_mul _ _).symm
        _ ≤ condForm n s γ u u :=
            integral_mono_ae (hu.2.norm.integrable_sq.const_mul γ₀)
              (condIntegrand_integrable hγ_mem hγ_nn hu hu) hcoerc_pt
    · exact eq_zero_ae_of_condForm_eq_zero hn hs0 hs1 hγ_mem hγ_nn hγ₀ hγ_lb hu
