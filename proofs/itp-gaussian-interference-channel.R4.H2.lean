import OMAReductions.R_itp_gaussian_interference_channel_R4

open scoped BigOperators Classical
open MeasureTheory
open OMA.S_itp_gaussian_interference_channel

namespace GaussianICStrongConverse

private lemma gaussianPdf1D_pos {v : ℝ} (hv : 0 < v) (x : ℝ) :
    0 < gaussianPdf1D v x := by
  unfold gaussianPdf1D
  positivity

private lemma gaussianPdf1D_nonneg {v : ℝ} (hv : 0 < v) (x : ℝ) :
    0 ≤ gaussianPdf1D v x :=
  (gaussianPdf1D_pos hv x).le

private lemma continuous_gaussianPdf1D (v : ℝ) : Continuous (gaussianPdf1D v) := by
  unfold gaussianPdf1D
  fun_prop

private lemma measurable_gaussianPdf1D (v : ℝ) : Measurable (gaussianPdf1D v) :=
  (continuous_gaussianPdf1D v).measurable

private lemma integral_gaussianPdf1D {v : ℝ} (hv : 0 < v) :
    ∫ x : ℝ, gaussianPdf1D v x = 1 := by
  unfold gaussianPdf1D
  have h1 : (fun x : ℝ => (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(x ^ 2) / (2 * v))) =
      fun x : ℝ => (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(1 / (2 * v)) * x ^ 2) := by
    ext x; ring_nf
  rw [h1, MeasureTheory.integral_const_mul, integral_gaussian (1 / (2 * v))]
  have h2 : Real.pi / (1 / (2 * v)) = 2 * Real.pi * v := by field_simp
  rw [h2]
  have hpos : 0 < Real.sqrt (2 * Real.pi * v) := by positivity
  field_simp

private lemma integrable_gaussianPdf1D {v : ℝ} (hv : 0 < v) :
    Integrable (gaussianPdf1D v) := by
  unfold gaussianPdf1D
  have h1 : (fun x : ℝ => (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(x ^ 2) / (2 * v))) =
      fun x : ℝ => (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(1 / (2 * v)) * x ^ 2) := by
    ext x; ring_nf
  rw [h1]
  exact (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * v))).const_mul _

private lemma lintegral_gaussianPdf1D {v : ℝ} (hv : 0 < v) :
    ∫⁻ x : ℝ, ENNReal.ofReal (gaussianPdf1D v x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPdf1D hv)
    (Filter.Eventually.of_forall (gaussianPdf1D_nonneg hv)),
    integral_gaussianPdf1D hv, ENNReal.ofReal_one]

private lemma integrable_mul_gaussianPdf1D_one :
    Integrable (fun x : ℝ => x * gaussianPdf1D 1 x) := by
  unfold gaussianPdf1D
  have h1 : (fun x : ℝ => x * ((1 / Real.sqrt (2 * Real.pi * 1)) * Real.exp (-(x ^ 2) / (2 * 1)))) =
      fun x : ℝ => (1 / Real.sqrt (2 * Real.pi * 1)) * (x * Real.exp (-(1 / 2) * x ^ 2)) := by
    ext x; ring_nf
  rw [h1]
  exact (integrable_mul_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 2)).const_mul _

private lemma integral_mul_gaussianPdf1D_one :
    ∫ x : ℝ, x * gaussianPdf1D 1 x = 0 := by
  have hodd : ∀ x : ℝ, (-x) * gaussianPdf1D 1 (-x) = -(x * gaussianPdf1D 1 x) := by
    intro x; unfold gaussianPdf1D; ring_nf
  have hneg : ∫ x : ℝ, x * gaussianPdf1D 1 x = ∫ x : ℝ, (-x) * gaussianPdf1D 1 (-x) :=
    (MeasureTheory.integral_neg_eq_self (fun x : ℝ => x * gaussianPdf1D 1 x) volume).symm
  simp_rw [hodd, MeasureTheory.integral_neg] at hneg
  linarith

private lemma integrable_sq_mul_gaussianPdf1D_one :
    Integrable (fun x : ℝ => x ^ 2 * gaussianPdf1D 1 x) := by
  unfold gaussianPdf1D
  have h1 : (fun x : ℝ => x ^ 2 * ((1 / Real.sqrt (2 * Real.pi * 1)) * Real.exp (-(x ^ 2) / (2 * 1)))) =
      fun x : ℝ => (1 / Real.sqrt (2 * Real.pi * 1)) * (x ^ (2 : ℝ) * Real.exp (-(1 / 2) * x ^ 2)) := by
    ext x
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring_nf
  rw [h1]
  exact (integrable_rpow_mul_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 2)
    (by norm_num : (-1 : ℝ) < 2)).const_mul _

private lemma gaussianPDFReal_zero_one_eq (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 x = gaussianPdf1D 1 x := by
  unfold ProbabilityTheory.gaussianPDFReal gaussianPdf1D
  simp [one_div]

private lemma integral_sq_mul_gaussianPdf1D_one :
    ∫ x : ℝ, x ^ 2 * gaussianPdf1D 1 x = 1 := by
  have hv := ProbabilityTheory.variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))
  rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable] at hv
  simp only [ProbabilityTheory.integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hv
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul
      (ProbabilityTheory.measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall (fun _ => ProbabilityTheory.gaussianPDF_lt_top))] at hv
  have heq : (fun x : ℝ => (ProbabilityTheory.gaussianPDF 0 1 x).toReal • x ^ 2) =
      fun x : ℝ => x ^ 2 * gaussianPdf1D 1 x := by
    ext x
    rw [ProbabilityTheory.gaussianPDF,
      ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x),
      gaussianPDFReal_zero_one_eq, smul_eq_mul, mul_comm]
  rw [heq] at hv
  exact hv

private noncomputable def gaussianPdfN (n : ℕ) (v : ℝ) (z : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, gaussianPdf1D v (z i)

private lemma gaussianPdfN_pos {n : ℕ} {v : ℝ} (hv : 0 < v) (z : Fin n → ℝ) :
    0 < gaussianPdfN n v z :=
  Finset.prod_pos fun i _ => gaussianPdf1D_pos hv (z i)

private lemma gaussianPdfN_nonneg {n : ℕ} {v : ℝ} (hv : 0 < v) (z : Fin n → ℝ) :
    0 ≤ gaussianPdfN n v z :=
  (gaussianPdfN_pos hv z).le

private lemma measurable_gaussianPdfN (n : ℕ) (v : ℝ) : Measurable (gaussianPdfN n v) := by
  unfold gaussianPdfN
  exact Finset.measurable_prod _ fun i _ => (measurable_gaussianPdf1D v).comp (measurable_pi_apply i)

private lemma integrable_gaussianPdfN {n : ℕ} {v : ℝ} (hv : 0 < v) :
    Integrable (gaussianPdfN n v) := by
  unfold gaussianPdfN
  exact MeasureTheory.Integrable.fintype_prod (f := fun (_ : Fin n) => gaussianPdf1D v)
    (fun _ => integrable_gaussianPdf1D hv)

private lemma integral_gaussianPdfN {n : ℕ} {v : ℝ} (hv : 0 < v) :
    ∫ z : Fin n → ℝ, gaussianPdfN n v z = 1 := by
  unfold gaussianPdfN
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
  simp [integral_gaussianPdf1D hv]

private lemma lintegral_gaussianPdfN {n : ℕ} {v : ℝ} (hv : 0 < v) :
    ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (gaussianPdfN n v z) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPdfN hv)
    (Filter.Eventually.of_forall (gaussianPdfN_nonneg hv)),
    integral_gaussianPdfN hv, ENNReal.ofReal_one]

private lemma coord_mul_gaussianPdfN_eq {n : ℕ} (i : Fin n) (g : ℝ → ℝ) (z : Fin n → ℝ) :
    g (z i) * gaussianPdfN n 1 z =
      ∏ j : Fin n, (if j = i then g (z j) * gaussianPdf1D 1 (z j) else gaussianPdf1D 1 (z j)) := by
  unfold gaussianPdfN
  rw [← Finset.mul_prod_erase Finset.univ (fun j => gaussianPdf1D 1 (z j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ
      (fun j => if j = i then g (z j) * gaussianPdf1D 1 (z j) else gaussianPdf1D 1 (z j))
      (Finset.mem_univ i)]
  simp only [↓reduceIte, mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  simp [hne]

private lemma integrable_coord_mul_gaussianPdfN_one {n : ℕ} (i : Fin n) :
    Integrable (fun z : Fin n → ℝ => z i * gaussianPdfN n 1 z) := by
  let f : Fin n → ℝ → ℝ := fun j x => if j = i then x * gaussianPdf1D 1 x else gaussianPdf1D 1 x
  have heq : (fun z : Fin n → ℝ => z i * gaussianPdfN n 1 z) = fun z => ∏ j : Fin n, f j (z j) := by
    ext z; exact coord_mul_gaussianPdfN_eq i id z
  rw [heq]
  exact MeasureTheory.Integrable.fintype_prod (f := f) fun j => by
    dsimp [f]
    by_cases h : j = i
    · simp [h, integrable_mul_gaussianPdf1D_one]
    · simp [h, integrable_gaussianPdf1D zero_lt_one]

private lemma integral_coord_mul_gaussianPdfN_one {n : ℕ} (i : Fin n) :
    ∫ z : Fin n → ℝ, z i * gaussianPdfN n 1 z = 0 := by
  let f : Fin n → ℝ → ℝ := fun j x => if j = i then x * gaussianPdf1D 1 x else gaussianPdf1D 1 x
  have heq : (fun z : Fin n → ℝ => z i * gaussianPdfN n 1 z) = fun z => ∏ j : Fin n, f j (z j) := by
    ext z; exact coord_mul_gaussianPdfN_eq i id z
  rw [heq, MeasureTheory.integral_fintype_prod_volume_eq_prod f]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [f, integral_mul_gaussianPdf1D_one]

private lemma integrable_coord_sq_mul_gaussianPdfN_one {n : ℕ} (i : Fin n) :
    Integrable (fun z : Fin n → ℝ => (z i) ^ 2 * gaussianPdfN n 1 z) := by
  let f : Fin n → ℝ → ℝ := fun j x => if j = i then x ^ 2 * gaussianPdf1D 1 x else gaussianPdf1D 1 x
  have heq : (fun z : Fin n → ℝ => (z i) ^ 2 * gaussianPdfN n 1 z) = fun z => ∏ j : Fin n, f j (z j) := by
    ext z; exact coord_mul_gaussianPdfN_eq i (fun t => t ^ 2) z
  rw [heq]
  exact MeasureTheory.Integrable.fintype_prod (f := f) fun j => by
    dsimp [f]
    by_cases h : j = i
    · simp [h, integrable_sq_mul_gaussianPdf1D_one]
    · simp [h, integrable_gaussianPdf1D zero_lt_one]

private lemma integral_coord_sq_mul_gaussianPdfN_one {n : ℕ} (i : Fin n) :
    ∫ z : Fin n → ℝ, (z i) ^ 2 * gaussianPdfN n 1 z = 1 := by
  let f : Fin n → ℝ → ℝ := fun j x => if j = i then x ^ 2 * gaussianPdf1D 1 x else gaussianPdf1D 1 x
  have heq : (fun z : Fin n → ℝ => (z i) ^ 2 * gaussianPdfN n 1 z) = fun z => ∏ j : Fin n, f j (z j) := by
    ext z; exact coord_mul_gaussianPdfN_eq i (fun t => t ^ 2) z
  rw [heq, MeasureTheory.integral_fintype_prod_volume_eq_prod f]
  apply Finset.prod_eq_one
  intro j _
  dsimp [f]
  by_cases h : j = i
  · simp [h, integral_sq_mul_gaussianPdf1D_one]
  · simp [h, integral_gaussianPdf1D zero_lt_one]

private lemma log_gaussianPdf1D_div {P : ℝ} (hP : 0 < P) (a b : ℝ) :
    Real.log (gaussianPdf1D 1 a / gaussianPdf1D (1 + P) b) =
      (1 / 2 : ℝ) * Real.log (1 + P) + (b ^ 2 / (2 * (1 + P)) - a ^ 2 / 2) := by
  have h1P : 0 < 1 + P := by linarith
  have hrat : gaussianPdf1D 1 a / gaussianPdf1D (1 + P) b =
      Real.sqrt (1 + P) * Real.exp (b ^ 2 / (2 * (1 + P)) - a ^ 2 / 2) := by
    unfold gaussianPdf1D
    have hsqrt : Real.sqrt (2 * Real.pi * (1 + P)) =
        Real.sqrt (2 * Real.pi * 1) * Real.sqrt (1 + P) := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi * 1)]
      ring_nf
    rw [hsqrt, Real.exp_sub]
    have hpos1 : 0 < Real.sqrt (2 * Real.pi * 1) := by positivity
    have hpos2 : 0 < Real.sqrt (1 + P) := by positivity
    have hexp1 : Real.exp (-(a ^ 2) / (2 * 1)) = (Real.exp (a ^ 2 / 2))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    have hexp2 : Real.exp (-(b ^ 2) / (2 * (1 + P))) = (Real.exp (b ^ 2 / (2 * (1 + P))))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [hexp1, hexp2]
    field_simp
  rw [hrat, Real.log_mul (by positivity) (by positivity), Real.log_sqrt h1P.le, Real.log_exp]
  ring

private lemma log_gaussianPdfN_div {n : ℕ} {P : ℝ} (hP : 0 < P) (x y : Fin n → ℝ) :
    Real.log (gaussianPdfN n 1 (fun i => y i - x i) / gaussianPdfN n (1 + P) y) =
      (n : ℝ) / 2 * Real.log (1 + P) +
        ∑ i : Fin n, ((y i) ^ 2 / (2 * (1 + P)) - (y i - x i) ^ 2 / 2) := by
  have h1P : 0 < 1 + P := by linarith
  unfold gaussianPdfN
  rw [← Finset.prod_div_distrib, Real.log_prod (fun i _ => div_ne_zero
    (gaussianPdf1D_pos zero_lt_one _).ne' (gaussianPdf1D_pos h1P _).ne')]
  simp_rw [log_gaussianPdf1D_div hP]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma kl_gaussian_shift {n : ℕ} {P : ℝ} (hP : 0 < P) (x : Fin n → ℝ) :
    Integrable (fun y : Fin n → ℝ =>
      gaussianPdfN n 1 (fun i => y i - x i) *
        Real.log (gaussianPdfN n 1 (fun i => y i - x i) / gaussianPdfN n (1 + P) y)) ∧
    ∫ y : Fin n → ℝ,
      gaussianPdfN n 1 (fun i => y i - x i) *
        Real.log (gaussianPdfN n 1 (fun i => y i - x i) / gaussianPdfN n (1 + P) y) =
      (n : ℝ) / 2 * Real.log (1 + P) +
        ((∑ i : Fin n, (x i) ^ 2) - (n : ℝ) * P) / (2 * (1 + P)) := by
  have h1P : 0 < 1 + P := by linarith
  let g : (Fin n → ℝ) → ℝ := fun z =>
    gaussianPdfN n 1 z *
      ((n : ℝ) / 2 * Real.log (1 + P) +
        ∑ i : Fin n, ((z i + x i) ^ 2 / (2 * (1 + P)) - (z i) ^ 2 / 2))
  have hfg : (fun y : Fin n → ℝ =>
      gaussianPdfN n 1 (fun i => y i - x i) *
        Real.log (gaussianPdfN n 1 (fun i => y i - x i) / gaussianPdfN n (1 + P) y)) =
      fun y => g (y - x) := by
    ext y
    simp only [g, log_gaussianPdfN_div hP, Pi.sub_apply, sub_add_cancel]
    rfl
  have hg_eq : ∀ z : Fin n → ℝ, g z =
      ((n : ℝ) / 2 * Real.log (1 + P)) * gaussianPdfN n 1 z +
        ∑ i : Fin n,
          ((-P / (2 * (1 + P))) * ((z i) ^ 2 * gaussianPdfN n 1 z) +
           (x i / (1 + P)) * (z i * gaussianPdfN n 1 z) +
           ((x i) ^ 2 / (2 * (1 + P))) * gaussianPdfN n 1 z) := by
    intro z
    simp only [g, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      field_simp
      ring
  have hterm_int : ∀ i : Fin n, Integrable (fun z : Fin n → ℝ =>
      (-P / (2 * (1 + P))) * ((z i) ^ 2 * gaussianPdfN n 1 z) +
      (x i / (1 + P)) * (z i * gaussianPdfN n 1 z) +
      ((x i) ^ 2 / (2 * (1 + P))) * gaussianPdfN n 1 z) := by
    intro i
    exact (((integrable_coord_sq_mul_gaussianPdfN_one i).const_mul _).add
      ((integrable_coord_mul_gaussianPdfN_one i).const_mul _)).add
      ((integrable_gaussianPdfN zero_lt_one).const_mul _)
  have hg_int : Integrable g := by
    have : g = fun z => ((n : ℝ) / 2 * Real.log (1 + P)) * gaussianPdfN n 1 z +
        ∑ i : Fin n,
          ((-P / (2 * (1 + P))) * ((z i) ^ 2 * gaussianPdfN n 1 z) +
           (x i / (1 + P)) * (z i * gaussianPdfN n 1 z) +
           ((x i) ^ 2 / (2 * (1 + P))) * gaussianPdfN n 1 z) := funext hg_eq
    rw [this]
    exact ((integrable_gaussianPdfN zero_lt_one).const_mul _).add
      (integrable_finsetSum _ fun i _ => hterm_int i)
  refine ⟨?_, ?_⟩
  · rw [hfg]
    exact hg_int.comp_sub_right x
  · rw [hfg, MeasureTheory.integral_sub_right_eq_self g x]
    simp_rw [hg_eq]
    rw [MeasureTheory.integral_add ((integrable_gaussianPdfN zero_lt_one).const_mul _)
      (integrable_finsetSum _ fun i _ => hterm_int i),
      MeasureTheory.integral_const_mul, integral_gaussianPdfN zero_lt_one, mul_one,
      MeasureTheory.integral_finsetSum _ (fun i _ => hterm_int i)]
    have hsum : ∀ i : Fin n,
        ∫ z : Fin n → ℝ,
          ((-P / (2 * (1 + P))) * ((z i) ^ 2 * gaussianPdfN n 1 z) +
           (x i / (1 + P)) * (z i * gaussianPdfN n 1 z) +
           ((x i) ^ 2 / (2 * (1 + P))) * gaussianPdfN n 1 z) =
        ((x i) ^ 2 - P) / (2 * (1 + P)) := by
      intro i
      have h1 : Integrable (fun z : Fin n → ℝ =>
          (-P / (2 * (1 + P))) * ((z i) ^ 2 * gaussianPdfN n 1 z)) :=
        (integrable_coord_sq_mul_gaussianPdfN_one i).const_mul _
      have h2 : Integrable (fun z : Fin n → ℝ =>
          (x i / (1 + P)) * (z i * gaussianPdfN n 1 z)) :=
        (integrable_coord_mul_gaussianPdfN_one i).const_mul _
      have h3 : Integrable (fun z : Fin n → ℝ =>
          ((x i) ^ 2 / (2 * (1 + P))) * gaussianPdfN n 1 z) :=
        (integrable_gaussianPdfN zero_lt_one).const_mul _
      have h12 : Integrable (fun z : Fin n → ℝ =>
          (-P / (2 * (1 + P))) * ((z i) ^ 2 * gaussianPdfN n 1 z) +
          (x i / (1 + P)) * (z i * gaussianPdfN n 1 z)) := h1.add h2
      rw [MeasureTheory.integral_add h12 h3,
          MeasureTheory.integral_add h1 h2,
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul,
          integral_coord_sq_mul_gaussianPdfN_one i,
          integral_coord_mul_gaussianPdfN_one i,
          integral_gaussianPdfN zero_lt_one]
      ring
    simp_rw [hsum, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma pointwise_kl_lower {p q lam : ℝ} (hp : 0 < p) (hq : 0 < q) (hlam : 0 < lam) :
    (Real.log lam + 1) * p - lam * q ≤ p * Real.log (p / q) := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < lam * q / p by positivity)
  have h2 : Real.log (lam * q / p) = Real.log lam - Real.log (p / q) := by
    rw [Real.log_div (by positivity) hp.ne', Real.log_mul hlam.ne' hq.ne',
      Real.log_div hp.ne' hq.ne']
    ring
  rw [h2] at h1
  have h3 : (Real.log lam - Real.log (p / q)) * p ≤ (lam * q / p - 1) * p :=
    mul_le_mul_of_nonneg_right h1 hp.le
  have h4 : (lam * q / p - 1) * p = lam * q - p := by field_simp
  rw [h4] at h3
  linarith

private lemma err_lintegral_eq_setIntegral {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {n : ℕ} (x : Fin n → ℝ) (dec : (Fin n → ℝ) → α) (hdec : Measurable dec) (m : α) :
    (∫⁻ z : Fin n → ℝ,
        if dec (fun i => x i + z i) ≠ m then ENNReal.ofReal (gaussianPdfN n 1 z) else 0).toReal =
      ∫ y in { y : Fin n → ℝ | dec y = m }ᶜ, gaussianPdfN n 1 (fun i => y i - x i) := by
  let A : Set (Fin n → ℝ) := { y | dec y = m }
  have hA : MeasurableSet A := hdec (measurableSet_singleton m)
  have hp_int : Integrable (fun y : Fin n → ℝ => gaussianPdfN n 1 (fun i => y i - x i)) := by
    have : (fun y : Fin n → ℝ => gaussianPdfN n 1 (fun i => y i - x i)) =
        fun y => gaussianPdfN n 1 (y - x) := rfl
    rw [this]
    exact (integrable_gaussianPdfN zero_lt_one).comp_sub_right x
  have hshift :
      (∫⁻ z : Fin n → ℝ,
        if dec (fun i => x i + z i) ≠ m then ENNReal.ofReal (gaussianPdfN n 1 z) else 0) =
      ∫⁻ y : Fin n → ℝ, Aᶜ.indicator (fun y => ENNReal.ofReal (gaussianPdfN n 1 (fun i => y i - x i))) y := by
    have h1 := MeasureTheory.lintegral_sub_right_eq_self
      (μ := (volume : Measure (Fin n → ℝ)))
      (fun y : Fin n → ℝ => Aᶜ.indicator (fun w => ENNReal.ofReal (gaussianPdfN n 1 (fun i => w i - x i))) y) (-x)
    rw [← h1]
    congr 1
    ext z
    have hzx : (z - (-x)) = fun i => x i + z i := by ext i; simp [add_comm]
    have hsub : (fun i => x i + z i - x i) = z := by ext i; ring
    simp only [A, Set.indicator, Set.mem_compl_iff, Set.mem_ofPred_eq, hzx, hsub, ne_eq]
  rw [hshift, MeasureTheory.lintegral_indicator hA.compl,
    ← ofReal_integral_eq_lintegral_ofReal hp_int.integrableOn
      (Filter.Eventually.of_forall (fun y => gaussianPdfN_nonneg zero_lt_one _)),
    ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun y => gaussianPdfN_nonneg zero_lt_one _)]

private lemma awgn_converse_avg_power {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {n : ℕ} {P ε : ℝ} (hP : 0 < P)
    (x : α → Fin n → ℝ) (dec : (Fin n → ℝ) → α) (hdec : Measurable dec)
    (hpow : (1 / (Fintype.card α : ℝ)) * ∑ m : α, ∑ i : Fin n, (x m i) ^ 2 ≤ (n : ℝ) * P)
    (herr : (1 / (Fintype.card α : ℝ)) * ∑ m : α,
      (∫⁻ z : Fin n → ℝ,
        if dec (fun i => x m i + z i) ≠ m then ENNReal.ofReal (gaussianPdfN n 1 z) else 0).toReal ≤ ε) :
    (1 - ε) * Real.log (Fintype.card α : ℝ) - 1 ≤ (n : ℝ) / 2 * Real.log (1 + P) := by
  have h1P : 0 < 1 + P := by linarith
  set M : ℝ := (Fintype.card α : ℝ)
  have hM_ge1 : (1 : ℝ) ≤ M := by
    show (1 : ℝ) ≤ (Fintype.card α : ℝ)
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero : 1 ≤ Fintype.card α)
  have hM_pos : 0 < M := by linarith
  have hlogM_nonneg : 0 ≤ Real.log M := Real.log_nonneg hM_ge1
  let A : α → Set (Fin n → ℝ) := fun m => { y | dec y = m }
  have hA_meas : ∀ m, MeasurableSet (A m) := fun m => hdec (measurableSet_singleton m)
  let q : (Fin n → ℝ) → ℝ := gaussianPdfN n (1 + P)
  have hq_int : Integrable q := integrable_gaussianPdfN h1P
  have hq_nonneg : ∀ y, 0 ≤ q y := gaussianPdfN_nonneg h1P
  have hsum_q : ∑ m : α, ∫ y in A m, q y ≤ 1 := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset α) A := fun m₁ _ m₂ _ hne =>
      Set.disjoint_left.mpr fun y h1 h2 => hne (h1.symm.trans h2)
    rw [← MeasureTheory.integral_biUnion_finset Finset.univ (fun m _ => hA_meas m) hdisj
      (fun m _ => hq_int.integrableOn)]
    calc ∫ y in ⋃ m ∈ (Finset.univ : Finset α), A m, q y
        ≤ ∫ y, q y := MeasureTheory.setIntegral_le_integral hq_int (Filter.Eventually.of_forall hq_nonneg)
      _ = 1 := integral_gaussianPdfN h1P
  have hper_m : ∀ m : α,
      Real.log M * (1 - (∫⁻ z : Fin n → ℝ,
        if dec (fun i => x m i + z i) ≠ m then ENNReal.ofReal (gaussianPdfN n 1 z) else 0).toReal)
        - M * (∫ y in A m, q y) ≤
      (n : ℝ) / 2 * Real.log (1 + P) + ((∑ i : Fin n, (x m i) ^ 2) - (n : ℝ) * P) / (2 * (1 + P)) := by
    intro m
    let p : (Fin n → ℝ) → ℝ := fun y => gaussianPdfN n 1 (fun i => y i - x m i)
    have hp_int : Integrable p := (integrable_gaussianPdfN zero_lt_one).comp_sub_right (x m)
    have hp_val : ∫ y, p y = 1 := by
      change ∫ y, gaussianPdfN n 1 (y - x m) = 1
      exact (MeasureTheory.integral_sub_right_eq_self (gaussianPdfN n 1) (x m)).trans
        (integral_gaussianPdfN zero_lt_one)
    let h : (Fin n → ℝ) → ℝ := fun y =>
      Real.log M * (A m).indicator p y - (M - 1) * (A m).indicator q y + p y - q y
    have hh_int : Integrable h :=
      (((hp_int.indicator (hA_meas m)).const_mul _).sub
        ((hq_int.indicator (hA_meas m)).const_mul _)).add hp_int |>.sub hq_int
    have hh_le : ∀ y, h y ≤ p y * Real.log (p y / q y) := by
      intro y
      by_cases hy : y ∈ A m
      · have : h y = (Real.log M + 1) * p y - M * q y := by
          simp only [h, Set.indicator_of_mem hy]; ring
        rw [this]
        exact pointwise_kl_lower (gaussianPdfN_pos zero_lt_one _) (gaussianPdfN_pos h1P _) hM_pos
      · have : h y = (Real.log 1 + 1) * p y - 1 * q y := by
          simp only [h, Set.indicator_of_notMem hy, Real.log_one]; ring
        rw [this]
        exact pointwise_kl_lower (gaussianPdfN_pos zero_lt_one _) (gaussianPdfN_pos h1P _) zero_lt_one
    have hkl := kl_gaussian_shift hP (x m)
    have hint_le : ∫ y, h y ≤ (n : ℝ) / 2 * Real.log (1 + P) +
        ((∑ i : Fin n, (x m i) ^ 2) - (n : ℝ) * P) / (2 * (1 + P)) := by
      rw [← hkl.2]
      exact MeasureTheory.integral_mono hh_int hkl.1 hh_le
    have hint_h : ∫ y, h y = Real.log M * (∫ y in A m, p y) - (M - 1) * (∫ y in A m, q y) := by
      have h1 : Integrable (fun y => Real.log M * (A m).indicator p y) :=
        (hp_int.indicator (hA_meas m)).const_mul _
      have h2 : Integrable (fun y => (M - 1) * (A m).indicator q y) :=
        (hq_int.indicator (hA_meas m)).const_mul _
      have h12 : Integrable (fun y => Real.log M * (A m).indicator p y - (M - 1) * (A m).indicator q y) :=
        h1.sub h2
      have h12p : Integrable (fun y =>
          Real.log M * (A m).indicator p y - (M - 1) * (A m).indicator q y + p y) :=
        h12.add hp_int
      dsimp only [h]
      rw [MeasureTheory.integral_sub h12p hq_int,
        MeasureTheory.integral_add h12 hp_int,
        MeasureTheory.integral_sub h1 h2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_indicator (hA_meas m), MeasureTheory.integral_indicator (hA_meas m),
        hp_val, integral_gaussianPdfN h1P]
      ring
    have hp_compl : ∫ y in A m, p y =
        1 - (∫⁻ z : Fin n → ℝ,
          if dec (fun i => x m i + z i) ≠ m then ENNReal.ofReal (gaussianPdfN n 1 z) else 0).toReal := by
      rw [err_lintegral_eq_setIntegral (x m) dec hdec m]
      have hadd := MeasureTheory.integral_add_compl (hA_meas m) hp_int
      linarith
    have hq_am_nonneg : 0 ≤ ∫ y in A m, q y := MeasureTheory.integral_nonneg hq_nonneg
    rw [hint_h, hp_compl] at hint_le
    linarith
  have havg := Finset.sum_le_sum (s := (Finset.univ : Finset α)) fun m _ => hper_m m
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div] at havg
  have havg' : Real.log M * (M - ∑ m : α,
        (∫⁻ z : Fin n → ℝ,
          if dec (fun i => x m i + z i) ≠ m then ENNReal.ofReal (gaussianPdfN n 1 z) else 0).toReal)
        - M * ∑ m : α, ∫ y in A m, q y ≤
      M * ((n : ℝ) / 2 * Real.log (1 + P)) +
        ((∑ m : α, ∑ i : Fin n, (x m i) ^ 2) - M * ((n : ℝ) * P)) / (2 * (1 + P)) := by
    have hM_def : (Fintype.card α : ℝ) = M := rfl
    rw [hM_def] at havg
    calc Real.log M * (M - ∑ m : α,
          (∫⁻ z : Fin n → ℝ,
            if dec (fun i => x m i + z i) ≠ m then ENNReal.ofReal (gaussianPdfN n 1 z) else 0).toReal)
          - M * ∑ m : α, ∫ y in A m, q y
        = Real.log M * (M * 1 - ∑ m : α,
          (∫⁻ z : Fin n → ℝ,
            if dec (fun i => x m i + z i) ≠ m then ENNReal.ofReal (gaussianPdfN n 1 z) else 0).toReal)
          - M * ∑ m : α, ∫ y in A m, q y := by ring
      _ ≤ (n : ℝ) / 2 * (M * Real.log (1 + P)) +
          ((∑ m : α, ∑ i : Fin n, (x m i) ^ 2) - (n : ℝ) * (M * P)) / (2 * (1 + P)) := havg
      _ = M * ((n : ℝ) / 2 * Real.log (1 + P)) +
          ((∑ m : α, ∑ i : Fin n, (x m i) ^ 2) - M * ((n : ℝ) * P)) / (2 * (1 + P)) := by ring
  have hdiv : (1 / M) * (Real.log M * (M - ∑ m : α,
        (∫⁻ z : Fin n → ℝ,
          if dec (fun i => x m i + z i) ≠ m then ENNReal.ofReal (gaussianPdfN n 1 z) else 0).toReal)
        - M * ∑ m : α, ∫ y in A m, q y) ≤
      (1 / M) * (M * ((n : ℝ) / 2 * Real.log (1 + P)) +
        ((∑ m : α, ∑ i : Fin n, (x m i) ^ 2) - M * ((n : ℝ) * P)) / (2 * (1 + P))) :=
    mul_le_mul_of_nonneg_left havg' (by positivity)
  have hpow' : ∑ m : α, ∑ i : Fin n, (x m i) ^ 2 ≤ M * ((n : ℝ) * P) := by
    have := mul_le_mul_of_nonneg_left hpow hM_pos.le
    field_simp at this ⊢
    linarith
  have hterm_le : ((∑ m : α, ∑ i : Fin n, (x m i) ^ 2) - M * ((n : ℝ) * P)) / (2 * (1 + P)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have herr' : (1 / M) * ∑ m : α,
      (∫⁻ z : Fin n → ℝ,
        if dec (fun i => x m i + z i) ≠ m then ENNReal.ofReal (gaussianPdfN n 1 z) else 0).toReal ≤ ε := herr
  have hLHS : (1 - ε) * Real.log M - 1 ≤
      (1 / M) * (Real.log M * (M - ∑ m : α,
        (∫⁻ z : Fin n → ℝ,
          if dec (fun i => x m i + z i) ≠ m then ENNReal.ofReal (gaussianPdfN n 1 z) else 0).toReal)
        - M * ∑ m : α, ∫ y in A m, q y) := by
    have h1 : (1 / M) * (Real.log M * (M - ∑ m : α,
        (∫⁻ z : Fin n → ℝ,
          if dec (fun i => x m i + z i) ≠ m then ENNReal.ofReal (gaussianPdfN n 1 z) else 0).toReal)
        - M * ∑ m : α, ∫ y in A m, q y) =
      Real.log M * (1 - (1 / M) * ∑ m : α,
        (∫⁻ z : Fin n → ℝ,
          if dec (fun i => x m i + z i) ≠ m then ENNReal.ofReal (gaussianPdfN n 1 z) else 0).toReal)
        - ∑ m : α, ∫ y in A m, q y := by
      field_simp
    rw [h1]
    nlinarith
  have hRHS : (1 / M) * (M * ((n : ℝ) / 2 * Real.log (1 + P)) +
      ((∑ m : α, ∑ i : Fin n, (x m i) ^ 2) - M * ((n : ℝ) * P)) / (2 * (1 + P))) ≤
      (n : ℝ) / 2 * Real.log (1 + P) := by
    have h2 : (1 / M) * (M * ((n : ℝ) / 2 * Real.log (1 + P)) +
        ((∑ m : α, ∑ i : Fin n, (x m i) ^ 2) - M * ((n : ℝ) * P)) / (2 * (1 + P))) =
      (n : ℝ) / 2 * Real.log (1 + P) +
        (1 / M) * (((∑ m : α, ∑ i : Fin n, (x m i) ^ 2) - M * ((n : ℝ) * P)) / (2 * (1 + P))) := by
      field_simp
    rw [h2]
    have : (1 / M) * (((∑ m : α, ∑ i : Fin n, (x m i) ^ 2) - M * ((n : ℝ) * P)) / (2 * (1 + P))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hterm_le
    linarith
  linarith

private lemma nat_max_floor_ge_half {x : ℝ} (hx : 1 ≤ x) :
    x / 2 ≤ ((Nat.max 1 (Nat.floor x) : ℕ) : ℝ) := by
  by_cases h2 : x < 2
  · have h1 : (1 : ℝ) ≤ ((Nat.max 1 (Nat.floor x) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_max_left 1 (Nat.floor x)
    linarith
  · push_neg at h2
    have hfl : x - 1 < (Nat.floor x : ℝ) := Nat.sub_one_lt_floor x
    have hle : (Nat.floor x : ℝ) ≤ ((Nat.max 1 (Nat.floor x) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_max_right 1 (Nat.floor x)
    linarith

private lemma rate_le_of_eventually_bound {R C c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ε, 0 < ε → ε < 1 → ∃ N : ℕ, ∀ n ≥ N,
      (1 - ε) * ((n : ℝ) * R * Real.log 2 - c) - 1 ≤ (n : ℝ) * (C * Real.log 2)) :
    R ≤ C := by
  by_contra hlt
  push_neg at hlt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiff : 0 < (R - C) * Real.log 2 := mul_pos (by linarith) hlog2
  have hR_pos_or : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < ((1 - ε) * R - C) * Real.log 2 := by
    by_cases hR : R ≤ 0
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      have : C < (1 - 1 / 2) * R := by linarith
      exact mul_pos (by linarith) hlog2
    · push_neg at hR
      set ε := min (1 / 2) ((R - C) / (2 * R))
      have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hε_le : ε ≤ (R - C) / (2 * R) := min_le_right _ _
      have hεR : ε * R ≤ (R - C) / 2 := by
        have := mul_le_mul_of_nonneg_right hε_le hR.le
        field_simp at this ⊢
        linarith
      refine ⟨ε, hε_pos, hε_lt1, mul_pos (by linarith) hlog2⟩
  rcases hR_pos_or with ⟨ε, hε_pos, hε_lt1, hgap⟩
  rcases h ε hε_pos hε_lt1 with ⟨N, hN⟩
  set K : ℝ := (1 - ε) * c + 1
  obtain ⟨m, hm⟩ := exists_nat_gt (K / (((1 - ε) * R - C) * Real.log 2))
  set n := max N (max m 1)
  have hnN : N ≤ n := le_max_left _ _
  have hnm : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
  have hbound := hN n hnN
  have hKlt : K < (n : ℝ) * (((1 - ε) * R - C) * Real.log 2) := by
    have h1 : K / (((1 - ε) * R - C) * Real.log 2) < (n : ℝ) := lt_of_lt_of_le hm hnm
    rwa [div_lt_iff₀ hgap] at h1
  linarith

private lemma rate1_le_cap {a b P₁ P₂ R₁ R₂ : ℝ} (hP₁ : 0 < P₁)
    (hach : InGaussianICAchievable a b P₁ P₂ R₁ R₂) :
    R₁ ≤ (1 / 2 : ℝ) * log2 (1 + P₁) := by
  rcases hach with ⟨hR₁, hR₂, hcode⟩
  apply rate_le_of_eventually_bound (c := Real.log 2) (Real.log_nonneg (by norm_num))
  intro ε hε hε1
  rcases hcode ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
  set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
  rcases hN n hn with ⟨enc₁, enc₂, dec₁, dec₂, hdec₁, hdec₂, hpow₁, hpow₂, herr⟩
  have hM₁_pos : 0 < M₁ := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
  have hM₂_pos : 0 < M₂ := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
  letI : Nonempty (Fin M₁) := ⟨⟨0, hM₁_pos⟩⟩
  letI : Nonempty (Fin M₂) := ⟨⟨0, hM₂_pos⟩⟩
  let e₁ : Fin M₁ → Fin M₂ → ℝ := fun m₁ m₂ =>
    (∫⁻ z₁ : Fin n → ℝ,
      if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁
      then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0).toReal
  have he₁_le : ∀ m₁ m₂, e₁ m₁ m₂ ≤
      (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
        let g₁ := ∏ i : Fin n, gaussianPdf1D 1 (z₁ i)
        let g₂ := ∏ i : Fin n, gaussianPdf1D 1 (z₂ i)
        let y₁ := fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i
        let y₂ := fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i
        if dec₁ y₁ ≠ m₁ ∨ dec₂ y₂ ≠ m₂ then ENNReal.ofReal (g₁ * g₂) else 0).toReal := by
    intro m₁ m₂
    have hinner : ∀ z₁ : Fin n → ℝ,
        (if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁
         then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0) ≤
        ∫⁻ z₂ : Fin n → ℝ,
          if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
             dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
          then ENNReal.ofReal (gaussianPdfN n 1 z₁ * gaussianPdfN n 1 z₂) else 0 := by
      intro z₁
      by_cases h1 : dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁
      · simp_rw [if_pos h1, if_pos (Or.inl h1),
          ENNReal.ofReal_mul (gaussianPdfN_nonneg zero_lt_one z₁),
          MeasureTheory.lintegral_const_mul _ ((measurable_gaussianPdfN n 1).ennreal_ofReal),
          lintegral_gaussianPdfN zero_lt_one, mul_one]
        exact le_rfl
      · simp_rw [if_neg h1]
        exact zero_le
    have hfin : (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
        if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
           dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
        then ENNReal.ofReal (gaussianPdfN n 1 z₁ * gaussianPdfN n 1 z₂) else 0) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
      calc (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
            if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
               dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
            then ENNReal.ofReal (gaussianPdfN n 1 z₁ * gaussianPdfN n 1 z₂) else 0)
          ≤ ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
              ENNReal.ofReal (gaussianPdfN n 1 z₁ * gaussianPdfN n 1 z₂) := by
            refine MeasureTheory.lintegral_mono fun z₁ => MeasureTheory.lintegral_mono fun z₂ => ?_
            split_ifs <;> simp
        _ = 1 := by
            simp_rw [ENNReal.ofReal_mul (gaussianPdfN_nonneg zero_lt_one _),
              MeasureTheory.lintegral_const_mul _ ((measurable_gaussianPdfN n 1).ennreal_ofReal),
              lintegral_gaussianPdfN zero_lt_one, mul_one]
            exact lintegral_gaussianPdfN zero_lt_one
    exact ENNReal.toReal_mono hfin (MeasureTheory.lintegral_mono hinner)
  have hsum_e₁ : (1 / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ m₂ : Fin M₂, ∑ m₁ : Fin M₁, e₁ m₁ m₂ ≤ ε := by
    rw [Finset.sum_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m₁ _ =>
      Finset.sum_le_sum fun m₂ _ => he₁_le m₁ m₂) (by positivity)) herr
  have hex_m₂ : ∃ m₂ : Fin M₂, (1 / (M₁ : ℝ)) * ∑ m₁ : Fin M₁, e₁ m₁ m₂ ≤ ε := by
    by_contra hall
    push_neg at hall
    have hgt : (M₂ : ℝ) * ε < ∑ m₂ : Fin M₂, ((1 / (M₁ : ℝ)) * ∑ m₁ : Fin M₁, e₁ m₁ m₂) := by
      calc (M₂ : ℝ) * ε = ∑ _m₂ : Fin M₂, ε := by simp
        _ < ∑ m₂ : Fin M₂, ((1 / (M₁ : ℝ)) * ∑ m₁ : Fin M₁, e₁ m₁ m₂) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun m₂ _ => hall m₂
    rw [← Finset.mul_sum] at hgt
    have hM₁_r : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁_pos
    have hM₂_r : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast hM₂_pos
    have hgt2 : ε < (1 / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ m₂ : Fin M₂, ∑ m₁ : Fin M₁, e₁ m₁ m₂ := by
      push_cast
      rw [one_div, mul_inv]
      have := mul_lt_mul_of_pos_left hgt (inv_pos.mpr hM₂_r)
      field_simp at this ⊢
      linarith
    linarith
  rcases hex_m₂ with ⟨m₂₀, hm₂₀⟩
  let dec₁' : (Fin n → ℝ) → Fin M₁ := fun y => dec₁ (fun i => y i + a * enc₂ m₂₀ i)
  have hdec₁' : Measurable dec₁' := hdec₁.comp (measurable_pi_lambda _ fun i =>
    (measurable_pi_apply i).add measurable_const)
  have hpow_avg : (1 / (Fintype.card (Fin M₁) : ℝ)) * ∑ m₁ : Fin M₁, ∑ i : Fin n, (enc₁ m₁ i) ^ 2 ≤
      (n : ℝ) * P₁ := by
    rw [Fintype.card_fin]
    have hsum : ∑ m₁ : Fin M₁, ∑ i : Fin n, (enc₁ m₁ i) ^ 2 ≤ (M₁ : ℝ) * ((n : ℝ) * P₁) := by
      calc ∑ m₁ : Fin M₁, ∑ i : Fin n, (enc₁ m₁ i) ^ 2
          ≤ ∑ _m₁ : Fin M₁, ((n : ℝ) * P₁) := Finset.sum_le_sum fun m₁ _ => hpow₁ m₁
        _ = (M₁ : ℝ) * ((n : ℝ) * P₁) := by simp
    have hM₁_r : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁_pos
    have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (M₁ : ℝ))
    field_simp at this ⊢
    linarith
  have herr' : (1 / (Fintype.card (Fin M₁) : ℝ)) * ∑ m₁ : Fin M₁,
      (∫⁻ z : Fin n → ℝ,
        if dec₁' (fun i => enc₁ m₁ i + z i) ≠ m₁ then ENNReal.ofReal (gaussianPdfN n 1 z) else 0).toReal ≤ ε := by
    rw [Fintype.card_fin]
    have hsum_eq : (∑ m₁ : Fin M₁,
        (∫⁻ z : Fin n → ℝ,
          if dec₁' (fun i => enc₁ m₁ i + z i) ≠ m₁ then ENNReal.ofReal (gaussianPdfN n 1 z) else 0).toReal) =
        ∑ m₁ : Fin M₁, e₁ m₁ m₂₀ := by
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      congr 2
      ext z
      have heq : (fun i => enc₁ m₁ i + z i + a * enc₂ m₂₀ i) =
          fun i => enc₁ m₁ i + a * enc₂ m₂₀ i + z i := by ext i; ring
      simp only [dec₁', heq]
    rw [hsum_eq]
    exact hm₂₀
  have hconv := awgn_converse_avg_power hP₁ enc₁ dec₁' hdec₁' hpow_avg (by convert herr')
  rw [Fintype.card_fin] at hconv
  have hlogM₁ : (n : ℝ) * R₁ * Real.log 2 - Real.log 2 ≤ Real.log (M₁ : ℝ) := by
    have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := Real.one_le_rpow (by norm_num) (by positivity)
    have hhalf := nat_max_floor_ge_half hpow2
    have hpos : 0 < (2 : ℝ) ^ ((n : ℝ) * R₁) / 2 := by positivity
    have h1 := Real.log_le_log hpos hhalf
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by norm_num)] at h1
    linarith
  have hcap_eq : (n : ℝ) / 2 * Real.log (1 + P₁) = (n : ℝ) * ((1 / 2 : ℝ) * log2 (1 + P₁) * Real.log 2) := by
    unfold log2
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
  rw [hcap_eq] at hconv
  have hmul : (1 - ε) * ((n : ℝ) * R₁ * Real.log 2 - Real.log 2) ≤ (1 - ε) * Real.log (M₁ : ℝ) :=
    mul_le_mul_of_nonneg_left hlogM₁ (by linarith)
  linarith

private lemma gaussianPdf1D_conv_pointwise {a : ℝ} (ha : 1 < a) (z₁ z₂ : ℝ) :
    gaussianPdf1D 1 z₁ * gaussianPdf1D (1 - 1 / a ^ 2) (z₂ - z₁ / a) =
      gaussianPdf1D 1 z₂ * gaussianPdf1D (1 - 1 / a ^ 2) (z₁ - z₂ / a) := by
  have ha0 : a ≠ 0 := by linarith
  have hs : 0 < 1 - 1 / a ^ 2 := by
    have : 1 < a ^ 2 := by nlinarith
    rw [sub_pos, div_lt_one (by positivity)]
    exact this
  unfold gaussianPdf1D
  have hexp : -(z₁ ^ 2) / (2 * 1) + -((z₂ - z₁ / a) ^ 2) / (2 * (1 - 1 / a ^ 2)) =
      -(z₂ ^ 2) / (2 * 1) + -((z₁ - z₂ / a) ^ 2) / (2 * (1 - 1 / a ^ 2)) := by
    have hne : 1 - 1 / a ^ 2 ≠ 0 := hs.ne'
    have ha1 : a ^ 2 - 1 ≠ 0 := by nlinarith
    have ha1' : -1 + a ^ 2 ≠ 0 := by nlinarith
    field_simp
    ring
  calc (1 / Real.sqrt (2 * Real.pi * 1)) * Real.exp (-(z₁ ^ 2) / (2 * 1)) *
        ((1 / Real.sqrt (2 * Real.pi * (1 - 1 / a ^ 2))) *
          Real.exp (-((z₂ - z₁ / a) ^ 2) / (2 * (1 - 1 / a ^ 2))))
      = (1 / Real.sqrt (2 * Real.pi * 1)) * (1 / Real.sqrt (2 * Real.pi * (1 - 1 / a ^ 2))) *
          Real.exp (-(z₁ ^ 2) / (2 * 1) + -((z₂ - z₁ / a) ^ 2) / (2 * (1 - 1 / a ^ 2))) := by
        rw [Real.exp_add]; ring
    _ = (1 / Real.sqrt (2 * Real.pi * 1)) * (1 / Real.sqrt (2 * Real.pi * (1 - 1 / a ^ 2))) *
          Real.exp (-(z₂ ^ 2) / (2 * 1) + -((z₁ - z₂ / a) ^ 2) / (2 * (1 - 1 / a ^ 2))) := by
        rw [hexp]
    _ = (1 / Real.sqrt (2 * Real.pi * 1)) * Real.exp (-(z₂ ^ 2) / (2 * 1)) *
        ((1 / Real.sqrt (2 * Real.pi * (1 - 1 / a ^ 2))) *
          Real.exp (-((z₁ - z₂ / a) ^ 2) / (2 * (1 - 1 / a ^ 2)))) := by
        rw [Real.exp_add]; ring

private lemma gaussianPdfN_conv_lintegral {n : ℕ} {a : ℝ} (ha : 1 < a)
    (f : (Fin n → ℝ) → ENNReal) (hf : Measurable f) :
    ∫⁻ z₁ : Fin n → ℝ, ∫⁻ w : Fin n → ℝ,
        ENNReal.ofReal (gaussianPdfN n 1 z₁ * gaussianPdfN n (1 - 1 / a ^ 2) w) *
          f (fun i => z₁ i / a + w i) =
      ∫⁻ z₂ : Fin n → ℝ, ENNReal.ofReal (gaussianPdfN n 1 z₂) * f z₂ := by
  have hs : 0 < 1 - 1 / a ^ 2 := by
    have : 1 < a ^ 2 := by nlinarith
    rw [sub_pos, div_lt_one (by positivity)]
    exact this
  have hstep1 : ∀ z₁ : Fin n → ℝ,
      (∫⁻ w : Fin n → ℝ,
        ENNReal.ofReal (gaussianPdfN n 1 z₁ * gaussianPdfN n (1 - 1 / a ^ 2) w) *
          f (fun i => z₁ i / a + w i)) =
      ∫⁻ z₂ : Fin n → ℝ,
        ENNReal.ofReal (gaussianPdfN n 1 z₁ * gaussianPdfN n (1 - 1 / a ^ 2) (fun i => z₂ i - z₁ i / a)) *
          f z₂ := by
    intro z₁
    let shift : Fin n → ℝ := fun i => z₁ i / a
    have h := MeasureTheory.lintegral_sub_right_eq_self
      (μ := (volume : Measure (Fin n → ℝ)))
      (fun z₂ : Fin n → ℝ =>
        ENNReal.ofReal (gaussianPdfN n 1 z₁ * gaussianPdfN n (1 - 1 / a ^ 2) (fun i => z₂ i - z₁ i / a)) * f z₂)
      (-shift)
    rw [← h]
    congr 1
    ext w
    have h1 : (fun i => (w - -shift) i - z₁ i / a) = w := by ext i; simp [shift]
    have h2 : (w - -shift) = fun i => z₁ i / a + w i := by ext i; simp [shift, add_comm]
    rw [h1, h2]
  simp_rw [hstep1]
  have hmeas_prod : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ENNReal.ofReal (gaussianPdfN n 1 p.1 * gaussianPdfN n (1 - 1 / a ^ 2) (fun i => p.2 i - p.1 i / a)) *
        f p.2) := by
    have hsub : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun i : Fin n => p.2 i - p.1 i / a) :=
      measurable_pi_lambda _ fun i => by fun_prop
    exact ((((measurable_gaussianPdfN n 1).comp measurable_fst).mul
      ((measurable_gaussianPdfN n (1 - 1 / a ^ 2)).comp hsub)).ennreal_ofReal).mul
      (hf.comp measurable_snd)
  rw [MeasureTheory.lintegral_lintegral_swap hmeas_prod.aemeasurable]
  congr 1
  ext z₂
  have hpt : ∀ z₁ : Fin n → ℝ,
      gaussianPdfN n 1 z₁ * gaussianPdfN n (1 - 1 / a ^ 2) (fun i => z₂ i - z₁ i / a) =
        gaussianPdfN n 1 z₂ * gaussianPdfN n (1 - 1 / a ^ 2) (fun i => z₁ i - z₂ i / a) := by
    intro z₁
    unfold gaussianPdfN
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => gaussianPdf1D_conv_pointwise ha (z₁ i) (z₂ i)
  simp_rw [hpt, ENNReal.ofReal_mul (gaussianPdfN_nonneg zero_lt_one z₂), mul_assoc]
  rw [MeasureTheory.lintegral_const_mul _ (by
    have hsub : Measurable (fun z₁ : Fin n → ℝ => fun i : Fin n => z₁ i - z₂ i / a) :=
      measurable_pi_lambda _ fun i => (measurable_pi_apply i).sub measurable_const
    exact (((measurable_gaussianPdfN n (1 - 1 / a ^ 2)).comp hsub).ennreal_ofReal).mul measurable_const)]
  rw [MeasureTheory.lintegral_mul_const _ (by
    have hsub : Measurable (fun z₁ : Fin n → ℝ => fun i : Fin n => z₁ i - z₂ i / a) :=
      measurable_pi_lambda _ fun i => (measurable_pi_apply i).sub measurable_const
    exact ((measurable_gaussianPdfN n (1 - 1 / a ^ 2)).comp hsub).ennreal_ofReal)]
  have hshift2 : (∫⁻ z₁ : Fin n → ℝ,
      ENNReal.ofReal (gaussianPdfN n (1 - 1 / a ^ 2) (fun i => z₁ i - z₂ i / a))) = 1 := by
    change ∫⁻ z₁ : Fin n → ℝ,
      ENNReal.ofReal (gaussianPdfN n (1 - 1 / a ^ 2) (z₁ - fun i => z₂ i / a)) = 1
    rw [MeasureTheory.lintegral_sub_right_eq_self
      (μ := (volume : Measure (Fin n → ℝ)))
      (fun z => ENNReal.ofReal (gaussianPdfN n (1 - 1 / a ^ 2) z)) (fun i => z₂ i / a)]
    exact lintegral_gaussianPdfN hs
  rw [hshift2, one_mul]

private lemma centered_sum_avg_power_le {M₁ M₂ n : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {a P₁ P₂ : ℝ} (enc₁ : Fin M₁ → Fin n → ℝ) (enc₂ : Fin M₂ → Fin n → ℝ)
    (hpow₁ : ∀ m₁, (∑ i : Fin n, (enc₁ m₁ i) ^ 2) ≤ (n : ℝ) * P₁)
    (hpow₂ : ∀ m₂, (∑ i : Fin n, (enc₂ m₂ i) ^ 2) ≤ (n : ℝ) * P₂) :
    let μ₁ : Fin n → ℝ := fun i => (1 / (M₁ : ℝ)) * ∑ m₁ : Fin M₁, enc₁ m₁ i
    let μ₂ : Fin n → ℝ := fun i => (1 / (M₂ : ℝ)) * ∑ m₂ : Fin M₂, enc₂ m₂ i
    let x : Fin M₁ × Fin M₂ → Fin n → ℝ := fun p i => (enc₁ p.1 i - μ₁ i) + a * (enc₂ p.2 i - μ₂ i)
    (1 / (Fintype.card (Fin M₁ × Fin M₂) : ℝ)) * ∑ p : Fin M₁ × Fin M₂, ∑ i : Fin n, (x p i) ^ 2 ≤
      (n : ℝ) * (P₁ + a ^ 2 * P₂) := by
  intro μ₁ μ₂ x
  have hM₁r : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁
  have hM₂r : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast hM₂
  have hzero₁ : ∀ i : Fin n, ∑ m₁ : Fin M₁, (enc₁ m₁ i - μ₁ i) = 0 := by
    intro i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [μ₁]
    field_simp
    ring
  have hzero₂ : ∀ i : Fin n, ∑ m₂ : Fin M₂, (enc₂ m₂ i - μ₂ i) = 0 := by
    intro i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [μ₂]
    field_simp
    ring
  have hvar₁ : ∀ i : Fin n, ∑ m₁ : Fin M₁, (enc₁ m₁ i - μ₁ i) ^ 2 ≤ ∑ m₁ : Fin M₁, (enc₁ m₁ i) ^ 2 := by
    intro i
    have hexp : ∑ m₁ : Fin M₁, (enc₁ m₁ i - μ₁ i) ^ 2 =
        (∑ m₁ : Fin M₁, (enc₁ m₁ i) ^ 2) - (M₁ : ℝ) * (μ₁ i) ^ 2 := by
      have h1 : ∀ m₁ : Fin M₁, (enc₁ m₁ i - μ₁ i) ^ 2 =
          (enc₁ m₁ i) ^ 2 - 2 * μ₁ i * enc₁ m₁ i + (μ₁ i) ^ 2 := fun m₁ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum₁ : ∑ m₁ : Fin M₁, enc₁ m₁ i = (M₁ : ℝ) * μ₁ i := by
        simp only [μ₁]; field_simp
      rw [hsum₁]; ring
    rw [hexp]
    have : 0 ≤ (M₁ : ℝ) * (μ₁ i) ^ 2 := by positivity
    linarith
  have hvar₂ : ∀ i : Fin n, ∑ m₂ : Fin M₂, (enc₂ m₂ i - μ₂ i) ^ 2 ≤ ∑ m₂ : Fin M₂, (enc₂ m₂ i) ^ 2 := by
    intro i
    have hexp : ∑ m₂ : Fin M₂, (enc₂ m₂ i - μ₂ i) ^ 2 =
        (∑ m₂ : Fin M₂, (enc₂ m₂ i) ^ 2) - (M₂ : ℝ) * (μ₂ i) ^ 2 := by
      have h1 : ∀ m₂ : Fin M₂, (enc₂ m₂ i - μ₂ i) ^ 2 =
          (enc₂ m₂ i) ^ 2 - 2 * μ₂ i * enc₂ m₂ i + (μ₂ i) ^ 2 := fun m₂ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum₂ : ∑ m₂ : Fin M₂, enc₂ m₂ i = (M₂ : ℝ) * μ₂ i := by
        simp only [μ₂]; field_simp
      rw [hsum₂]; ring
    rw [hexp]
    have : 0 ≤ (M₂ : ℝ) * (μ₂ i) ^ 2 := by positivity
    linarith
  have hsum_eq : ∑ p : Fin M₁ × Fin M₂, ∑ i : Fin n, (x p i) ^ 2 =
      (M₂ : ℝ) * (∑ i : Fin n, ∑ m₁ : Fin M₁, (enc₁ m₁ i - μ₁ i) ^ 2) +
      (M₁ : ℝ) * a ^ 2 * (∑ i : Fin n, ∑ m₂ : Fin M₂, (enc₂ m₂ i - μ₂ i) ^ 2) := by
    rw [Finset.sum_comm]
    have hcoord : ∀ i : Fin n,
        ∑ p : Fin M₁ × Fin M₂, (x p i) ^ 2 =
          (M₂ : ℝ) * (∑ m₁ : Fin M₁, (enc₁ m₁ i - μ₁ i) ^ 2) +
          (M₁ : ℝ) * a ^ 2 * (∑ m₂ : Fin M₂, (enc₂ m₂ i - μ₂ i) ^ 2) := by
      intro i
      rw [Fintype.sum_prod_type]
      have hsq : ∀ m₁ m₂, (x (m₁, m₂) i) ^ 2 =
          (enc₁ m₁ i - μ₁ i) ^ 2 + a ^ 2 * (enc₂ m₂ i - μ₂ i) ^ 2 +
            2 * a * (enc₁ m₁ i - μ₁ i) * (enc₂ m₂ i - μ₂ i) := fun m₁ m₂ => by simp only [x]; ring
      have hinner : ∀ m₁ : Fin M₁, ∑ m₂ : Fin M₂, (x (m₁, m₂) i) ^ 2 =
          (M₂ : ℝ) * (enc₁ m₁ i - μ₁ i) ^ 2 + a ^ 2 * ∑ m₂ : Fin M₂, (enc₂ m₂ i - μ₂ i) ^ 2 := by
        intro m₁
        simp_rw [hsq, Finset.sum_add_distrib]
        have hcross : ∑ m₂ : Fin M₂, 2 * a * (enc₁ m₁ i - μ₁ i) * (enc₂ m₂ i - μ₂ i) = 0 := by
          rw [← Finset.mul_sum, hzero₂ i, mul_zero]
        rw [hcross, add_zero, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hsum_eq]
  have hbound₁ : ∑ i : Fin n, ∑ m₁ : Fin M₁, (enc₁ m₁ i - μ₁ i) ^ 2 ≤ (M₁ : ℝ) * ((n : ℝ) * P₁) := by
    calc ∑ i : Fin n, ∑ m₁ : Fin M₁, (enc₁ m₁ i - μ₁ i) ^ 2
        ≤ ∑ i : Fin n, ∑ m₁ : Fin M₁, (enc₁ m₁ i) ^ 2 := Finset.sum_le_sum fun i _ => hvar₁ i
      _ = ∑ m₁ : Fin M₁, ∑ i : Fin n, (enc₁ m₁ i) ^ 2 := Finset.sum_comm
      _ ≤ ∑ _m₁ : Fin M₁, ((n : ℝ) * P₁) := Finset.sum_le_sum fun m₁ _ => hpow₁ m₁
      _ = (M₁ : ℝ) * ((n : ℝ) * P₁) := by simp
  have hbound₂ : ∑ i : Fin n, ∑ m₂ : Fin M₂, (enc₂ m₂ i - μ₂ i) ^ 2 ≤ (M₂ : ℝ) * ((n : ℝ) * P₂) := by
    calc ∑ i : Fin n, ∑ m₂ : Fin M₂, (enc₂ m₂ i - μ₂ i) ^ 2
        ≤ ∑ i : Fin n, ∑ m₂ : Fin M₂, (enc₂ m₂ i) ^ 2 := Finset.sum_le_sum fun i _ => hvar₂ i
      _ = ∑ m₂ : Fin M₂, ∑ i : Fin n, (enc₂ m₂ i) ^ 2 := Finset.sum_comm
      _ ≤ ∑ _m₂ : Fin M₂, ((n : ℝ) * P₂) := Finset.sum_le_sum fun m₂ _ => hpow₂ m₂
      _ = (M₂ : ℝ) * ((n : ℝ) * P₂) := by simp
  have htot : (M₂ : ℝ) * (∑ i : Fin n, ∑ m₁ : Fin M₁, (enc₁ m₁ i - μ₁ i) ^ 2) +
      (M₁ : ℝ) * a ^ 2 * (∑ i : Fin n, ∑ m₂ : Fin M₂, (enc₂ m₂ i - μ₂ i) ^ 2) ≤
      ((M₁ * M₂ : ℕ) : ℝ) * ((n : ℝ) * (P₁ + a ^ 2 * P₂)) := by
    push_cast
    have h1 := mul_le_mul_of_nonneg_left hbound₁ hM₂r.le
    have h2 := mul_le_mul_of_nonneg_left hbound₂ (by positivity : (0 : ℝ) ≤ (M₁ : ℝ) * a ^ 2)
    linarith
  have hM₁₂ : (0 : ℝ) < ((M₁ * M₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM₁ hM₂
  have := mul_le_mul_of_nonneg_left htot (by positivity : (0 : ℝ) ≤ 1 / ((M₁ * M₂ : ℕ) : ℝ))
  field_simp at this ⊢
  linarith

private lemma exists_joint_decoder_at_rx1 {M₁ M₂ n : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {a b ε : ℝ} (ha : 1 ≤ a) (hε : 0 < ε)
    (enc₁ : Fin M₁ → Fin n → ℝ) (enc₂ : Fin M₂ → Fin n → ℝ)
    (dec₁ : (Fin n → ℝ) → Fin M₁) (dec₂ : (Fin n → ℝ) → Fin M₂)
    (hdec₁ : Measurable dec₁) (hdec₂ : Measurable dec₂)
    (herr : ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
      (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
        let g₁ := ∏ i : Fin n, gaussianPdf1D 1 (z₁ i)
        let g₂ := ∏ i : Fin n, gaussianPdf1D 1 (z₂ i)
        let y₁ := fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i
        let y₂ := fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i
        if dec₁ y₁ ≠ m₁ ∨ dec₂ y₂ ≠ m₂ then ENNReal.ofReal (g₁ * g₂) else 0).toReal ≤ ε) :
    ∃ dec₁₂ : (Fin n → ℝ) → Fin M₁ × Fin M₂, Measurable dec₁₂ ∧
      ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ p : Fin M₁ × Fin M₂,
        (∫⁻ z₁ : Fin n → ℝ,
          if dec₁₂ (fun i => enc₁ p.1 i + a * enc₂ p.2 i + z₁ i) ≠ p
          then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0).toReal ≤ 3 * ε := by
  have ha0 : a ≠ 0 := by linarith
  let decW : (Fin n → ℝ) → (Fin n → ℝ) → Fin M₁ × Fin M₂ := fun w y₁ =>
    (dec₁ y₁, dec₂ (fun i => b * enc₁ (dec₁ y₁) i + (y₁ i - enc₁ (dec₁ y₁) i) / a + w i))
  have hdecW_meas : ∀ w : Fin n → ℝ, Measurable (decW w) := by
    intro w
    refine Measurable.prodMk hdec₁ (hdec₂.comp (measurable_pi_lambda _ fun i => ?_))
    have henc : Measurable (fun y₁ : Fin n → ℝ => enc₁ (dec₁ y₁) i) :=
      (measurable_of_countable (fun m₁ : Fin M₁ => enc₁ m₁ i)).comp hdec₁
    exact ((measurable_const.mul henc).add (((measurable_pi_apply i).sub henc).div_const a)).add measurable_const
  let e1 : Fin M₁ → Fin M₂ → ENNReal := fun m₁ m₂ =>
    ∫⁻ z₁ : Fin n → ℝ,
      if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁
      then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0
  let e2 : Fin M₁ → Fin M₂ → ENNReal := fun m₁ m₂ =>
    ∫⁻ z₂ : Fin n → ℝ,
      if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
      then ENNReal.ofReal (gaussianPdfN n 1 z₂) else 0
  let icErr : Fin M₁ → Fin M₂ → ENNReal := fun m₁ m₂ =>
    ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
      if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
         dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
      then ENNReal.ofReal (gaussianPdfN n 1 z₁ * gaussianPdfN n 1 z₂) else 0
  have hic_le1 : ∀ m₁ m₂, icErr m₁ m₂ ≤ 1 := by
    intro m₁ m₂
    calc icErr m₁ m₂
        ≤ ∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
            ENNReal.ofReal (gaussianPdfN n 1 z₁ * gaussianPdfN n 1 z₂) :=
          MeasureTheory.lintegral_mono fun z₁ => MeasureTheory.lintegral_mono fun z₂ => by
            split_ifs <;> simp
      _ = 1 := by
          simp_rw [ENNReal.ofReal_mul (gaussianPdfN_nonneg zero_lt_one _),
            MeasureTheory.lintegral_const_mul _ ((measurable_gaussianPdfN n 1).ennreal_ofReal),
            lintegral_gaussianPdfN zero_lt_one, mul_one]
          exact lintegral_gaussianPdfN zero_lt_one
  have he1_le_ic : ∀ m₁ m₂, e1 m₁ m₂ ≤ icErr m₁ m₂ := by
    intro m₁ m₂
    refine MeasureTheory.lintegral_mono fun z₁ => ?_
    by_cases h1 : dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁
    · simp_rw [if_pos h1, if_pos (Or.inl h1),
        ENNReal.ofReal_mul (gaussianPdfN_nonneg zero_lt_one z₁),
        MeasureTheory.lintegral_const_mul _ ((measurable_gaussianPdfN n 1).ennreal_ofReal),
        lintegral_gaussianPdfN zero_lt_one, mul_one]
      exact le_rfl
    · simp_rw [if_neg h1]
      exact zero_le
  have he2_le_ic : ∀ m₁ m₂, e2 m₁ m₂ ≤ icErr m₁ m₂ := by
    intro m₁ m₂
    have hmeas_pair : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + p.1 i) ≠ m₁ ∨
           dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + p.2 i) ≠ m₂
        then ENNReal.ofReal (gaussianPdfN n 1 p.1 * gaussianPdfN n 1 p.2) else 0) := by
      have hs1 : MeasurableSet { p : (Fin n → ℝ) × (Fin n → ℝ) |
          dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + p.1 i) ≠ m₁ } :=
        (hdec₁.comp (measurable_pi_lambda _ fun i =>
          measurable_const.add ((measurable_pi_apply i).comp measurable_fst)) (measurableSet_singleton m₁)).compl
      have hs2 : MeasurableSet { p : (Fin n → ℝ) × (Fin n → ℝ) |
          dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + p.2 i) ≠ m₂ } :=
        (hdec₂.comp (measurable_pi_lambda _ fun i =>
          measurable_const.add ((measurable_pi_apply i).comp measurable_snd)) (measurableSet_singleton m₂)).compl
      exact Measurable.ite (hs1.union hs2)
        ((((measurable_gaussianPdfN n 1).comp measurable_fst).mul
          ((measurable_gaussianPdfN n 1).comp measurable_snd)).ennreal_ofReal) measurable_const
    have hswap : icErr m₁ m₂ = ∫⁻ z₂ : Fin n → ℝ, ∫⁻ z₁ : Fin n → ℝ,
        if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁ ∨
           dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
        then ENNReal.ofReal (gaussianPdfN n 1 z₁ * gaussianPdfN n 1 z₂) else 0 :=
      MeasureTheory.lintegral_lintegral_swap hmeas_pair.aemeasurable
    rw [hswap]
    refine MeasureTheory.lintegral_mono fun z₂ => ?_
    by_cases h2 : dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i) ≠ m₂
    · simp_rw [if_pos h2, if_pos (Or.inr h2),
        ENNReal.ofReal_mul (gaussianPdfN_nonneg zero_lt_one _),
        MeasureTheory.lintegral_mul_const _ ((measurable_gaussianPdfN n 1).ennreal_ofReal),
        lintegral_gaussianPdfN zero_lt_one, one_mul]
      exact le_rfl
    · simp_rw [if_neg h2]
      exact zero_le
  have hsum_ic : ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, icErr m₁ m₂ ≤
      ENNReal.ofReal (((M₁ * M₂ : ℕ) : ℝ) * ε) := by
    have hM₁₂ : (0 : ℝ) < ((M₁ * M₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM₁ hM₂
    have hreal : ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, (icErr m₁ m₂).toReal ≤ ((M₁ * M₂ : ℕ) : ℝ) * ε := by
      have h := mul_le_mul_of_nonneg_left herr hM₁₂.le
      field_simp at h ⊢
      exact h
    have hfin : ∀ m₁ m₂, icErr m₁ m₂ ≠ ⊤ := fun m₁ m₂ =>
      ne_of_lt (lt_of_le_of_lt (hic_le1 m₁ m₂) ENNReal.one_lt_top)
    calc ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, icErr m₁ m₂
        = ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ENNReal.ofReal (icErr m₁ m₂).toReal := by
          refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
          exact (ENNReal.ofReal_toReal (hfin m₁ m₂)).symm
      _ = ENNReal.ofReal (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, (icErr m₁ m₂).toReal) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)]
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
      _ ≤ ENNReal.ofReal (((M₁ * M₂ : ℕ) : ℝ) * ε) := ENNReal.ofReal_le_ofReal hreal
  have hpoint : ∀ (w : Fin n → ℝ) (m₁ : Fin M₁) (m₂ : Fin M₂) (z₁ : Fin n → ℝ),
      (if decW w (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ (m₁, m₂)
       then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0) ≤
      (if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁
       then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0) +
      (if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / a + w i)) ≠ m₂
       then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0) := by
    intro w m₁ m₂ z₁
    by_cases h1 : dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) = m₁
    · have harg : (fun i => b * enc₁ m₁ i +
          ((enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) - enc₁ m₁ i) / a + w i) =
          fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / a + w i) := by
        ext i; field_simp; ring
      have hne : (decW w (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ (m₁, m₂)) ↔
          (dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / a + w i)) ≠ m₂) := by
        simp only [decW, h1, harg, ne_eq, Prod.mk.injEq, true_and]
      simp only [hne, h1, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      exact le_rfl
    · simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte]
      split_ifs <;> simp
  rcases eq_or_lt_of_le ha with rfl | ha_gt
  · refine ⟨decW 0, hdecW_meas 0, ?_⟩
    have hsum_le : ∑ p : Fin M₁ × Fin M₂,
        (∫⁻ z₁ : Fin n → ℝ,
          if decW 0 (fun i => enc₁ p.1 i + 1 * enc₂ p.2 i + z₁ i) ≠ p
          then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0) ≤
        ENNReal.ofReal (((M₁ * M₂ : ℕ) : ℝ) * (2 * ε)) := by
      have hpair : ∀ (m₁ : Fin M₁) (m₂ : Fin M₂),
          (∫⁻ z₁ : Fin n → ℝ,
            if decW 0 (fun i => enc₁ m₁ i + 1 * enc₂ m₂ i + z₁ i) ≠ (m₁, m₂)
            then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0) ≤ e1 m₁ m₂ + e2 m₁ m₂ := by
        intro m₁ m₂
        have hle := MeasureTheory.lintegral_mono (μ := (volume : Measure (Fin n → ℝ))) (hpoint 0 m₁ m₂)
        have hm1 : Measurable (fun z₁ : Fin n → ℝ =>
            if dec₁ (fun i => enc₁ m₁ i + 1 * enc₂ m₂ i + z₁ i) ≠ m₁
            then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0) :=
          Measurable.ite ((hdec₁.comp (measurable_pi_lambda _ fun i =>
            measurable_const.add (measurable_pi_apply i)) (measurableSet_singleton m₁)).compl)
            (measurable_gaussianPdfN n 1).ennreal_ofReal measurable_const
        rw [MeasureTheory.lintegral_add_left hm1] at hle
        have heq2 : (∫⁻ z₁ : Fin n → ℝ,
            if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / 1 + (0 : Fin n → ℝ) i)) ≠ m₂
            then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0) = e2 m₁ m₂ := by
          congr 1; ext z₁
          simp only [Pi.zero_apply, div_one, add_zero]
        rw [heq2] at hle
        exact hle
      rw [Fintype.sum_prod_type]
      calc ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
            (∫⁻ z₁ : Fin n → ℝ,
              if decW 0 (fun i => enc₁ m₁ i + 1 * enc₂ m₂ i + z₁ i) ≠ (m₁, m₂)
              then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0)
          ≤ ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, (e1 m₁ m₂ + e2 m₁ m₂) :=
            Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => hpair m₁ m₂
        _ ≤ ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, (icErr m₁ m₂ + icErr m₁ m₂) :=
            Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ =>
              add_le_add (he1_le_ic m₁ m₂) (he2_le_ic m₁ m₂)
        _ = (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, icErr m₁ m₂) +
            (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, icErr m₁ m₂) := by
            simp_rw [Finset.sum_add_distrib]
        _ ≤ ENNReal.ofReal (((M₁ * M₂ : ℕ) : ℝ) * ε) + ENNReal.ofReal (((M₁ * M₂ : ℕ) : ℝ) * ε) :=
            add_le_add hsum_ic hsum_ic
        _ = ENNReal.ofReal (((M₁ * M₂ : ℕ) : ℝ) * (2 * ε)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    have hM₁₂ : (0 : ℝ) < ((M₁ * M₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM₁ hM₂
    have hfin_p : ∀ p : Fin M₁ × Fin M₂,
        (∫⁻ z₁ : Fin n → ℝ,
          if decW 0 (fun i => enc₁ p.1 i + 1 * enc₂ p.2 i + z₁ i) ≠ p
          then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0) ≠ ⊤ := fun p => by
      refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
      calc _ ≤ ∫⁻ z₁ : Fin n → ℝ, ENNReal.ofReal (gaussianPdfN n 1 z₁) :=
            MeasureTheory.lintegral_mono fun z₁ => by split_ifs <;> simp
        _ = 1 := lintegral_gaussianPdfN zero_lt_one
    have htoReal : ∑ p : Fin M₁ × Fin M₂,
        (∫⁻ z₁ : Fin n → ℝ,
          if decW 0 (fun i => enc₁ p.1 i + 1 * enc₂ p.2 i + z₁ i) ≠ p
          then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0).toReal ≤
        ((M₁ * M₂ : ℕ) : ℝ) * (2 * ε) := by
      rw [← ENNReal.toReal_sum (fun p _ => hfin_p p)]
      calc _ ≤ (ENNReal.ofReal (((M₁ * M₂ : ℕ) : ℝ) * (2 * ε))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_le
        _ = ((M₁ * M₂ : ℕ) : ℝ) * (2 * ε) := ENNReal.toReal_ofReal (by positivity)
    have hdiv := mul_le_mul_of_nonneg_left htoReal (by positivity : (0 : ℝ) ≤ 1 / ((M₁ * M₂ : ℕ) : ℝ))
    field_simp at hdiv ⊢
    nlinarith
  · have hs : 0 < 1 - 1 / a ^ 2 := by
      have : 1 < a ^ 2 := by nlinarith
      rw [sub_pos, div_lt_one (by positivity)]
      exact this
    let errW : (Fin n → ℝ) → ENNReal := fun w =>
      ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
        ∫⁻ z₁ : Fin n → ℝ,
          if decW w (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ (m₁, m₂)
          then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0
    have havgW : ∫⁻ w : Fin n → ℝ,
        ENNReal.ofReal (gaussianPdfN n (1 - 1 / a ^ 2) w) * errW w ≤
        ENNReal.ofReal (((M₁ * M₂ : ℕ) : ℝ) * (2 * ε)) := by
      have hterm_le : ∀ m₁ m₂,
          ∫⁻ w : Fin n → ℝ, ENNReal.ofReal (gaussianPdfN n (1 - 1 / a ^ 2) w) *
            (∫⁻ z₁ : Fin n → ℝ,
              if decW w (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ (m₁, m₂)
              then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0) ≤
          icErr m₁ m₂ + icErr m₁ m₂ := by
        intro m₁ m₂
        have hstep1 : ∀ w : Fin n → ℝ,
            ENNReal.ofReal (gaussianPdfN n (1 - 1 / a ^ 2) w) *
              (∫⁻ z₁ : Fin n → ℝ,
                if decW w (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ (m₁, m₂)
                then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0) ≤
            ENNReal.ofReal (gaussianPdfN n (1 - 1 / a ^ 2) w) * e1 m₁ m₂ +
            ∫⁻ z₁ : Fin n → ℝ,
              ENNReal.ofReal (gaussianPdfN n 1 z₁ * gaussianPdfN n (1 - 1 / a ^ 2) w) *
                (if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / a + w i)) ≠ m₂ then 1 else 0) := by
          intro w
          have hle := MeasureTheory.lintegral_mono (μ := (volume : Measure (Fin n → ℝ))) (hpoint w m₁ m₂)
          have hm1 : Measurable (fun z₁ : Fin n → ℝ =>
              if dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ m₁
              then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0) :=
            Measurable.ite ((hdec₁.comp (measurable_pi_lambda _ fun i =>
              measurable_const.add (measurable_pi_apply i)) (measurableSet_singleton m₁)).compl)
              (measurable_gaussianPdfN n 1).ennreal_ofReal measurable_const
          rw [MeasureTheory.lintegral_add_left hm1] at hle
          calc ENNReal.ofReal (gaussianPdfN n (1 - 1 / a ^ 2) w) * _
              ≤ ENNReal.ofReal (gaussianPdfN n (1 - 1 / a ^ 2) w) *
                  (e1 m₁ m₂ + ∫⁻ z₁ : Fin n → ℝ,
                    if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / a + w i)) ≠ m₂
                    then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0) :=
                mul_le_mul' le_rfl hle
            _ = ENNReal.ofReal (gaussianPdfN n (1 - 1 / a ^ 2) w) * e1 m₁ m₂ +
                ENNReal.ofReal (gaussianPdfN n (1 - 1 / a ^ 2) w) *
                  (∫⁻ z₁ : Fin n → ℝ,
                    if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / a + w i)) ≠ m₂
                    then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0) := mul_add _ _ _
            _ = ENNReal.ofReal (gaussianPdfN n (1 - 1 / a ^ 2) w) * e1 m₁ m₂ +
                ∫⁻ z₁ : Fin n → ℝ,
                  ENNReal.ofReal (gaussianPdfN n 1 z₁ * gaussianPdfN n (1 - 1 / a ^ 2) w) *
                    (if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / a + w i)) ≠ m₂ then 1 else 0) := by
                congr 1
                have hm2 : Measurable (fun z₁ : Fin n → ℝ =>
                    if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / a + w i)) ≠ m₂
                    then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0) :=
                  Measurable.ite ((hdec₂.comp (measurable_pi_lambda _ fun i => by fun_prop)
                    (measurableSet_singleton m₂)).compl)
                    (measurable_gaussianPdfN n 1).ennreal_ofReal measurable_const
                rw [← MeasureTheory.lintegral_const_mul _ hm2]
                congr 1
                ext z₁
                rw [ENNReal.ofReal_mul (gaussianPdfN_nonneg zero_lt_one z₁)]
                split_ifs <;> simp [mul_comm]
        have hconv_meas : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
            ENNReal.ofReal (gaussianPdfN n 1 p.2 * gaussianPdfN n (1 - 1 / a ^ 2) p.1) *
              (if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (p.2 i / a + p.1 i)) ≠ m₂ then 1 else 0)) := by
          have hs2 : MeasurableSet { p : (Fin n → ℝ) × (Fin n → ℝ) |
              dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (p.2 i / a + p.1 i)) ≠ m₂ } :=
            (hdec₂.comp (measurable_pi_lambda _ fun i =>
              measurable_const.add ((((measurable_pi_apply i).comp measurable_snd).div_const a).add
                ((measurable_pi_apply i).comp measurable_fst))) (measurableSet_singleton m₂)).compl
          exact ((((measurable_gaussianPdfN n 1).comp measurable_snd).mul
            ((measurable_gaussianPdfN n (1 - 1 / a ^ 2)).comp measurable_fst)).ennreal_ofReal).mul
            (Measurable.ite hs2 measurable_const measurable_const)
        have hpart2 : (∫⁻ w : Fin n → ℝ, ∫⁻ z₁ : Fin n → ℝ,
            ENNReal.ofReal (gaussianPdfN n 1 z₁ * gaussianPdfN n (1 - 1 / a ^ 2) w) *
              (if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / a + w i)) ≠ m₂ then 1 else 0)) =
            e2 m₁ m₂ := by
          rw [MeasureTheory.lintegral_lintegral_swap hconv_meas.aemeasurable]
          have hf_meas : Measurable (fun u : Fin n → ℝ =>
              if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + u i) ≠ m₂ then (1 : ENNReal) else 0) :=
            Measurable.ite ((hdec₂.comp (measurable_pi_lambda _ fun i =>
              measurable_const.add (measurable_pi_apply i)) (measurableSet_singleton m₂)).compl)
              measurable_const measurable_const
          rw [gaussianPdfN_conv_lintegral ha_gt _ hf_meas]
          congr 1; ext z₂; split_ifs <;> simp
        calc ∫⁻ w : Fin n → ℝ, ENNReal.ofReal (gaussianPdfN n (1 - 1 / a ^ 2) w) * _
            ≤ ∫⁻ w : Fin n → ℝ, (ENNReal.ofReal (gaussianPdfN n (1 - 1 / a ^ 2) w) * e1 m₁ m₂ +
                ∫⁻ z₁ : Fin n → ℝ,
                  ENNReal.ofReal (gaussianPdfN n 1 z₁ * gaussianPdfN n (1 - 1 / a ^ 2) w) *
                    (if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / a + w i)) ≠ m₂ then 1 else 0)) :=
              MeasureTheory.lintegral_mono hstep1
          _ = (∫⁻ w : Fin n → ℝ, ENNReal.ofReal (gaussianPdfN n (1 - 1 / a ^ 2) w) * e1 m₁ m₂) +
              (∫⁻ w : Fin n → ℝ, ∫⁻ z₁ : Fin n → ℝ,
                ENNReal.ofReal (gaussianPdfN n 1 z₁ * gaussianPdfN n (1 - 1 / a ^ 2) w) *
                  (if dec₂ (fun i => b * enc₁ m₁ i + enc₂ m₂ i + (z₁ i / a + w i)) ≠ m₂ then 1 else 0)) :=
              MeasureTheory.lintegral_add_left
                (((measurable_gaussianPdfN n (1 - 1 / a ^ 2)).ennreal_ofReal).mul measurable_const) _
          _ = e1 m₁ m₂ + e2 m₁ m₂ := by
              rw [MeasureTheory.lintegral_mul_const _ (measurable_gaussianPdfN n (1 - 1 / a ^ 2)).ennreal_ofReal,
                lintegral_gaussianPdfN hs, one_mul, hpart2]
          _ ≤ icErr m₁ m₂ + icErr m₁ m₂ := add_le_add (he1_le_ic m₁ m₂) (he2_le_ic m₁ m₂)
      have hm_inner : ∀ m₁ m₂, Measurable (fun w : Fin n → ℝ =>
          ENNReal.ofReal (gaussianPdfN n (1 - 1 / a ^ 2) w) *
            (∫⁻ z₁ : Fin n → ℝ,
              if decW w (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ (m₁, m₂)
              then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0)) := by
        intro m₁ m₂
        have hjoint : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
            decW p.1 (fun i => enc₁ m₁ i + a * enc₂ m₂ i + p.2 i)) := by
          have hy₁ : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
              fun i : Fin n => enc₁ m₁ i + a * enc₂ m₂ i + p.2 i) :=
            measurable_pi_lambda _ fun i => measurable_const.add ((measurable_pi_apply i).comp measurable_snd)
          have hd1 : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
              dec₁ (fun i => enc₁ m₁ i + a * enc₂ m₂ i + p.2 i)) := hdec₁.comp hy₁
          refine Measurable.prodMk hd1 (hdec₂.comp (measurable_pi_lambda _ fun i => ?_))
          have henc : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
              enc₁ (dec₁ (fun j => enc₁ m₁ j + a * enc₂ m₂ j + p.2 j)) i) :=
            (measurable_of_countable (fun m => enc₁ m i)).comp hd1
          exact ((measurable_const.mul henc).add
            ((((measurable_pi_apply i).comp hy₁).sub henc).div_const a)).add
            ((measurable_pi_apply i).comp measurable_fst)
        have hite : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
            if decW p.1 (fun i => enc₁ m₁ i + a * enc₂ m₂ i + p.2 i) ≠ (m₁, m₂)
            then ENNReal.ofReal (gaussianPdfN n 1 p.2) else 0) :=
          Measurable.ite (hjoint (measurableSet_singleton (m₁, m₂))).compl
            (((measurable_gaussianPdfN n 1).comp measurable_snd).ennreal_ofReal) measurable_const
        exact ((measurable_gaussianPdfN n (1 - 1 / a ^ 2)).ennreal_ofReal).mul hite.lintegral_prod_right'
      have hdist : (fun w : Fin n → ℝ => ENNReal.ofReal (gaussianPdfN n (1 - 1 / a ^ 2) w) * errW w) =
          fun w => ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
            ENNReal.ofReal (gaussianPdfN n (1 - 1 / a ^ 2) w) *
              (∫⁻ z₁ : Fin n → ℝ,
                if decW w (fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i) ≠ (m₁, m₂)
                then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0) := by
        ext w; simp only [errW, Finset.mul_sum]
      rw [hdist, MeasureTheory.lintegral_finset_sum _ fun m₁ _ => Finset.measurable_sum _ fun m₂ _ => hm_inner m₁ m₂]
      calc ∑ m₁ : Fin M₁, ∫⁻ w : Fin n → ℝ, ∑ m₂ : Fin M₂, _
          = ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∫⁻ w : Fin n → ℝ, _ := by
            refine Finset.sum_congr rfl fun m₁ _ => ?_
            exact MeasureTheory.lintegral_finset_sum _ fun m₂ _ => hm_inner m₁ m₂
        _ ≤ ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, (icErr m₁ m₂ + icErr m₁ m₂) :=
            Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => hterm_le m₁ m₂
        _ = (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, icErr m₁ m₂) +
            (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, icErr m₁ m₂) := by
            simp_rw [Finset.sum_add_distrib]
        _ ≤ ENNReal.ofReal (((M₁ * M₂ : ℕ) : ℝ) * ε) + ENNReal.ofReal (((M₁ * M₂ : ℕ) : ℝ) * ε) :=
            add_le_add hsum_ic hsum_ic
        _ = ENNReal.ofReal (((M₁ * M₂ : ℕ) : ℝ) * (2 * ε)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    have hex_w : ∃ w : Fin n → ℝ, errW w ≤ ENNReal.ofReal (((M₁ * M₂ : ℕ) : ℝ) * (3 * ε)) := by
      by_contra hall
      push_neg at hall
      have hge : ENNReal.ofReal (((M₁ * M₂ : ℕ) : ℝ) * (3 * ε)) ≤
          ∫⁻ w : Fin n → ℝ, ENNReal.ofReal (gaussianPdfN n (1 - 1 / a ^ 2) w) * errW w := by
        calc ENNReal.ofReal (((M₁ * M₂ : ℕ) : ℝ) * (3 * ε))
            = (∫⁻ w : Fin n → ℝ, ENNReal.ofReal (gaussianPdfN n (1 - 1 / a ^ 2) w)) *
                ENNReal.ofReal (((M₁ * M₂ : ℕ) : ℝ) * (3 * ε)) := by
              rw [lintegral_gaussianPdfN hs, one_mul]
          _ = ∫⁻ w : Fin n → ℝ, ENNReal.ofReal (gaussianPdfN n (1 - 1 / a ^ 2) w) *
                ENNReal.ofReal (((M₁ * M₂ : ℕ) : ℝ) * (3 * ε)) := by
              rw [MeasureTheory.lintegral_mul_const _ (measurable_gaussianPdfN n (1 - 1 / a ^ 2)).ennreal_ofReal]
          _ ≤ ∫⁻ w : Fin n → ℝ, ENNReal.ofReal (gaussianPdfN n (1 - 1 / a ^ 2) w) * errW w :=
              MeasureTheory.lintegral_mono fun w => mul_le_mul' le_rfl (hall w).le
      have hcontr := le_trans hge havgW
      have hM₁₂ : (0 : ℝ) < ((M₁ * M₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM₁ hM₂
      have hlt : ((M₁ * M₂ : ℕ) : ℝ) * (2 * ε) < ((M₁ * M₂ : ℕ) : ℝ) * (3 * ε) := by nlinarith
      exact not_le_of_gt (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hlt) hcontr
    rcases hex_w with ⟨w₀, hw₀⟩
    refine ⟨decW w₀, hdecW_meas w₀, ?_⟩
    have hM₁₂ : (0 : ℝ) < ((M₁ * M₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM₁ hM₂
    have hfin_p : ∀ p : Fin M₁ × Fin M₂,
        (∫⁻ z₁ : Fin n → ℝ,
          if decW w₀ (fun i => enc₁ p.1 i + a * enc₂ p.2 i + z₁ i) ≠ p
          then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0) ≠ ⊤ := fun p => by
      refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
      calc _ ≤ ∫⁻ z₁ : Fin n → ℝ, ENNReal.ofReal (gaussianPdfN n 1 z₁) :=
            MeasureTheory.lintegral_mono fun z₁ => by split_ifs <;> simp
        _ = 1 := lintegral_gaussianPdfN zero_lt_one
    have htoReal : ∑ p : Fin M₁ × Fin M₂,
        (∫⁻ z₁ : Fin n → ℝ,
          if decW w₀ (fun i => enc₁ p.1 i + a * enc₂ p.2 i + z₁ i) ≠ p
          then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0).toReal ≤
        ((M₁ * M₂ : ℕ) : ℝ) * (3 * ε) := by
      rw [← ENNReal.toReal_sum (fun p _ => hfin_p p)]
      have hprod : ∑ p : Fin M₁ × Fin M₂,
          (∫⁻ z₁ : Fin n → ℝ,
            if decW w₀ (fun i => enc₁ p.1 i + a * enc₂ p.2 i + z₁ i) ≠ p
            then ENNReal.ofReal (gaussianPdfN n 1 z₁) else 0) = errW w₀ :=
        Fintype.sum_prod_type _
      rw [hprod]
      calc (errW w₀).toReal ≤ (ENNReal.ofReal (((M₁ * M₂ : ℕ) : ℝ) * (3 * ε))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hw₀
        _ = ((M₁ * M₂ : ℕ) : ℝ) * (3 * ε) := ENNReal.toReal_ofReal (by positivity)
    have hdiv := mul_le_mul_of_nonneg_left htoReal (by positivity : (0 : ℝ) ≤ 1 / ((M₁ * M₂ : ℕ) : ℝ))
    field_simp at hdiv ⊢
    nlinarith

private lemma sum_rate_le_cap1 {a b P₁ P₂ R₁ R₂ : ℝ} (ha : 1 ≤ a) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hach : InGaussianICAchievable a b P₁ P₂ R₁ R₂) :
    R₁ + R₂ ≤ (1 / 2 : ℝ) * log2 (1 + P₁ + a ^ 2 * P₂) := by
  rcases hach with ⟨hR₁, hR₂, hcode⟩
  apply rate_le_of_eventually_bound (c := Real.log 4) (Real.log_nonneg (by norm_num))
  intro ε hε hε1
  rcases hcode (ε / 3) (by positivity) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
  set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
  rcases hN n hn with ⟨enc₁, enc₂, dec₁, dec₂, hdec₁, hdec₂, hpow₁, hpow₂, herr⟩
  have hM₁_pos : 0 < M₁ := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
  have hM₂_pos : 0 < M₂ := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
  letI : Nonempty (Fin M₁ × Fin M₂) := ⟨(⟨0, hM₁_pos⟩, ⟨0, hM₂_pos⟩)⟩
  rcases exists_joint_decoder_at_rx1 hM₁_pos hM₂_pos ha (by positivity : 0 < ε / 3)
    enc₁ enc₂ dec₁ dec₂ hdec₁ hdec₂ herr with ⟨dec₁₂, hdec₁₂, herr₁₂⟩
  let μ₁ : Fin n → ℝ := fun i => (1 / (M₁ : ℝ)) * ∑ m₁ : Fin M₁, enc₁ m₁ i
  let μ₂ : Fin n → ℝ := fun i => (1 / (M₂ : ℝ)) * ∑ m₂ : Fin M₂, enc₂ m₂ i
  let x : Fin M₁ × Fin M₂ → Fin n → ℝ := fun p i => (enc₁ p.1 i - μ₁ i) + a * (enc₂ p.2 i - μ₂ i)
  let dec' : (Fin n → ℝ) → Fin M₁ × Fin M₂ := fun y => dec₁₂ (fun i => y i + (μ₁ i + a * μ₂ i))
  have hdec' : Measurable dec' := hdec₁₂.comp (measurable_pi_lambda _ fun i =>
    (measurable_pi_apply i).add measurable_const)
  have hpow_avg := centered_sum_avg_power_le hM₁_pos hM₂_pos (a := a) enc₁ enc₂ hpow₁ hpow₂
  have herr' : (1 / (Fintype.card (Fin M₁ × Fin M₂) : ℝ)) * ∑ p : Fin M₁ × Fin M₂,
      (∫⁻ z : Fin n → ℝ,
        if dec' (fun i => x p i + z i) ≠ p then ENNReal.ofReal (gaussianPdfN n 1 z) else 0).toReal ≤ ε := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hshift : ∀ p : Fin M₁ × Fin M₂, ∀ z : Fin n → ℝ,
        dec' (fun i => x p i + z i) = dec₁₂ (fun i => enc₁ p.1 i + a * enc₂ p.2 i + z i) := by
      intro p z
      dsimp only [dec']
      congr 1; ext i; simp only [x]; ring
    simp_rw [hshift]
    have h3 : 3 * (ε / 3) = ε := by ring
    rw [← h3]
    simpa [Nat.cast_mul] using herr₁₂
  have hP_pos : 0 < P₁ + a ^ 2 * P₂ := by positivity
  have hconv := awgn_converse_avg_power hP_pos x dec' hdec' hpow_avg (by convert herr')
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hconv
  have hlogM : (n : ℝ) * (R₁ + R₂) * Real.log 2 - Real.log 4 ≤ Real.log ((M₁ * M₂ : ℕ) : ℝ) := by
    have hpow2₁ : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := Real.one_le_rpow (by norm_num) (by positivity)
    have hpow2₂ : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) := Real.one_le_rpow (by norm_num) (by positivity)
    have h1 := nat_max_floor_ge_half hpow2₁
    have h2 := nat_max_floor_ge_half hpow2₂
    have hprod : (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂)) / 4 ≤ ((M₁ * M₂ : ℕ) : ℝ) := by
      have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hrpow : (2 : ℝ) ^ ((n : ℝ) * R₁) * (2 : ℝ) ^ ((n : ℝ) * R₂) =
          (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      push_cast
      linarith [show (2 : ℝ) ^ ((n : ℝ) * R₁) / 2 * ((2 : ℝ) ^ ((n : ℝ) * R₂) / 2) =
        (2 : ℝ) ^ ((n : ℝ) * (R₁ + R₂)) / 4 by rw [← hrpow]; ring]
    have hlog := Real.log_le_log (by positivity) hprod
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by norm_num)] at hlog
    linarith
  have hcap_eq : (n : ℝ) / 2 * Real.log (1 + (P₁ + a ^ 2 * P₂)) =
      (n : ℝ) * ((1 / 2 : ℝ) * log2 (1 + P₁ + a ^ 2 * P₂) * Real.log 2) := by
    unfold log2
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hadd : 1 + (P₁ + a ^ 2 * P₂) = 1 + P₁ + a ^ 2 * P₂ := by ring
    rw [hadd]
    field_simp
  rw [hcap_eq] at hconv
  have hmul : (1 - ε) * ((n : ℝ) * (R₁ + R₂) * Real.log 2 - Real.log 4) ≤
      (1 - ε) * Real.log ((M₁ * M₂ : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hlogM (by linarith)
  linarith

private lemma achievable_swap {a b P₁ P₂ R₁ R₂ : ℝ}
    (hach : InGaussianICAchievable a b P₁ P₂ R₁ R₂) :
    InGaussianICAchievable b a P₂ P₁ R₂ R₁ := by
  rcases hach with ⟨hR₁, hR₂, hcode⟩
  refine ⟨hR₂, hR₁, fun ε hε => ?_⟩
  rcases hcode ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
  set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
  rcases hN n hn with ⟨enc₁, enc₂, dec₁, dec₂, hdec₁, hdec₂, hpow₁, hpow₂, herr⟩
  refine ⟨enc₂, enc₁, dec₂, dec₁, hdec₂, hdec₁, hpow₂, hpow₁, ?_⟩
  have hswap_int : ∀ (m₂ : Fin M₂) (m₁ : Fin M₁),
      (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
        let g₁ := ∏ i : Fin n, gaussianPdf1D 1 (z₁ i)
        let g₂ := ∏ i : Fin n, gaussianPdf1D 1 (z₂ i)
        let y₁ := fun i => enc₂ m₂ i + b * enc₁ m₁ i + z₁ i
        let y₂ := fun i => a * enc₂ m₂ i + enc₁ m₁ i + z₂ i
        if dec₂ y₁ ≠ m₂ ∨ dec₁ y₂ ≠ m₁ then ENNReal.ofReal (g₁ * g₂) else 0) =
      (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
        let g₁ := ∏ i : Fin n, gaussianPdf1D 1 (z₁ i)
        let g₂ := ∏ i : Fin n, gaussianPdf1D 1 (z₂ i)
        let y₁ := fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i
        let y₂ := fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i
        if dec₁ y₁ ≠ m₁ ∨ dec₂ y₂ ≠ m₂ then ENNReal.ofReal (g₁ * g₂) else 0) := by
    intro m₂ m₁
    have hmeas : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        if dec₂ (fun i => enc₂ m₂ i + b * enc₁ m₁ i + p.1 i) ≠ m₂ ∨
           dec₁ (fun i => a * enc₂ m₂ i + enc₁ m₁ i + p.2 i) ≠ m₁
        then ENNReal.ofReal (gaussianPdfN n 1 p.1 * gaussianPdfN n 1 p.2) else 0) := by
      have hs1 : MeasurableSet { p : (Fin n → ℝ) × (Fin n → ℝ) |
          dec₂ (fun i => enc₂ m₂ i + b * enc₁ m₁ i + p.1 i) ≠ m₂ } :=
        (hdec₂.comp (measurable_pi_lambda _ fun i =>
          measurable_const.add ((measurable_pi_apply i).comp measurable_fst)) (measurableSet_singleton m₂)).compl
      have hs2 : MeasurableSet { p : (Fin n → ℝ) × (Fin n → ℝ) |
          dec₁ (fun i => a * enc₂ m₂ i + enc₁ m₁ i + p.2 i) ≠ m₁ } :=
        (hdec₁.comp (measurable_pi_lambda _ fun i =>
          measurable_const.add ((measurable_pi_apply i).comp measurable_snd)) (measurableSet_singleton m₁)).compl
      exact Measurable.ite (hs1.union hs2)
        ((((measurable_gaussianPdfN n 1).comp measurable_fst).mul
          ((measurable_gaussianPdfN n 1).comp measurable_snd)).ennreal_ofReal) measurable_const
    rw [MeasureTheory.lintegral_lintegral_swap hmeas.aemeasurable]
    congr 1; ext z₁; congr 1; ext z₂
    have hy1 : (fun i => a * enc₂ m₂ i + enc₁ m₁ i + z₁ i) = fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i := by
      ext i; ring
    have hy2 : (fun i => enc₂ m₂ i + b * enc₁ m₁ i + z₂ i) = fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i := by
      ext i; ring
    simp only [hy1, hy2, or_comm, mul_comm (∏ i : Fin n, gaussianPdf1D 1 (z₂ i))]
  have hsum_eq : (∑ m₂ : Fin M₂, ∑ m₁ : Fin M₁,
      (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
        let g₁ := ∏ i : Fin n, gaussianPdf1D 1 (z₁ i)
        let g₂ := ∏ i : Fin n, gaussianPdf1D 1 (z₂ i)
        let y₁ := fun i => enc₂ m₂ i + b * enc₁ m₁ i + z₁ i
        let y₂ := fun i => a * enc₂ m₂ i + enc₁ m₁ i + z₂ i
        if dec₂ y₁ ≠ m₂ ∨ dec₁ y₂ ≠ m₁ then ENNReal.ofReal (g₁ * g₂) else 0).toReal) =
      ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
      (∫⁻ z₁ : Fin n → ℝ, ∫⁻ z₂ : Fin n → ℝ,
        let g₁ := ∏ i : Fin n, gaussianPdf1D 1 (z₁ i)
        let g₂ := ∏ i : Fin n, gaussianPdf1D 1 (z₂ i)
        let y₁ := fun i => enc₁ m₁ i + a * enc₂ m₂ i + z₁ i
        let y₂ := fun i => b * enc₁ m₁ i + enc₂ m₂ i + z₂ i
        if dec₁ y₁ ≠ m₁ ∨ dec₂ y₂ ≠ m₂ then ENNReal.ofReal (g₁ * g₂) else 0).toReal := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
    rw [hswap_int m₂ m₁]
  dsimp only
  rw [hsum_eq, mul_comm M₂ M₁]
  exact herr

private lemma cap_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (1 / 2 : ℝ) * log2 (1 + x) ≤ (1 / 2 : ℝ) * log2 (1 + y) := by
  unfold log2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (1 + x) ≤ Real.log (1 + y) := Real.log_le_log (by linarith) (by linarith)
  have hdiv : Real.log (1 + x) / Real.log 2 ≤ Real.log (1 + y) / Real.log 2 :=
    div_le_div_of_nonneg_right hlog hlog2.le
  linarith

end GaussianICStrongConverse

theorem OMA.solution : OMA.R_itp_gaussian_interference_channel_R4.H2 := by
  intro a b P₁ P₂ ha hb hP₁ hP₂ p hp
  apply subset_closure
  show InGaussianHKRegion a b P₁ P₂ p.1 p.2
  have hR₁_le := GaussianICStrongConverse.rate1_le_cap hP₁ hp
  have hR₂_le := GaussianICStrongConverse.rate1_le_cap hP₂ (GaussianICStrongConverse.achievable_swap hp)
  have hsum₁ := GaussianICStrongConverse.sum_rate_le_cap1 ha hP₁ hP₂ hp
  have hsum₂ := GaussianICStrongConverse.sum_rate_le_cap1 hb hP₂ hP₁
    (GaussianICStrongConverse.achievable_swap hp)
  have hR₁_nn : 0 ≤ p.1 := hp.1
  have hR₂_nn : 0 ≤ p.2 := hp.2.1
  refine ⟨hR₁_nn, hR₂_nn, 1, fun _ => 1, fun _ => P₁, fun _ => 0, fun _ => P₂, fun _ => 0,
    fun _ => zero_le_one, by simp, fun _ => ⟨hP₁.le, le_rfl, hP₂.le, le_rfl⟩,
    by simp, by simp, ?_⟩
  have hcap0 : (1 / 2 : ℝ) * log2 (1 + 0 / (1 + a ^ 2 * 0)) = 0 := by
    simp [log2]
  have hcap0' : (1 / 2 : ℝ) * log2 (1 + 0 / (1 + b ^ 2 * 0)) = 0 := by
    simp [log2]
  have ha1 : 1 ≤ a ^ 2 := by nlinarith
  have hb1 : 1 ≤ b ^ 2 := by nlinarith
  have ha2 : P₂ ≤ a ^ 2 * P₂ := by nlinarith
  have hb2 : P₁ ≤ b ^ 2 * P₁ := by nlinarith
  have hcap_a2 : (1 / 2 : ℝ) * log2 (1 + P₂) ≤ (1 / 2 : ℝ) * log2 (1 + a ^ 2 * P₂) :=
    GaussianICStrongConverse.cap_mono hP₂.le ha2
  have hcap_b2 : (1 / 2 : ℝ) * log2 (1 + P₁) ≤ (1 / 2 : ℝ) * log2 (1 + b ^ 2 * P₁) :=
    GaussianICStrongConverse.cap_mono hP₁.le hb2
  have hsum₂' : p.1 + p.2 ≤ (1 / 2 : ℝ) * log2 (1 + (P₂ + b ^ 2 * P₁)) := by
    have : 1 + P₂ + b ^ 2 * P₁ = 1 + (P₂ + b ^ 2 * P₁) := by ring
    rw [← this]
    linarith [hsum₂]
  have hsum₁' : p.1 + p.2 ≤ (1 / 2 : ℝ) * log2 (1 + (P₁ + a ^ 2 * P₂)) := by
    have : 1 + P₁ + a ^ 2 * P₂ = 1 + (P₁ + a ^ 2 * P₂) := by ring
    rw [← this]
    linarith [hsum₁]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul, mul_zero,
    add_zero, zero_add, div_one, zero_div, log2, Real.log_one, zero_div, mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [log2] using hR₁_le
  · simpa [log2] using hR₂_le
  · simpa [log2] using hsum₁'
  · simpa [log2] using hsum₂'
  · have h1 : p.1 ≤ (1 / 2 : ℝ) * (Real.log (1 + b ^ 2 * P₁) / Real.log 2) := by
      simpa [log2] using le_trans hR₁_le hcap_b2
    have h2 : p.2 ≤ (1 / 2 : ℝ) * (Real.log (1 + a ^ 2 * P₂) / Real.log 2) := by
      simpa [log2] using le_trans hR₂_le hcap_a2
    linarith
  · have h1 : p.1 ≤ (1 / 2 : ℝ) * (Real.log (1 + b ^ 2 * P₁) / Real.log 2) := by
      simpa [log2] using le_trans hR₁_le hcap_b2
    have h12 : p.1 + p.2 ≤ (1 / 2 : ℝ) * (Real.log (1 + (P₁ + a ^ 2 * P₂)) / Real.log 2) := by
      simpa [log2] using hsum₁'
    linarith
  · have h2 : p.2 ≤ (1 / 2 : ℝ) * (Real.log (1 + a ^ 2 * P₂) / Real.log 2) := by
      simpa [log2] using le_trans hR₂_le hcap_a2
    have h12 : p.1 + p.2 ≤ (1 / 2 : ℝ) * (Real.log (1 + (P₂ + b ^ 2 * P₁)) / Real.log 2) := by
      simpa [log2] using hsum₂'
    linarith
