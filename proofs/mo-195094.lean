-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_195094
import Mathlib

open scoped UpperHalfPlane MatrixGroups ComplexConjugate

namespace Mo195094Proof

/-! ### Section 1: Basic SL(2, ℝ) and real Möbius algebra -/

lemma det_eq_one (g : SL(2, ℝ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.prop
  rw [Matrix.det_fin_two] at h
  exact h

lemma inv_00 (g : SL(2, ℝ)) : (g⁻¹ : SL(2, ℝ)) 0 0 = g 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

lemma inv_01 (g : SL(2, ℝ)) : (g⁻¹ : SL(2, ℝ)) 0 1 = -g 0 1 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

lemma inv_10 (g : SL(2, ℝ)) : (g⁻¹ : SL(2, ℝ)) 1 0 = -g 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

lemma inv_11 (g : SL(2, ℝ)) : (g⁻¹ : SL(2, ℝ)) 1 1 = g 0 0 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

lemma coe_mul_inv (P : SL(2, ℝ)) :
    (P : Matrix (Fin 2) (Fin 2) ℝ) * ((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]

lemma coe_inv_mul (P : SL(2, ℝ)) :
    ((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

lemma trace_conj (P g : SL(2, ℝ)) :
    Matrix.trace ((P * g * P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_cycle, coe_inv_mul, Matrix.one_mul]

lemma neg_one_conj_iff (P g : SL(2, ℝ)) :
    ((P * g * P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = -1 ↔
      (g : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
  constructor
  · intro h
    calc (g : Matrix (Fin 2) (Fin 2) ℝ)
        = ((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
            ((P * g * P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
            (P : Matrix (Fin 2) (Fin 2) ℝ) := by
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
          simp only [Matrix.mul_assoc, coe_inv_mul, Matrix.mul_one]
          rw [← Matrix.mul_assoc, coe_inv_mul, Matrix.one_mul]
      _ = ((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * (-1) *
            (P : Matrix (Fin 2) (Fin 2) ℝ) := by rw [h]
      _ = -1 := by rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, coe_inv_mul]
  · intro h
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, h,
      Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, coe_mul_inv]

lemma axis_conj (P g : SL(2, ℝ)) (z : ℍ) :
    z ∈ OMA.S_mo_195094.axis (P * g * P⁻¹) ↔ P⁻¹ • z ∈ OMA.S_mo_195094.axis g := by
  unfold OMA.S_mo_195094.axis
  simp only [Set.mem_ofPred_eq]
  have hstep : ∀ u : ℍ, dist u ((P * g * P⁻¹) • u) = dist (P⁻¹ • u) (g • (P⁻¹ • u)) := by
    intro u
    calc dist u ((P * g * P⁻¹) • u)
        = dist (P⁻¹ • u) (P⁻¹ • ((P * g * P⁻¹) • u)) := (dist_smul P⁻¹ u _).symm
      _ = dist (P⁻¹ • u) ((P⁻¹ * (P * g * P⁻¹)) • u) := by rw [smul_smul]
      _ = dist (P⁻¹ • u) (g • (P⁻¹ • u)) := by simp [mul_assoc, mul_smul]
  constructor
  · intro hz w
    have := hz (P • w)
    rw [hstep, hstep, inv_smul_smul] at this
    exact this
  · intro hz w
    rw [hstep, hstep]
    exact hz (P⁻¹ • w)

def mobDenom (g : SL(2, ℝ)) (t : ℝ) : ℝ := g 1 0 * t + g 1 1

noncomputable def mob (g : SL(2, ℝ)) (t : ℝ) : ℝ := (g 0 0 * t + g 0 1) / mobDenom g t

lemma mobDenom_mul (g h : SL(2, ℝ)) (t : ℝ) (hh : mobDenom h t ≠ 0) :
    mobDenom (g * h) t = mobDenom g (mob h t) * mobDenom h t := by
  simp only [mobDenom, mob, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two] at hh ⊢
  field

lemma mob_mul (g h : SL(2, ℝ)) (t : ℝ) (hh : mobDenom h t ≠ 0) (hg : mobDenom g (mob h t) ≠ 0) :
    mob (g * h) t = mob g (mob h t) := by
  have hgh : mobDenom (g * h) t ≠ 0 := by
    rw [mobDenom_mul g h t hh]
    exact mul_ne_zero hg hh
  rw [mob, mobDenom_mul g h t hh]
  simp only [mob, mobDenom, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two] at hh hg ⊢
  field

lemma mob_sub (g : SL(2, ℝ)) (t s : ℝ) (ht : mobDenom g t ≠ 0) (hs : mobDenom g s ≠ 0) :
    mob g t - mob g s = (t - s) / (mobDenom g t * mobDenom g s) := by
  have hd := det_eq_one g
  simp only [mob, mobDenom] at ht hs ⊢
  rw [div_sub_div _ _ ht hs]
  congr 1
  linear_combination (t - s) * hd

lemma mob_strictMono_of_mul_pos (g : SL(2, ℝ)) {t s : ℝ} (hts : t < s)
    (hpos : 0 < mobDenom g t * mobDenom g s) : mob g t < mob g s := by
  have ht : mobDenom g t ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have hs : mobDenom g s ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have hsub := mob_sub g s t hs ht
  have : 0 < mob g s - mob g t := by
    rw [hsub]
    exact div_pos (sub_pos.mpr hts) (by linarith)
  linarith

lemma mob_inv_cancel (g : SL(2, ℝ)) (t : ℝ) (ht : mobDenom g t ≠ 0) :
    mobDenom g⁻¹ (mob g t) ≠ 0 ∧ mob g⁻¹ (mob g t) = t := by
  have hd := det_eq_one g
  have hden : mobDenom g⁻¹ (mob g t) = 1 / mobDenom g t := by
    simp only [mobDenom, mob, inv_10, inv_11] at ht ⊢
    rw [mul_div_assoc', div_add' _ _ _ ht, div_eq_div_iff ht ht]
    linear_combination (g 1 0 * t + g 1 1) * hd
  refine ⟨by rw [hden]; exact one_div_ne_zero ht, ?_⟩
  rw [mob, hden]
  simp only [mob, mobDenom, inv_00, inv_01] at ht ⊢
  rw [div_div_eq_mul_div, div_one, add_mul, mul_div_assoc', div_mul_cancel₀ _ ht]
  linear_combination t * hd

lemma mob_fix_of_inv_fix (g : SL(2, ℝ)) {t : ℝ} (hd : mobDenom g⁻¹ t ≠ 0) (hfix : mob g⁻¹ t = t) :
    mobDenom g t ≠ 0 ∧ mob g t = t := by
  have h := mob_inv_cancel g⁻¹ t hd
  rw [inv_inv, hfix] at h
  exact h

/-! ### Section 2: Diagonalization, axis formula, and half-disk transformation -/

noncomputable def diagSL (l : ℝ) (hl : l ≠ 0) : SL(2, ℝ) :=
  ⟨!![l, 0; 0, l⁻¹], by rw [Matrix.det_fin_two]; simp [mul_inv_cancel₀ hl]⟩

lemma diagSL_inv (l : ℝ) (hl : l ≠ 0) : (diagSL l hl)⁻¹ = diagSL l⁻¹ (inv_ne_zero hl) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [diagSL]

lemma diagSL_pow (l : ℝ) (hl : l ≠ 0) (n : ℕ) :
    (diagSL l hl) ^ n = diagSL (l ^ n) (pow_ne_zero n hl) := by
  induction n with
  | zero =>
    rw [pow_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagSL]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [diagSL, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    ring

lemma diagSL_smul (l : ℝ) (hl : l ≠ 0) (z : ℍ) :
    (diagSL l hl • z : ℍ).re = l ^ 2 * z.re ∧ (diagSL l hl • z : ℍ).im = l ^ 2 * z.im := by
  have hcoe : ((diagSL l hl • z : ℍ) : ℂ) = ((l ^ 2 : ℝ) : ℂ) * (z : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [diagSL, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Algebra.algebraMap_self, RingHom.id_apply,
      Complex.ofReal_zero, zero_mul, add_zero, zero_add, Complex.ofReal_inv, Complex.ofReal_pow]
    have hlc : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
    field
  constructor
  · have := congr_arg Complex.re hcoe
    rw [UpperHalfPlane.coe_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, UpperHalfPlane.coe_re] at this
    exact this
  · have := congr_arg Complex.im hcoe
    rw [UpperHalfPlane.coe_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, UpperHalfPlane.coe_im] at this
    exact this

lemma axis_diagSL {l : ℝ} (hl : l ≠ 0) (hl2 : l ^ 2 ≠ 1) (z : ℍ) :
    z ∈ OMA.S_mo_195094.axis (diagSL l hl) ↔ z.re = 0 := by
  have hcosh : ∀ w : ℍ, Real.cosh (dist w (diagSL l hl • w)) =
      (1 - l ^ 2) ^ 2 * w.re ^ 2 / (2 * l ^ 2 * w.im ^ 2) + (1 + l ^ 4) / (2 * l ^ 2) := by
    intro w
    rw [UpperHalfPlane.cosh_dist']
    obtain ⟨hre, him⟩ := diagSL_smul l hl w
    rw [hre, him]
    have hw : w.im ≠ 0 := w.im_ne_zero
    field
  have hI : Real.cosh (dist UpperHalfPlane.I (diagSL l hl • UpperHalfPlane.I)) =
      (1 + l ^ 4) / (2 * l ^ 2) := by
    rw [hcosh]
    simp
  have hiff : ∀ u v : ℍ, dist u (diagSL l hl • u) ≤ dist v (diagSL l hl • v) ↔
      Real.cosh (dist u (diagSL l hl • u)) ≤ Real.cosh (dist v (diagSL l hl • v)) := by
    intro u v
    constructor
    · intro h
      exact Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg])
    · intro h
      have h' := Real.cosh_le_cosh.mp h
      rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h'
  unfold OMA.S_mo_195094.axis
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hz
    have hle := (hiff z UpperHalfPlane.I).mp (hz UpperHalfPlane.I)
    rw [hcosh, hI] at hle
    have hnonpos : (1 - l ^ 2) ^ 2 * z.re ^ 2 / (2 * l ^ 2 * z.im ^ 2) ≤ 0 := by linarith
    have hden : 0 < 2 * l ^ 2 * z.im ^ 2 := by positivity
    have hnum : (1 - l ^ 2) ^ 2 * z.re ^ 2 ≤ 0 := by
      rcases div_nonpos_iff.mp hnonpos with ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · exact h
    have hpos : 0 < (1 - l ^ 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hl2.symm)
    have hsq : z.re ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hnum hpos
    nlinarith [sq_nonneg z.re]
  · intro hz w
    rw [hiff, hcosh, hcosh, hz]
    have hnonneg : 0 ≤ (1 - l ^ 2) ^ 2 * w.re ^ 2 / (2 * l ^ 2 * w.im ^ 2) := by positivity
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      zero_add]
    linarith

noncomputable def conjOfTwoFix {u v : ℝ} (huv : v < u) : SL(2, ℝ) :=
  ⟨!![u / √(u - v), v / √(u - v); 1 / √(u - v), 1 / √(u - v)], by
    have hpos : 0 < u - v := sub_pos.mpr huv
    have hsq : √(u - v) ^ 2 = u - v := Real.sq_sqrt hpos.le
    have hne : √(u - v) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp
    linarith⟩

lemma conjOfTwoFix_diag {g : SL(2, ℝ)} {u v : ℝ} (huv : v < u)
    (hu : mobDenom g u ≠ 0 ∧ mob g u = u) (hv : mobDenom g v ≠ 0 ∧ mob g v = v) :
    (conjOfTwoFix huv)⁻¹ * g * conjOfTwoFix huv = diagSL (mobDenom g u) hu.1 := by
  set P := conjOfTwoFix huv
  have hpos : 0 < u - v := sub_pos.mpr huv
  have hu_eq : g 0 0 * u + g 0 1 = u * mobDenom g u := by
    have := hu.2; rw [mob, div_eq_iff hu.1] at this; exact this
  have hv_eq : g 0 0 * v + g 0 1 = v * mobDenom g v := by
    have := hv.2; rw [mob, div_eq_iff hv.1] at this; exact this
  have hprod : mobDenom g u * mobDenom g v = 1 := by
    have hsub := mob_sub g u v hu.1 hv.1
    rw [hu.2, hv.2] at hsub
    have hden : mobDenom g u * mobDenom g v ≠ 0 := mul_ne_zero hu.1 hv.1
    rw [eq_div_iff hden] at hsub
    exact mul_left_cancel₀ hpos.ne' (by linarith)
  have hv_inv : mobDenom g v = (mobDenom g u)⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod
  suffices hgp : g * P = P * diagSL (mobDenom g u) hu.1 by
    calc P⁻¹ * g * P = P⁻¹ * (g * P) := by rw [mul_assoc]
      _ = P⁻¹ * (P * diagSL (mobDenom g u) hu.1) := by rw [hgp]
      _ = diagSL (mobDenom g u) hu.1 := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [P, conjOfTwoFix, diagSL, Matrix.mul_apply, Fin.sum_univ_two]
  · calc g 0 0 * (u / √(u - v)) + g 0 1 * (√(u - v))⁻¹
        = (g 0 0 * u + g 0 1) / √(u - v) := by ring
      _ = u * mobDenom g u / √(u - v) := by rw [hu_eq]
      _ = u / √(u - v) * mobDenom g u := by ring
  · calc g 0 0 * (v / √(u - v)) + g 0 1 * (√(u - v))⁻¹
        = (g 0 0 * v + g 0 1) / √(u - v) := by ring
      _ = v * mobDenom g v / √(u - v) := by rw [hv_eq]
      _ = v / √(u - v) * (mobDenom g u)⁻¹ := by rw [hv_inv]; ring
  · calc g 1 0 * (u / √(u - v)) + g 1 1 * (√(u - v))⁻¹
        = mobDenom g u / √(u - v) := by simp only [mobDenom]; ring
      _ = (√(u - v))⁻¹ * mobDenom g u := by ring
  · calc g 1 0 * (v / √(u - v)) + g 1 1 * (√(u - v))⁻¹
        = mobDenom g v / √(u - v) := by simp only [mobDenom]; ring
      _ = (√(u - v))⁻¹ * (mobDenom g u)⁻¹ := by rw [hv_inv]; ring

lemma diagSL_ne_one_of_conj {g P : SL(2, ℝ)} {l : ℝ} (hl : l ≠ 0)
    (hdiag : P⁻¹ * g * P = diagSL l hl)
    (hne : g ≠ 1 ∧ (g : Matrix (Fin 2) (Fin 2) ℝ) ≠ -1) :
    l ^ 2 ≠ 1 := by
  intro hsq
  rcases sq_eq_one_iff.mp hsq with hl1 | hl1
  · apply hne.1
    have h1 : diagSL l hl = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagSL, hl1]
    rw [h1] at hdiag
    calc g = P * (P⁻¹ * g * P) * P⁻¹ := by group
      _ = P * 1 * P⁻¹ := by rw [hdiag]
      _ = 1 := by group
  · apply hne.2
    have h1 : (diagSL l hl : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagSL, hl1]
    have h2 : ((P⁻¹ * g * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by rw [hdiag, h1]
    exact (neg_one_conj_iff P⁻¹ g).mp (by simpa using h2)

lemma trace_gt_two_of_two_real_fix {g : SL(2, ℝ)} {u v : ℝ} (huv : u ≠ v)
    (hu : mobDenom g u ≠ 0 ∧ mob g u = u) (hv : mobDenom g v ≠ 0 ∧ mob g v = v)
    (hne : g ≠ 1 ∧ (g : Matrix (Fin 2) (Fin 2) ℝ) ≠ -1) :
    2 < |Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ)| := by
  wlog hlt : v < u generalizing u v
  · exact this huv.symm hv hu (lt_of_le_of_ne (not_lt.mp hlt) huv)
  set P := conjOfTwoFix hlt
  have hdiag := conjOfTwoFix_diag hlt hu hv
  have hl : mobDenom g u ≠ 0 := hu.1
  have hl2 : (mobDenom g u) ^ 2 ≠ 1 := diagSL_ne_one_of_conj hl hdiag hne
  have htr : Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ) = mobDenom g u + (mobDenom g u)⁻¹ := by
    have := trace_conj P⁻¹ g
    rw [inv_inv] at this
    rw [← this, hdiag]
    simp [diagSL, Matrix.trace_fin_two]
  rw [htr]
  have hsq : 4 < (mobDenom g u + (mobDenom g u)⁻¹) ^ 2 := by
    have hdiff : (mobDenom g u - (mobDenom g u)⁻¹) ^ 2 > 0 := by
      apply sq_pos_of_ne_zero
      intro h0
      have heq : mobDenom g u = (mobDenom g u)⁻¹ := sub_eq_zero.mp h0
      have : (mobDenom g u) ^ 2 = 1 := by
        calc (mobDenom g u) ^ 2 = mobDenom g u * mobDenom g u := sq _
          _ = mobDenom g u * (mobDenom g u)⁻¹ := by rw [← heq]
          _ = 1 := mul_inv_cancel₀ hl
      exact hl2 this
    have : (mobDenom g u + (mobDenom g u)⁻¹) ^ 2 =
        (mobDenom g u - (mobDenom g u)⁻¹) ^ 2 + 4 * (mobDenom g u * (mobDenom g u)⁻¹) := by ring
    rw [mul_inv_cancel₀ hl, mul_one] at this
    linarith
  nlinarith [sq_abs (mobDenom g u + (mobDenom g u)⁻¹), abs_nonneg (mobDenom g u + (mobDenom g u)⁻¹)]

lemma axis_of_two_real_fix {g : SL(2, ℝ)} {u v : ℝ} (huv : u ≠ v)
    (hu : mobDenom g u ≠ 0 ∧ mob g u = u) (hv : mobDenom g v ≠ 0 ∧ mob g v = v)
    (hne : g ≠ 1 ∧ (g : Matrix (Fin 2) (Fin 2) ℝ) ≠ -1) (z : ℍ) :
    z ∈ OMA.S_mo_195094.axis g ↔ (z.re - u) * (z.re - v) + z.im ^ 2 = 0 := by
  wlog hlt : v < u generalizing u v
  · rw [mul_comm (z.re - u) (z.re - v)]
    exact this huv.symm hv hu (lt_of_le_of_ne (not_lt.mp hlt) huv)
  set P := conjOfTwoFix hlt
  have hdiag := conjOfTwoFix_diag hlt hu hv
  have hl : mobDenom g u ≠ 0 := hu.1
  have hl2 : (mobDenom g u) ^ 2 ≠ 1 := diagSL_ne_one_of_conj hl hdiag hne
  have hax : z ∈ OMA.S_mo_195094.axis g ↔
      P⁻¹ • z ∈ OMA.S_mo_195094.axis (diagSL (mobDenom g u) hl) := by
    rw [← hdiag]
    have hconj := axis_conj P (P⁻¹ * g * P) z
    have heq : P * (P⁻¹ * g * P) * P⁻¹ = g := by group
    rw [heq] at hconj
    exact hconj
  rw [hax, axis_diagSL hl hl2]
  have hpos : 0 < u - v := sub_pos.mpr hlt
  have hne_sq : √(u - v) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hPinv : ((P⁻¹ • z : ℍ) : ℂ) = ((z : ℂ) - v) / (-(z : ℂ) + u) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [inv_00, inv_01, inv_10, inv_11]
    simp only [P, conjOfTwoFix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsc : (√(u - v) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne_sq
    have hden : -(z : ℂ) + (u : ℂ) ≠ 0 := by
      intro h0
      have him := congr_arg Complex.im h0
      simp only [Complex.add_im, Complex.neg_im, UpperHalfPlane.coe_im, Complex.ofReal_im,
        add_zero, Complex.zero_im, neg_eq_zero] at him
      exact z.im_ne_zero him
    push_cast
    field
  have hden_pos : 0 < Complex.normSq (-(z : ℂ) + u) := by
    rw [Complex.normSq_pos]
    intro h0
    have him := congr_arg Complex.im h0
    simp only [Complex.add_im, Complex.neg_im, UpperHalfPlane.coe_im, Complex.ofReal_im,
      add_zero, Complex.zero_im, neg_eq_zero] at him
    exact z.im_ne_zero him
  have hre : (P⁻¹ • z : ℍ).re =
      -((z.re - u) * (z.re - v) + z.im ^ 2) / Complex.normSq (-(z : ℂ) + u) := by
    have := congr_arg Complex.re hPinv
    rw [UpperHalfPlane.coe_re, Complex.div_re] at this
    rw [this]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, sub_zero, add_zero, Complex.normSq_apply]
    field
  rw [hre, div_eq_zero_iff]
  simp only [hden_pos.ne', or_false, neg_eq_zero]

/-! ### Section 3: Half-disk algebraic transformation and height lower bound -/

def inHalfDisk (p q : ℝ) (z : ℍ) : Prop :=
  (z.re - p) * (z.re - q) + z.im ^ 2 ≤ 0

def inOpenHalfDisk (p q : ℝ) (z : ℍ) : Prop :=
  (z.re - p) * (z.re - q) + z.im ^ 2 < 0

lemma sl_denom_ne_zero (g : SL(2, ℝ)) (z : ℍ) : (g 1 0 : ℂ) * z + g 1 1 ≠ 0 := by
  intro h0
  have him := congr_arg Complex.im h0
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, UpperHalfPlane.coe_im, Complex.zero_im] at him
  have hc : g 1 0 = 0 := (mul_eq_zero.mp him).resolve_right z.im_ne_zero
  have hre := congr_arg Complex.re h0
  simp only [hc, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_re,
    Complex.zero_re] at hre
  have hd := det_eq_one g
  rw [hc, hre, mul_zero, mul_zero, sub_zero] at hd
  norm_num at hd

lemma halfDisk_transform (g : SL(2, ℝ)) (p q : ℝ)
    (hp : mobDenom g p ≠ 0) (hq : mobDenom g q ≠ 0) (z : ℍ) :
    ((g • z).re - mob g p) * ((g • z).re - mob g q) + (g • z).im ^ 2 =
      ((z.re - p) * (z.re - q) + z.im ^ 2) /
        (Complex.normSq ((g 1 0 : ℂ) * z + g 1 1) * mobDenom g p * mobDenom g q) := by
  have hd : ((g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0) = 1 := by
    exact_mod_cast det_eq_one g
  have hdz : (g 1 0 : ℂ) * z + g 1 1 ≠ 0 := sl_denom_ne_zero g z
  have hsub : ∀ r : ℝ, mobDenom g r ≠ 0 →
      ((g • z : ℍ) : ℂ) - (mob g r : ℂ) =
        ((z : ℂ) - r) / (((g 1 0 : ℂ) * z + g 1 1) * (mobDenom g r : ℂ)) := by
    intro r hr
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, mob, mobDenom, Complex.ofReal_div,
      Complex.ofReal_add, Complex.ofReal_mul] at hr ⊢
    have hrc : (g 1 0 : ℂ) * r + g 1 1 ≠ 0 := by exact_mod_cast hr
    rw [div_sub_div _ _ hdz hrc]
    congr 1
    linear_combination ((z : ℂ) - r) * hd
  set w1 : ℂ := ((g • z : ℍ) : ℂ) - (mob g p : ℂ)
  set w2 : ℂ := ((g • z : ℍ) : ℂ) - (mob g q : ℂ)
  have hprod : w1 * conj w2 =
      (((z : ℂ) - p) * conj ((z : ℂ) - q)) /
        ((Complex.normSq ((g 1 0 : ℂ) * z + g 1 1) * mobDenom g p * mobDenom g q : ℝ) : ℂ) := by
    dsimp only [w1, w2]
    rw [hsub p hp, hsub q hq, map_div₀, map_mul, Complex.conj_ofReal, div_mul_div_comm]
    have hnorm : ((g 1 0 : ℂ) * z + g 1 1) * conj ((g 1 0 : ℂ) * z + g 1 1) =
        (Complex.normSq ((g 1 0 : ℂ) * z + g 1 1) : ℂ) := Complex.mul_conj _
    push_cast
    rw [← hnorm]
    ring
  have hre := congr_arg Complex.re hprod
  rw [Complex.div_ofReal_re] at hre
  have hlhs : (w1 * conj w2).re =
      ((g • z).re - mob g p) * ((g • z).re - mob g q) + (g • z).im ^ 2 := by
    simp only [w1, w2, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, sub_zero]
    ring
  have hrhs : (((z : ℂ) - p) * conj ((z : ℂ) - q)).re =
      (z.re - p) * (z.re - q) + z.im ^ 2 := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, sub_zero]
    ring
  rw [hlhs, hrhs] at hre
  exact hre

lemma im_lower_bound_of_geodesic {p q r s ξ₁ ξ₂ ε : ℝ} (hε : 0 < ε)
    (hdisj : q < r ∨ s < p)
    (h1 : p + ε ≤ ξ₁ ∧ ξ₁ ≤ q - ε) (h2 : r + ε ≤ ξ₂ ∧ ξ₂ ≤ s - ε)
    {z : ℍ} (hgeo : (z.re - ξ₁) * (z.re - ξ₂) + z.im ^ 2 = 0)
    (hout1 : ¬ inOpenHalfDisk p q z) (hout2 : ¬ inOpenHalfDisk r s z) :
    ε ^ 2 / 2 ≤ z.im ^ 2 := by
  have haux : ∀ {p q r s ξ₁ ξ₂ : ℝ}, q < r →
      (p + ε ≤ ξ₁ ∧ ξ₁ ≤ q - ε) → (r + ε ≤ ξ₂ ∧ ξ₂ ≤ s - ε) →
      (z.re - ξ₁) * (z.re - ξ₂) + z.im ^ 2 = 0 →
      ¬ inOpenHalfDisk p q z → ¬ inOpenHalfDisk r s z → ε ^ 2 / 2 ≤ z.im ^ 2 := by
    intro p q r s ξ₁ ξ₂ hqr h1 h2 hgeo hout1 hout2
    simp only [inOpenHalfDisk, not_lt] at hout1 hout2
    have hprod : z.im ^ 2 = (z.re - ξ₁) * (ξ₂ - z.re) := by linarith
    have himpos : 0 < z.im ^ 2 := sq_pos_of_pos z.im_pos
    have hbetween : ξ₁ < z.re ∧ z.re < ξ₂ := by
      have hξ : ξ₁ < ξ₂ := by linarith
      constructor <;> by_contra hle <;> push Not at hle <;> nlinarith
    by_cases hltq : z.re < q
    · by_cases hgap : ε / 2 ≤ q - z.re
      · nlinarith
      · push Not at hgap; nlinarith
    · push Not at hltq
      by_cases hltr : z.re ≤ r
      · nlinarith
      · push Not at hltr
        by_cases hgap : ε / 2 ≤ z.re - r
        · nlinarith
        · push Not at hgap; nlinarith
  rcases hdisj with hqr | hsp
  · exact haux hqr h1 h2 hgeo hout1 hout2
  · exact haux hsp h2 h1 (by linarith) hout2 hout1

/-! ### Section 4: Monotone bipartite relation counting lemma -/

lemma card_monotone_rel {p q : ℕ} (S : Finset (Fin p × Fin q))
    (hmono : ∀ a ∈ S, ∀ b ∈ S, a.1 < b.1 → a.2 ≤ b.2) :
    S.card ≤ p + q := by
  let f : Fin p × Fin q → ℕ := fun x => x.1.val + x.2.val
  have hinj : Set.InjOn f (S : Set (Fin p × Fin q)) := by
    intro a ha b hb hab
    simp only [f] at hab
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · have hle := hmono a ha b hb hlt
      have : a.1.val + a.2.val < b.1.val + b.2.val :=
        Nat.add_lt_add_of_lt_of_le hlt hle
      omega
    · have h2 : a.2.val = b.2.val := by
        have h1 : a.1.val = b.1.val := congr_arg Fin.val heq
        omega
      exact Prod.ext heq (Fin.ext h2)
    · have hle := hmono b hb a ha hgt
      have : b.1.val + b.2.val < a.1.val + a.2.val :=
        Nat.add_lt_add_of_lt_of_le hgt hle
      omega
  have himg : S.image f ⊆ Finset.range (p + q) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    rw [Finset.mem_range]
    exact Nat.add_lt_add x.1.isLt x.2.isLt
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (p + q)).card := Finset.card_le_card himg
    _ = p + q := Finset.card_range (p + q)

/-! ### Section 5: Existence of independent hyperbolic generators -/

structure CocFuchsian (Γ : Subgroup SL(2, ℝ)) : Prop where
  free : ∀ g ∈ Γ, ∀ z : ℍ, g • z = z →
    g = 1 ∨ (g : Matrix (Fin 2) (Fin 2) ℝ) = -1
  proper : ∀ K : Set ℍ, IsCompact K →
    {g : SL(2, ℝ) | g ∈ Γ ∧ (((fun z : ℍ => g • z) '' K) ∩ K).Nonempty}.Finite
  cocompact : ∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, ∃ g ∈ Γ, g • z ∈ K

def conjSubgroup (P : SL(2, ℝ)) (Γ : Subgroup SL(2, ℝ)) : Subgroup SL(2, ℝ) :=
  Γ.map (MulAut.conj P).toMonoidHom

lemma mem_conjSubgroup {P : SL(2, ℝ)} {Γ : Subgroup SL(2, ℝ)} {g' : SL(2, ℝ)} :
    g' ∈ conjSubgroup P Γ ↔ ∃ g ∈ Γ, P * g * P⁻¹ = g' := by
  simp [conjSubgroup, MulAut.conj_apply]

lemma CocFuchsian.conj {Γ : Subgroup SL(2, ℝ)} (hΓ : CocFuchsian Γ) (P : SL(2, ℝ)) :
    CocFuchsian (conjSubgroup P Γ) where
  free := by
    intro g' hg' z hz
    rcases mem_conjSubgroup.mp hg' with ⟨g, hg, rfl⟩
    have hfix : g • (P⁻¹ • z) = P⁻¹ • z := by
      have h1 : g • (P⁻¹ • z) = (P⁻¹ * (P * g * P⁻¹)) • z := by
        simp only [← mul_smul]; congr 1; group
      rw [h1, mul_smul, hz]
    rcases hΓ.free g hg (P⁻¹ • z) hfix with rfl | hneg
    · left; group
    · right; exact (neg_one_conj_iff P g).mpr hneg
  proper := by
    intro K hK
    let K' : Set ℍ := (fun z : ℍ => P⁻¹ • z) '' K
    have hK' : IsCompact K' := hK.image (continuous_const_smul P⁻¹)
    have hfin := hΓ.proper K' hK'
    refine (hfin.image (fun g => P * g * P⁻¹)).subset ?_
    intro g' ⟨hg', ⟨z, ⟨w, hw, hgw1⟩, hgw2⟩⟩
    rcases mem_conjSubgroup.mp hg' with ⟨g, hg, rfl⟩
    dsimp only at hgw1
    subst hgw1
    refine ⟨g, ⟨hg, P⁻¹ • ((P * g * P⁻¹) • w), ?_, ?_⟩, rfl⟩
    · refine ⟨P⁻¹ • w, ⟨w, hw, rfl⟩, ?_⟩
      simp only [← mul_smul]
      congr 1; group
    · exact ⟨(P * g * P⁻¹) • w, hgw2, rfl⟩
  cocompact := by
    rcases hΓ.cocompact with ⟨K, hK, hcov⟩
    refine ⟨(fun z : ℍ => P • z) '' K, hK.image (continuous_const_smul P), fun z => ?_⟩
    rcases hcov (P⁻¹ • z) with ⟨g, hg, hmem⟩
    refine ⟨P * g * P⁻¹, mem_conjSubgroup.mpr ⟨g, hg, rfl⟩, g • (P⁻¹ • z), hmem, ?_⟩
    simp only [mul_smul]

lemma CocFuchsian.no_elliptic {Γ : Subgroup SL(2, ℝ)} (hΓ : CocFuchsian Γ)
    {g : SL(2, ℝ)} (hg : g ∈ Γ) :
    2 ≤ |Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ)| := by
  by_contra hlt
  push Not at hlt
  let gGL : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ g
  have hdet : 0 < gGL.val.det := by
    have : gGL.val = (g : Matrix (Fin 2) (Fin 2) ℝ) := rfl
    rw [this, g.prop]; exact one_pos
  have hell : gGL.IsElliptic := by
    rw [Matrix.GeneralLinearGroup.IsElliptic, Matrix.IsElliptic, Matrix.discr_fin_two]
    have hval : gGL.val = (g : Matrix (Fin 2) (Fin 2) ℝ) := rfl
    rw [hval, g.prop]
    have hsq : Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 < 4 := by
      nlinarith [sq_abs (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ)),
        abs_nonneg (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ))]
    linarith
  let z0 : ℍ := UpperHalfPlane.fixedPt gGL hell
  have hfix : g • z0 = z0 := by
    change gGL • z0 = z0
    exact (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hdet hell).mpr rfl
  rcases hΓ.free g hg z0 hfix with rfl | hneg
  · norm_num [Matrix.trace_fin_two] at hlt
  · rw [hneg] at hlt
    norm_num [Matrix.trace_fin_two] at hlt

lemma upper_tri_of_trace_pm_two {g : SL(2, ℝ)}
    (htr : |Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ)| = 2)
    (hne1 : g ≠ 1) (hnen1 : (g : Matrix (Fin 2) (Fin 2) ℝ) ≠ -1) :
    ∃ (P : SL(2, ℝ)) (ε t : ℝ), (ε = 1 ∨ ε = -1) ∧ t ≠ 0 ∧
      ((P⁻¹ * g * P : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![ε, t; 0, ε] := by
  have hdet := det_eq_one g
  rw [Matrix.trace_fin_two] at htr
  have hε_ex : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ g 0 0 + g 1 1 = 2 * ε := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.mp htr with h2 | h2
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  rcases hε_ex with ⟨ε, hε, hsum⟩
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  by_cases hc : g 1 0 = 0
  · rw [hc, mul_zero, sub_zero] at hdet
    have ha : g 0 0 = ε := by
      have : (g 0 0 - ε) ^ 2 = 0 := by linear_combination g 0 0 * hsum - hdet + hε2
      linarith [sq_eq_zero_iff.mp this]
    have hd : g 1 1 = ε := by linarith
    have hb : g 0 1 ≠ 0 := by
      intro hb0
      rcases hε with rfl | rfl
      · apply hne1
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb0, hc, hd]
      · apply hnen1
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb0, hc, hd]
    refine ⟨1, ε, g 0 1, hε, hb, ?_⟩
    simp only [inv_one, one_mul, mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hc, hd]
  · set r : ℝ := √((g 1 1 - ε) ^ 2 + g 1 0 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr2 : r ^ 2 = (g 1 1 - ε) ^ 2 + g 1 0 ^ 2 := Real.sq_sqrt (by positivity)
    set u0 : ℝ := (g 1 1 - ε) / r
    set u1 : ℝ := -g 1 0 / r
    have hu_sq : u0 ^ 2 + u1 ^ 2 = 1 := by
      dsimp only [u0, u1]
      field_simp [hr_pos.ne']
      linarith [hr2]
    let P : SL(2, ℝ) := ⟨!![u0, -u1; u1, u0], by
      rw [Matrix.det_fin_two]; simp; linarith [hu_sq]⟩
    have hgu0 : g 0 0 * u0 + g 0 1 * u1 = ε * u0 := by
      dsimp only [u0, u1]
      field_simp [hr_pos.ne']
      linear_combination hdet - ε * hsum - hε2
    have hgu1 : g 1 0 * u0 + g 1 1 * u1 = ε * u1 := by
      dsimp only [u0, u1]
      field_simp [hr_pos.ne']
      ring
    set M := P⁻¹ * g * P
    have hM00 : M 0 0 = ε := by
      have hmul : (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
          ((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (g 0 0 * P 0 0 + g 0 1 * P 1 0) +
          ((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (g 1 0 * P 0 0 + g 1 1 * P 1 0) := by
        simp only [M, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [hmul, inv_00, inv_01]
      have hP00 : P 0 0 = u0 := rfl
      have hP01 : P 0 1 = -u1 := rfl
      have hP10 : P 1 0 = u1 := rfl
      have hP11 : P 1 1 = u0 := rfl
      rw [hP00, hP01, hP10, hP11, neg_neg, hgu0, hgu1]
      linear_combination ε * hu_sq
    have hM10 : M 1 0 = 0 := by
      have hmul : (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
          ((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (g 0 0 * P 0 0 + g 0 1 * P 1 0) +
          ((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * (g 1 0 * P 0 0 + g 1 1 * P 1 0) := by
        simp only [M, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [hmul, inv_10, inv_11]
      have hP00 : P 0 0 = u0 := rfl
      have hP10 : P 1 0 = u1 := rfl
      rw [hP00, hP10, hgu0, hgu1]
      ring
    have hM11 : M 1 1 = ε := by
      have htrM : Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ) := by
        have := trace_conj P⁻¹ g; rwa [inv_inv] at this
      rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at htrM
      linarith
    have hM01 : M 0 1 ≠ 0 := by
      intro h0
      rcases hε with rfl | rfl
      · apply hne1
        have hM1 : M = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [hM00, h0, hM10, hM11]
        calc g = P * M * P⁻¹ := by dsimp only [M]; group
          _ = P * 1 * P⁻¹ := by rw [hM1]
          _ = 1 := by group
      · apply hnen1
        have hMneg : (M : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [hM00, h0, hM10, hM11]
        exact (neg_one_conj_iff P⁻¹ g).mp (by simpa [M] using hMneg)
    refine ⟨P, ε, M 0 1, hε, hM01, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, hM00, hM10, hM11]

lemma CocFuchsian.pos_min_disp {Γ : Subgroup SL(2, ℝ)} (hΓ : CocFuchsian Γ)
    {K : Set ℍ} (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ δ > 0, ∀ g ∈ Γ, g ≠ 1 → (g : Matrix (Fin 2) (Fin 2) ℝ) ≠ -1 →
      ∀ z ∈ K, δ ≤ dist z (g • z) := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall UpperHalfPlane.I
  let B : Set ℍ := Metric.closedBall UpperHalfPlane.I (max R 0 + 1)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hKB : K ⊆ B := hKR.trans (Metric.closedBall_subset_closedBall (by linarith [le_max_left R 0]))
  have hfin := hΓ.proper B hB
  let S : Finset SL(2, ℝ) := hfin.toFinset.filter
    (fun g => g ≠ 1 ∧ (g : Matrix (Fin 2) (Fin 2) ℝ) ≠ -1)
  have hS_pos : ∀ g ∈ S, ∃ d > 0, ∀ z ∈ K, d ≤ dist z (g • z) := by
    intro g hg
    have hg' := Finset.mem_filter.mp hg
    have hgΓ : g ∈ Γ := (hfin.mem_toFinset.mp hg'.1).1
    have hcont : Continuous (fun z : ℍ => dist z (g • z)) :=
      continuous_id.dist (continuous_const_smul g)
    obtain ⟨z0, hz0K, hz0min⟩ := hK.exists_isMinOn hKne hcont.continuousOn
    refine ⟨dist z0 (g • z0), ?_, fun z hz => hz0min hz⟩
    change 0 < dist z0 (g • z0)
    rw [dist_pos]
    intro heq
    rcases hΓ.free g hgΓ z0 heq.symm with h1 | hn1
    · exact hg'.2.1 h1
    · exact hg'.2.2 hn1
  have hS_unif : ∀ T : Finset SL(2, ℝ), (∀ g ∈ T, ∃ d > 0, ∀ z ∈ K, d ≤ dist z (g • z)) →
      ∃ d > 0, ∀ g ∈ T, ∀ z ∈ K, d ≤ dist z (g • z) := by
    intro T
    induction T using Finset.cons_induction with
    | empty => intro _; exact ⟨1, one_pos, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | cons a s ha ih =>
      intro hall
      obtain ⟨d1, hd1, h1⟩ := hall a (Finset.mem_cons_self a s)
      obtain ⟨d2, hd2, h2⟩ := ih (fun g hg => hall g (Finset.mem_cons_of_mem hg))
      refine ⟨min d1 d2, lt_min hd1 hd2, fun g hg z hz => ?_⟩
      rcases Finset.mem_cons.mp hg with rfl | hgs
      · exact (min_le_left d1 d2).trans (h1 z hz)
      · exact (min_le_right d1 d2).trans (h2 g hgs z hz)
  obtain ⟨d, hd, hSd⟩ := hS_unif S hS_pos
  refine ⟨min 1 d, lt_min one_pos hd, fun g hg hne1 hnen1 z hz => ?_⟩
  by_cases hlt : dist z (g • z) < 1
  · have hgzB : g • z ∈ B := by
      show dist (g • z) UpperHalfPlane.I ≤ max R 0 + 1
      have hzR : dist z UpperHalfPlane.I ≤ R := hKR hz
      calc dist (g • z) UpperHalfPlane.I
          ≤ dist (g • z) z + dist z UpperHalfPlane.I := dist_triangle _ _ _
        _ = dist z (g • z) + dist z UpperHalfPlane.I := by rw [dist_comm]
        _ ≤ 1 + R := by linarith
        _ ≤ max R 0 + 1 := by linarith [le_max_left R 0]
    have hgS : g ∈ S := by
      rw [Finset.mem_filter, hfin.mem_toFinset]
      exact ⟨⟨hg, g • z, ⟨z, hKB hz, rfl⟩, hgzB⟩, hne1, hnen1⟩
    exact (min_le_right 1 d).trans (hSd g hgS z hz)
  · push Not at hlt
    exact (min_le_left 1 d).trans hlt

lemma CocFuchsian.is_hyperbolic {Γ : Subgroup SL(2, ℝ)} (hΓ : CocFuchsian Γ)
    {g : SL(2, ℝ)} (hg : g ∈ Γ) (hne1 : g ≠ 1) (hnen1 : (g : Matrix (Fin 2) (Fin 2) ℝ) ≠ -1) :
    2 < |Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ)| := by
  have hge := hΓ.no_elliptic hg
  rcases hge.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    obtain ⟨P, ε, t, hε, ht, hM⟩ := upper_tri_of_trace_pm_two heq.symm hne1 hnen1
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    obtain ⟨K, hK, hcov⟩ := hΓ.cocompact
    have hKne : K.Nonempty := by
      obtain ⟨h0, _, hh0⟩ := hcov UpperHalfPlane.I
      exact ⟨h0 • UpperHalfPlane.I, hh0⟩
    obtain ⟨δ, hδ, hdisp⟩ := hΓ.pos_min_disp hK hKne
    have hcosh_gt : 1 < Real.cosh δ := by
      have := Real.cosh_strictMonoOn (by simp : (0 : ℝ) ∈ Set.Ici 0) hδ.le hδ
      simpa using this
    set y : ℝ := |t| / √(Real.cosh δ - 1) + 1
    have hy : 0 < y := by positivity
    let w : ℍ := ⟨⟨0, y⟩, hy⟩
    have hMsmul : ((P⁻¹ * g * P) • w : ℍ).re = t / ε ∧ ((P⁻¹ * g * P) • w : ℍ).im = y := by
      have hcoe : (((P⁻¹ * g * P) • w : ℍ) : ℂ) = (t / ε : ℝ) + Complex.I * (y : ℂ) := by
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]
        simp only [Algebra.algebraMap_self, RingHom.id_apply, hM, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Complex.ofReal_zero, zero_mul, zero_add]
        have hwcoe : (w : ℂ) = Complex.I * (y : ℂ) := by
          apply Complex.ext <;> simp [w]
        rw [hwcoe]
        have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hεne
        push_cast
        field
      constructor
      · have := congr_arg Complex.re hcoe
        simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using this
      · have := congr_arg Complex.im hcoe
        simpa [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using this
    have hdist_lt : dist w ((P⁻¹ * g * P) • w) < δ := by
      have hcosh_lt : Real.cosh (dist w ((P⁻¹ * g * P) • w)) < Real.cosh δ := by
        rw [UpperHalfPlane.cosh_dist', hMsmul.1, hMsmul.2]
        have hwre : w.re = 0 := rfl
        have hwim : w.im = y := rfl
        rw [hwre, hwim]
        have hcalc : ((0 - t / ε) ^ 2 + y ^ 2 + y ^ 2) / (2 * y * y) =
            1 + t ^ 2 / (2 * y ^ 2) := by
          have hte : (t / ε) ^ 2 = t ^ 2 := by rw [div_pow, hε2, div_one]
          have : (0 - t / ε) ^ 2 = t ^ 2 := by linarith [show (0 - t / ε) ^ 2 = (t / ε) ^ 2 by ring]
          rw [this]
          field
        rw [hcalc]
        have hygt : |t| / √(Real.cosh δ - 1) < y := by dsimp only [y]; linarith
        have hsq : t ^ 2 / (Real.cosh δ - 1) < y ^ 2 := by
          have h1 : (|t| / √(Real.cosh δ - 1)) ^ 2 < y ^ 2 :=
            sq_lt_sq' (by linarith [show 0 ≤ |t| / √(Real.cosh δ - 1) by positivity]) hygt
          rwa [div_pow, sq_abs, Real.sq_sqrt (by linarith)] at h1
        have hdiv : t ^ 2 / (2 * y ^ 2) < (Real.cosh δ - 1) / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          have hmul := (div_lt_iff₀ (by linarith : 0 < Real.cosh δ - 1)).mp hsq
          linarith
        linarith
      by_contra hge'
      push Not at hge'
      have hcosh_ge : Real.cosh δ ≤ Real.cosh (dist w ((P⁻¹ * g * P) • w)) :=
        Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hδ.le, abs_of_nonneg dist_nonneg]; exact hge')
      linarith
    obtain ⟨h, hh, hzK⟩ := hcov (P • w)
    have hconj_mem : h * g * h⁻¹ ∈ Γ := Γ.mul_mem (Γ.mul_mem hh hg) (Γ.inv_mem hh)
    have hconj_ne1 : h * g * h⁻¹ ≠ 1 := by
      intro h1; apply hne1
      calc g = h⁻¹ * (h * g * h⁻¹) * h := by group
        _ = h⁻¹ * 1 * h := by rw [h1]
        _ = 1 := by group
    have hconj_nen1 : ((h * g * h⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) ≠ -1 := by
      intro h1; exact hnen1 ((neg_one_conj_iff h g).mp h1)
    have hge_disp := hdisp (h * g * h⁻¹) hconj_mem hconj_ne1 hconj_nen1 (h • (P • w)) hzK
    have hdist_eq : dist (h • (P • w)) ((h * g * h⁻¹) • (h • (P • w))) =
        dist w ((P⁻¹ * g * P) • w) := by
      have h1 : (h * g * h⁻¹) • (h • (P • w)) = h • (g • (P • w)) := by
        simp only [← mul_smul]; congr 1; group
      rw [h1, dist_smul]
      calc dist (P • w) (g • (P • w))
          = dist (P⁻¹ • (P • w)) (P⁻¹ • (g • (P • w))) := (dist_smul P⁻¹ _ _).symm
        _ = dist w ((P⁻¹ * g * P) • w) := by simp [mul_smul]
    linarith

lemma CocFuchsian.exists_hyperbolic {Γ : Subgroup SL(2, ℝ)} (hΓ : CocFuchsian Γ) :
    ∃ a0 ∈ Γ, 2 < |Matrix.trace (a0 : Matrix (Fin 2) (Fin 2) ℝ)| := by
  by_contra hall
  push Not at hall
  have htriv : ∀ g ∈ Γ, ∀ z : ℍ, g • z = z := by
    intro g hg z
    by_cases h1 : g = 1
    · rw [h1, one_smul]
    · by_cases hn1 : (g : Matrix (Fin 2) (Fin 2) ℝ) = -1
      · apply UpperHalfPlane.ext
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]
        have h00 : g 0 0 = -1 := by simpa using congr_fun (congr_fun hn1 0) 0
        have h01 : g 0 1 = 0 := by simpa using congr_fun (congr_fun hn1 0) 1
        have h10 : g 1 0 = 0 := by simpa using congr_fun (congr_fun hn1 1) 0
        have h11 : g 1 1 = -1 := by simpa using congr_fun (congr_fun hn1 1) 1
        simp [h00, h01, h10, h11]
      · exact absurd (hΓ.is_hyperbolic hg h1 hn1) (not_lt.mpr (hall g hg))
  obtain ⟨K, hK, hcov⟩ := hΓ.cocompact
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall UpperHalfPlane.I
  let z0 : ℍ := ⟨⟨0, Real.exp (max R 0 + 1)⟩, Real.exp_pos _⟩
  obtain ⟨g, hg, hgz⟩ := hcov z0
  rw [htriv g hg z0] at hgz
  have hle : dist z0 UpperHalfPlane.I ≤ R := hKR hgz
  have hdist : dist z0 UpperHalfPlane.I = max R 0 + 1 := by
    rw [UpperHalfPlane.dist_of_re_eq (by rfl : z0.re = UpperHalfPlane.I.re)]
    have hz0im : z0.im = Real.exp (max R 0 + 1) := rfl
    rw [hz0im, UpperHalfPlane.I_im, Real.log_exp, Real.log_one, Real.dist_eq, sub_zero,
      abs_of_pos (by linarith [le_max_right R 0])]
  linarith [le_max_left R 0]

lemma diag_hyperbolic {g : SL(2, ℝ)}
    (hg : 2 < |Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ)|) :
    ∃ (P : SL(2, ℝ)) (l : ℝ) (hl : l ≠ 0), 1 < l ^ 2 ∧ P⁻¹ * g * P = diagSL l hl := by
  have hdet := det_eq_one g
  set a := g 0 0
  set b := g 0 1
  set c := g 1 0
  set d := g 1 1
  have htr : Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ) = a + d := Matrix.trace_fin_two _
  rw [htr] at hg
  have hdisc_pos : 0 < (a + d) ^ 2 - 4 := by
    nlinarith [sq_abs (a + d), abs_nonneg (a + d)]
  have hstep1 : ∃ (P0 : SL(2, ℝ)) (l : ℝ) (hl : l ≠ 0), l ^ 2 ≠ 1 ∧ P0⁻¹ * g * P0 = diagSL l hl := by
    by_cases hc : c = 0
    · rw [hc, mul_zero, sub_zero] at hdet
      have ha : a ≠ 0 := by intro h0; rw [h0, zero_mul] at hdet; norm_num at hdet
      have hd_inv : d = a⁻¹ := eq_inv_of_mul_eq_one_right hdet
      have ha2 : a ^ 2 ≠ 1 := by
        intro h1
        rcases sq_eq_one_iff.mp h1 with ha1 | ha1
        · rw [hd_inv, ha1] at hg; norm_num at hg
        · rw [hd_inv, ha1] at hg; norm_num at hg
      have hdiff : a⁻¹ - a ≠ 0 := by
        intro h0
        have : a ^ 2 = 1 := by
          have : a = a⁻¹ := by linarith
          calc a ^ 2 = a * a := sq a
            _ = a * a⁻¹ := by rw [← this]
            _ = 1 := mul_inv_cancel₀ ha
        exact ha2 this
      let P0 : SL(2, ℝ) := ⟨!![1, b / (a⁻¹ - a); 0, 1], by simp [Matrix.det_fin_two]⟩
      refine ⟨P0, a, ha, ha2, ?_⟩
      suffices hgp : g * P0 = P0 * diagSL a ha by
        calc P0⁻¹ * g * P0 = P0⁻¹ * (g * P0) := by rw [mul_assoc]
          _ = P0⁻¹ * (P0 * diagSL a ha) := by rw [hgp]
          _ = diagSL a ha := by rw [← mul_assoc, inv_mul_cancel, one_mul]
      ext i j
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
      fin_cases i <;> fin_cases j <;>
        simp [P0, diagSL, Matrix.mul_apply, Fin.sum_univ_two]
      · rfl
      · change a * (b / (a⁻¹ - a)) + b = b / (a⁻¹ - a) * a⁻¹
        field
      · exact hc
      · change c * (b / (a⁻¹ - a)) + d = a⁻¹
        rw [hc, zero_mul, zero_add, hd_inv]
    · set Δ : ℝ := √((a + d) ^ 2 - 4)
      have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hdisc_pos
      have hΔ2 : Δ ^ 2 = (a + d) ^ 2 - 4 := Real.sq_sqrt hdisc_pos.le
      set l1 : ℝ := (a + d + Δ) / 2
      set l2 : ℝ := (a + d - Δ) / 2
      have hl12_prod : l1 * l2 = 1 := by dsimp only [l1, l2]; nlinarith [hΔ2]
      have hl1_ne : l1 ≠ 0 := left_ne_zero_of_mul_eq_one hl12_prod
      have hl2_ne : l2 ≠ 0 := right_ne_zero_of_mul_eq_one hl12_prod
      have hl2_inv : l2 = l1⁻¹ := eq_inv_of_mul_eq_one_right hl12_prod
      have hl1_inv : l1 = l2⁻¹ := eq_inv_of_mul_eq_one_left hl12_prod
      have hl1_sq : l1 ^ 2 ≠ 1 := by
        intro h1
        have : l1 = l2 := by
          calc l1 = l1 * (l1 * l2) := by rw [hl12_prod, mul_one]
            _ = l1 ^ 2 * l2 := by ring
            _ = l2 := by rw [h1, one_mul]
        dsimp only [l1, l2] at this
        linarith
      have hl2_sq : l2 ^ 2 ≠ 1 := by
        intro h1
        have : l1 ^ 2 = 1 := by
          calc l1 ^ 2 = l1 ^ 2 * l2 ^ 2 := by rw [h1, mul_one]
            _ = (l1 * l2) ^ 2 := by ring
            _ = 1 := by rw [hl12_prod, one_pow]
        exact hl1_sq this
      have heig1 : a * (l1 - d) + b * c = l1 * (l1 - d) := by
        dsimp only [l1]; nlinarith [hdet, hΔ2]
      have heig2 : a * (l2 - d) + b * c = l2 * (l2 - d) := by
        dsimp only [l2]; nlinarith [hdet, hΔ2]
      rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
      · set s : ℝ := √(Δ * (-c))
        have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hΔ_pos (neg_pos.mpr hc_neg))
        have hs2 : s ^ 2 = Δ * (-c) := Real.sq_sqrt (mul_pos hΔ_pos (neg_pos.mpr hc_neg)).le
        let P0 : SL(2, ℝ) := ⟨!![(l2 - d) / s, (l1 - d) / s; c / s, c / s], by
          rw [Matrix.det_fin_two]
          simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          have hnum : (l2 - d) * c - (l1 - d) * c = Δ * (-c) := by dsimp only [l1, l2]; ring
          field_simp [hs_pos.ne']
          linarith [hs2, hnum]⟩
        refine ⟨P0, l2, hl2_ne, hl2_sq, ?_⟩
        suffices hgp : g * P0 = P0 * diagSL l2 hl2_ne by
          calc P0⁻¹ * g * P0 = P0⁻¹ * (g * P0) := by rw [mul_assoc]
            _ = P0⁻¹ * (P0 * diagSL l2 hl2_ne) := by rw [hgp]
            _ = diagSL l2 hl2_ne := by rw [← mul_assoc, inv_mul_cancel, one_mul]
        ext i j
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
        fin_cases i <;> fin_cases j <;>
          simp [P0, diagSL, Matrix.mul_apply, Fin.sum_univ_two]
        · calc a * ((l2 - d) / s) + b * (c / s) = (a * (l2 - d) + b * c) / s := by ring
            _ = l2 * (l2 - d) / s := by rw [heig2]
            _ = (l2 - d) / s * l2 := by ring
        · calc a * ((l1 - d) / s) + b * (c / s) = (a * (l1 - d) + b * c) / s := by ring
            _ = l1 * (l1 - d) / s := by rw [heig1]
            _ = (l1 - d) / s * l2⁻¹ := by rw [← hl1_inv]; ring
        · ring
        · rw [← hl1_inv]; ring
      · set s : ℝ := √(Δ * c)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hΔ_pos hc_pos)
        have hs2 : s ^ 2 = Δ * c := Real.sq_sqrt (mul_pos hΔ_pos hc_pos).le
        let P0 : SL(2, ℝ) := ⟨!![(l1 - d) / s, (l2 - d) / s; c / s, c / s], by
          rw [Matrix.det_fin_two]
          simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          have hnum : (l1 - d) * c - (l2 - d) * c = Δ * c := by dsimp only [l1, l2]; ring
          field_simp [hs_pos.ne']
          linarith [hs2, hnum]⟩
        refine ⟨P0, l1, hl1_ne, hl1_sq, ?_⟩
        suffices hgp : g * P0 = P0 * diagSL l1 hl1_ne by
          calc P0⁻¹ * g * P0 = P0⁻¹ * (g * P0) := by rw [mul_assoc]
            _ = P0⁻¹ * (P0 * diagSL l1 hl1_ne) := by rw [hgp]
            _ = diagSL l1 hl1_ne := by rw [← mul_assoc, inv_mul_cancel, one_mul]
        ext i j
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
        fin_cases i <;> fin_cases j <;>
          simp [P0, diagSL, Matrix.mul_apply, Fin.sum_univ_two]
        · calc a * ((l1 - d) / s) + b * (c / s) = (a * (l1 - d) + b * c) / s := by ring
            _ = l1 * (l1 - d) / s := by rw [heig1]
            _ = (l1 - d) / s * l1 := by ring
        · calc a * ((l2 - d) / s) + b * (c / s) = (a * (l2 - d) + b * c) / s := by ring
            _ = l2 * (l2 - d) / s := by rw [heig2]
            _ = (l2 - d) / s * l1⁻¹ := by rw [← hl2_inv]; ring
        · ring
        · rw [← hl2_inv]; ring
  obtain ⟨P0, l, hl, hl2, hdiag⟩ := hstep1
  rcases lt_or_gt_of_ne hl2 with hlt | hgt
  · let S : SL(2, ℝ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
    refine ⟨P0 * S, l⁻¹, inv_ne_zero hl, ?_, ?_⟩
    · rw [inv_pow]
      exact one_lt_inv₀ (sq_pos_of_ne_zero hl) |>.mpr hlt
    · have hconj : (P0 * S)⁻¹ * g * (P0 * S) = S⁻¹ * diagSL l hl * S := by
        rw [← hdiag]; group
      rw [hconj]
      ext i j
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      fin_cases i <;> fin_cases j <;>
        simp [S, diagSL, Matrix.mul_apply, Fin.sum_univ_two]
  · exact ⟨P0, l, hl, hgt, hdiag⟩

lemma CocFuchsian.exists_all_nonzero_of_diag {Γ : Subgroup SL(2, ℝ)} (hΓ : CocFuchsian Γ)
    {l : ℝ} (hl : l ≠ 0) (hl2 : 1 < l ^ 2) (ha0 : diagSL l hl ∈ Γ) :
    ∃ h ∈ Γ, h 0 0 ≠ 0 ∧ h 0 1 ≠ 0 ∧ h 1 0 ≠ 0 ∧ h 1 1 ≠ 0 := by
  have hex_nondiag : ∃ h ∈ Γ, h 0 1 ≠ 0 ∨ h 1 0 ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨K, hK, hcov⟩ := hΓ.cocompact
    have hKne : K.Nonempty := by
      obtain ⟨h0, _, hh0⟩ := hcov UpperHalfPlane.I
      exact ⟨h0 • UpperHalfPlane.I, hh0⟩
    have hcont : Continuous (fun z : ℍ => z.re / z.im) :=
      UpperHalfPlane.continuous_re.div UpperHalfPlane.continuous_im (fun z => z.im_ne_zero)
    obtain ⟨zmax, _, hmax⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
    let M : ℝ := zmax.re / zmax.im
    let z0 : ℍ := ⟨⟨M + 1, 1⟩, one_pos⟩
    obtain ⟨h, hh, hhz⟩ := hcov z0
    obtain ⟨hb0, hc0⟩ := hall h hh
    have hdet := det_eq_one h
    rw [hb0, hc0, mul_zero, sub_zero] at hdet
    have ha_ne : h 0 0 ≠ 0 := by intro h0; rw [h0, zero_mul] at hdet; norm_num at hdet
    have hd_eq : h 1 1 = (h 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
    have hdiag_h : h = diagSL (h 0 0) ha_ne := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagSL, hb0, hc0, hd_eq]
    rw [hdiag_h] at hhz
    have hratio : (diagSL (h 0 0) ha_ne • z0 : ℍ).re / (diagSL (h 0 0) ha_ne • z0 : ℍ).im =
        M + 1 := by
      obtain ⟨hre, him⟩ := diagSL_smul (h 0 0) ha_ne z0
      rw [hre, him]
      have hz0re : z0.re = M + 1 := rfl
      have hz0im : z0.im = 1 := rfl
      rw [hz0re, hz0im, mul_one]
      have hsq : h 0 0 ^ 2 ≠ 0 := pow_ne_zero 2 ha_ne
      field
    have hle : (diagSL (h 0 0) ha_ne • z0 : ℍ).re / (diagSL (h 0 0) ha_ne • z0 : ℍ).im ≤ M :=
      hmax hhz
    linarith
  obtain ⟨h, hh, hnondiag⟩ := hex_nondiag
  have hdet := det_eq_one h
  have hbc : h 0 1 ≠ 0 ∧ h 1 0 ≠ 0 := by
    constructor
    · intro hb0
      have hc : h 1 0 ≠ 0 := hnondiag.resolve_left (not_not.mpr hb0)
      have hdet0 : h 0 0 * h 1 1 = 1 := by rw [hb0, zero_mul, sub_zero] at hdet; exact hdet
      have ha_ne : h 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet0
      set D1 : SL(2, ℝ) := diagSL l hl * h * (diagSL l hl)⁻¹
      let c1 : SL(2, ℝ) := h⁻¹ * D1
      have hc1_mem : c1 ∈ Γ :=
        Γ.mul_mem (Γ.inv_mem hh) (Γ.mul_mem (Γ.mul_mem ha0 hh) (Γ.inv_mem ha0))
      have hD1_00 : D1 0 0 = h 0 0 := by
        dsimp only [D1]
        rw [diagSL_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
        simp [diagSL, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; field
      have hD1_01 : D1 0 1 = 0 := by
        dsimp only [D1]
        rw [diagSL_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
        simp [diagSL, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hb0]
      have hD1_10 : D1 1 0 = h 1 0 / l ^ 2 := by
        dsimp only [D1]
        rw [diagSL_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
        simp [diagSL, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; field
      have hD1_11 : D1 1 1 = h 1 1 := by
        dsimp only [D1]
        rw [diagSL_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
        simp [diagSL, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; field
      have hc1_00 : c1 0 0 = 1 := by
        change (h⁻¹ * D1 : SL(2, ℝ)) 0 0 = 1
        rw [Matrix.SpecialLinearGroup.coe_mul]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, inv_00, inv_01, hb0, hD1_00, hD1_10]
        linarith [hdet0]
      have hc1_11 : c1 1 1 = 1 := by
        change (h⁻¹ * D1 : SL(2, ℝ)) 1 1 = 1
        rw [Matrix.SpecialLinearGroup.coe_mul]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, inv_10, inv_11, hD1_01, hD1_11]
        linarith [hdet0]
      have hc1_10 : c1 1 0 = h 0 0 * h 1 0 * (1 / l ^ 2 - 1) := by
        change (h⁻¹ * D1 : SL(2, ℝ)) 1 0 = _
        rw [Matrix.SpecialLinearGroup.coe_mul]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, inv_10, inv_11, hD1_00, hD1_10]
        ring
      have hc1_10_ne : c1 1 0 ≠ 0 := by
        rw [hc1_10]
        have hfac : 1 / l ^ 2 - 1 ≠ 0 := by
          intro h0
          have : 1 / l ^ 2 = 1 := sub_eq_zero.mp h0
          have : l ^ 2 = 1 := by field_simp at this; linarith
          linarith
        exact mul_ne_zero (mul_ne_zero ha_ne hc) hfac
      have hc1_ne1 : c1 ≠ 1 := by
        intro h1; apply hc1_10_ne; rw [h1]; simp
      have hc1_nen1 : (c1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ -1 := by
        intro h1; apply hc1_10_ne
        have := congr_fun (congr_fun h1 1) 0; simpa using this
      have hhyp := hΓ.is_hyperbolic hc1_mem hc1_ne1 hc1_nen1
      rw [Matrix.trace_fin_two, hc1_00, hc1_11] at hhyp
      norm_num at hhyp
    · intro hc0
      have hb : h 0 1 ≠ 0 := hnondiag.resolve_right (not_not.mpr hc0)
      have hdet0 : h 0 0 * h 1 1 = 1 := by rw [hc0, mul_zero, sub_zero] at hdet; exact hdet
      have hd_ne : h 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet0
      set D2 : SL(2, ℝ) := (diagSL l hl)⁻¹ * h * diagSL l hl
      let c2 : SL(2, ℝ) := h⁻¹ * D2
      have hc2_mem : c2 ∈ Γ :=
        Γ.mul_mem (Γ.inv_mem hh) (Γ.mul_mem (Γ.mul_mem (Γ.inv_mem ha0) hh) ha0)
      have hD2_00 : D2 0 0 = h 0 0 := by
        dsimp only [D2]
        rw [diagSL_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
        simp [diagSL, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; field
      have hD2_01 : D2 0 1 = h 0 1 / l ^ 2 := by
        dsimp only [D2]
        rw [diagSL_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
        simp [diagSL, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; field
      have hD2_10 : D2 1 0 = 0 := by
        dsimp only [D2]
        rw [diagSL_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
        simp [diagSL, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hc0]
      have hD2_11 : D2 1 1 = h 1 1 := by
        dsimp only [D2]
        rw [diagSL_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
        simp [diagSL, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; field
      have hc2_00 : c2 0 0 = 1 := by
        change (h⁻¹ * D2 : SL(2, ℝ)) 0 0 = 1
        rw [Matrix.SpecialLinearGroup.coe_mul]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, inv_00, inv_01, hD2_00, hD2_10]
        linarith [hdet0]
      have hc2_11 : c2 1 1 = 1 := by
        change (h⁻¹ * D2 : SL(2, ℝ)) 1 1 = 1
        rw [Matrix.SpecialLinearGroup.coe_mul]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, inv_10, inv_11, hc0, hD2_01, hD2_11]
        linarith [hdet0]
      have hc2_01 : c2 0 1 = h 1 1 * h 0 1 * (1 / l ^ 2 - 1) := by
        change (h⁻¹ * D2 : SL(2, ℝ)) 0 1 = _
        rw [Matrix.SpecialLinearGroup.coe_mul]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, inv_00, inv_01, hD2_01, hD2_11]
        ring
      have hc2_01_ne : c2 0 1 ≠ 0 := by
        rw [hc2_01]
        have hfac : 1 / l ^ 2 - 1 ≠ 0 := by
          intro h0
          have : 1 / l ^ 2 = 1 := sub_eq_zero.mp h0
          have : l ^ 2 = 1 := by field_simp at this; linarith
          linarith
        exact mul_ne_zero (mul_ne_zero hd_ne hb) hfac
      have hc2_ne1 : c2 ≠ 1 := by
        intro h1; apply hc2_01_ne; rw [h1]; simp
      have hc2_nen1 : (c2 : Matrix (Fin 2) (Fin 2) ℝ) ≠ -1 := by
        intro h1; apply hc2_01_ne
        have := congr_fun (congr_fun h1 0) 1; simpa using this
      have hhyp := hΓ.is_hyperbolic hc2_mem hc2_ne1 hc2_nen1
      rw [Matrix.trace_fin_two, hc2_00, hc2_11] at hhyp
      norm_num at hhyp
  have hne1 : h ≠ 1 := by intro h1; apply hbc.1; rw [h1]; simp
  have hnen1 : (h : Matrix (Fin 2) (Fin 2) ℝ) ≠ -1 := by
    intro h1; apply hbc.1; have := congr_fun (congr_fun h1 0) 1; simpa using this
  have hhyp := hΓ.is_hyperbolic hh hne1 hnen1
  rw [Matrix.trace_fin_two] at hhyp
  by_cases ha : h 0 0 = 0
  · have hbc_prod : h 0 1 * h 1 0 = -1 := by
      rw [ha, zero_mul, zero_sub] at hdet; linarith
    have hd_gt : 2 < |h 1 1| := by simpa [ha] using hhyp
    have hd_ne : h 1 1 ≠ 0 := by intro h0; rw [h0, abs_zero] at hd_gt; norm_num at hd_gt
    have hd_sq : 4 < h 1 1 ^ 2 := by nlinarith [sq_abs (h 1 1), abs_nonneg (h 1 1)]
    refine ⟨h * h, Γ.mul_mem hh hh, ?_, ?_, ?_, ?_⟩
    · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha]
      linarith
    · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha,
        zero_mul, zero_add]
      exact mul_ne_zero hbc.1 hd_ne
    · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha,
        mul_zero, zero_add]
      exact mul_ne_zero hd_ne hbc.2
    · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      nlinarith
  · by_cases hd : h 1 1 = 0
    · have hbc_prod : h 0 1 * h 1 0 = -1 := by
        rw [hd, mul_zero, zero_sub] at hdet; linarith
      have ha_gt : 2 < |h 0 0| := by simpa [hd] using hhyp
      have ha_sq : 4 < h 0 0 ^ 2 := by nlinarith [sq_abs (h 0 0), abs_nonneg (h 0 0)]
      refine ⟨h * h, Γ.mul_mem hh hh, ?_, ?_, ?_, ?_⟩
      · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        nlinarith
      · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hd,
          mul_zero, add_zero]
        exact mul_ne_zero ha hbc.1
      · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hd,
          zero_mul, add_zero]
        exact mul_ne_zero hbc.2 ha
      · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hd]
        linarith
    · exact ⟨h, hh, ha, hbc.1, hbc.2, hd⟩

lemma CocFuchsian.exists_conj_two_hyperbolic {Γ : Subgroup SL(2, ℝ)} (hΓ : CocFuchsian Γ) :
    ∃ (P Q_a Q_b : SL(2, ℝ)) (l : ℝ) (hl : l ≠ 0),
      1 < l ^ 2 ∧
      Q_a * diagSL l hl * Q_a⁻¹ ∈ conjSubgroup P Γ ∧
      Q_b * diagSL l hl * Q_b⁻¹ ∈ conjSubgroup P Γ ∧
      Q_a 1 0 ≠ 0 ∧ Q_a 1 1 ≠ 0 ∧ Q_b 1 0 ≠ 0 ∧ Q_b 1 1 ≠ 0 ∧
      let ap := Q_a 0 0 / Q_a 1 0
      let am := Q_a 0 1 / Q_a 1 1
      let bp := Q_b 0 0 / Q_b 1 0
      let bm := Q_b 0 1 / Q_b 1 1
      ap ≠ am ∧ ap ≠ bp ∧ ap ≠ bm ∧ am ≠ bp ∧ am ≠ bm ∧ bp ≠ bm := by
  obtain ⟨a0, ha0, htr0⟩ := hΓ.exists_hyperbolic
  obtain ⟨P1, l, hl, hl2, hdiag⟩ := diag_hyperbolic htr0
  let Γ1 := conjSubgroup P1⁻¹ Γ
  have hΓ1 : CocFuchsian Γ1 := hΓ.conj P1⁻¹
  have hD_mem : diagSL l hl ∈ Γ1 := by
    rw [← hdiag]
    exact mem_conjSubgroup.mpr ⟨a0, ha0, by simp⟩
  obtain ⟨h, hh, ha, hb, hc, hd⟩ := hΓ1.exists_all_nonzero_of_diag hl hl2 hD_mem
  have hdet := det_eq_one h
  set s : ℝ := max |h 1 0 / h 0 0| |h 1 1 / h 0 1| + 1
  have hs_pos : 0 < s := by positivity
  have hs_a : s * h 0 0 + h 1 0 ≠ 0 := by
    intro h0
    have h1 : s = -(h 1 0 / h 0 0) := by
      have : s * h 0 0 = -h 1 0 := by linarith
      field_simp [ha]
      linarith
    have h2 : |h 1 0 / h 0 0| < s := by
      dsimp only [s]; linarith [le_max_left |h 1 0 / h 0 0| |h 1 1 / h 0 1|]
    have h3 : -(h 1 0 / h 0 0) ≤ |h 1 0 / h 0 0| := neg_le_abs _
    linarith
  have hs_b : s * h 0 1 + h 1 1 ≠ 0 := by
    intro h0
    have h1 : s = -(h 1 1 / h 0 1) := by
      have : s * h 0 1 = -h 1 1 := by linarith
      field_simp [hb]
      linarith
    have h2 : |h 1 1 / h 0 1| < s := by
      dsimp only [s]; linarith [le_max_right |h 1 0 / h 0 0| |h 1 1 / h 0 1|]
    have h3 : -(h 1 1 / h 0 1) ≤ |h 1 1 / h 0 1| := neg_le_abs _
    linarith
  let Q : SL(2, ℝ) := ⟨!![1, 0; s, 1], by simp [Matrix.det_fin_two]⟩
  have hQ00 : Q 0 0 = 1 := rfl
  have hQ01 : Q 0 1 = 0 := rfl
  have hQ10 : Q 1 0 = s := rfl
  have hQ11 : Q 1 1 = 1 := rfl
  have hQh00 : (Q * h : SL(2, ℝ)) 0 0 = h 0 0 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hQ00, hQ01]
  have hQh01 : (Q * h : SL(2, ℝ)) 0 1 = h 0 1 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hQ00, hQ01]
  have hQh10 : (Q * h : SL(2, ℝ)) 1 0 = s * h 0 0 + h 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hQ10, hQ11]
  have hQh11 : (Q * h : SL(2, ℝ)) 1 1 = s * h 0 1 + h 1 1 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hQ10, hQ11]
  refine ⟨Q * P1⁻¹, Q, Q * h, l, hl, hl2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases mem_conjSubgroup.mp hD_mem with ⟨g, hg, hge⟩
    refine mem_conjSubgroup.mpr ⟨g, hg, ?_⟩
    calc (Q * P1⁻¹) * g * (Q * P1⁻¹)⁻¹ = Q * (P1⁻¹ * g * P1⁻¹⁻¹) * Q⁻¹ := by group
      _ = Q * diagSL l hl * Q⁻¹ := by rw [hge]
  · have hbh_mem : h * diagSL l hl * h⁻¹ ∈ Γ1 :=
      Γ1.mul_mem (Γ1.mul_mem hh hD_mem) (Γ1.inv_mem hh)
    rcases mem_conjSubgroup.mp hbh_mem with ⟨g, hg, hge⟩
    refine mem_conjSubgroup.mpr ⟨g, hg, ?_⟩
    calc (Q * P1⁻¹) * g * (Q * P1⁻¹)⁻¹ = Q * (P1⁻¹ * g * P1⁻¹⁻¹) * Q⁻¹ := by group
      _ = Q * (h * diagSL l hl * h⁻¹) * Q⁻¹ := by rw [hge]
      _ = (Q * h) * diagSL l hl * (Q * h)⁻¹ := by group
  · rw [hQ10]; exact hs_pos.ne'
  · rw [hQ11]; exact one_ne_zero
  · rw [hQh10]; exact hs_a
  · rw [hQh11]; exact hs_b
  · dsimp only
    rw [hQ00, hQ01, hQ10, hQ11, hQh00, hQh01, hQh10, hQh11]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [zero_div]; exact one_div_ne_zero hs_pos.ne'
    · intro heq; rw [div_eq_div_iff hs_pos.ne' hs_a] at heq; exact hc (by linarith)
    · intro heq; rw [div_eq_div_iff hs_pos.ne' hs_b] at heq; exact hd (by linarith)
    · rw [zero_div]; intro heq; exact ha ((div_eq_zero_iff.mp heq.symm).resolve_right hs_a)
    · rw [zero_div]; intro heq; exact hb ((div_eq_zero_iff.mp heq.symm).resolve_right hs_b)
    · intro heq; rw [div_eq_div_iff hs_a hs_b] at heq; nlinarith [hdet]

/-! ### Section 6: Schottky ping-pong construction and properties -/

structure SchottkyData (Γ : Subgroup SL(2, ℝ)) where
  gen : Bool → SL(2, ℝ)
  mem : ∀ s : Bool, gen s ∈ Γ
  loP : Bool → ℝ
  hiP : Bool → ℝ
  loM : Bool → ℝ
  hiM : Bool → ℝ
  hltP : ∀ s : Bool, loP s < hiP s
  hltM : ∀ s : Bool, loM s < hiM s
  disj_PM : ∀ s t : Bool, hiP s < loM t ∨ hiM t < loP s
  disj_PP : hiP false < loP true ∨ hiP true < loP false
  disj_MM : hiM false < loM true ∨ hiM true < loM false
  pole_neg : ∀ s : Bool, mobDenom (gen s) (loM s) * mobDenom (gen s) (hiM s) < 0
  img_lo : ∀ s : Bool, loP s < mob (gen s) (hiM s)
  img_hi : ∀ s : Bool, mob (gen s) (loM s) < hiP s

lemma conj_diagSL_mob_formulas (Q : SL(2, ℝ)) (L : ℝ) (hL : L ≠ 0) (t : ℝ) :
    let g := Q * diagSL L hL * Q⁻¹
    mobDenom g t = L * Q 1 0 * (Q 1 1 * t - Q 0 1) + L⁻¹ * Q 1 1 * (Q 0 0 - Q 1 0 * t) ∧
    g 0 0 * t + g 0 1 = L * Q 0 0 * (Q 1 1 * t - Q 0 1) + L⁻¹ * Q 0 1 * (Q 0 0 - Q 1 0 * t) := by
  intro g
  have hg : ∀ i j : Fin 2, g i j =
      (Q i 0 * L * (Q⁻¹ : SL(2, ℝ)) 0 j + Q i 1 * L⁻¹ * (Q⁻¹ : SL(2, ℝ)) 1 j) := by
    intro i j
    dsimp only [g]
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    simp [diagSL, Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · simp only [mobDenom, hg, inv_00, inv_01, inv_10, inv_11]
    ring
  · simp only [hg, inv_00, inv_01, inv_10, inv_11]
    ring

lemma exists_pow_pingpong (Q : SL(2, ℝ)) (l : ℝ) (hl : l ≠ 0) (hl2 : 1 < l ^ 2)
    (h10 : Q 1 0 ≠ 0) (h11 : Q 1 1 ≠ 0) {p1 q1 p2 q2 : ℝ}
    (h1 : p1 < Q 0 0 / Q 1 0 ∧ Q 0 0 / Q 1 0 < q1)
    (h2 : p2 < Q 0 1 / Q 1 1 ∧ Q 0 1 / Q 1 1 < q2) :
    ∃ N0 : ℕ, ∀ N ≥ N0,
      let g := (Q * diagSL l hl * Q⁻¹) ^ N
      mobDenom g p2 * mobDenom g q2 < 0 ∧ p1 < mob g q2 ∧ mob g p2 < q1 := by
  have hpow : ∀ N : ℕ, (Q * diagSL l hl * Q⁻¹) ^ N = Q * diagSL (l ^ N) (pow_ne_zero N hl) * Q⁻¹ := by
    intro N
    rw [conj_pow, diagSL_pow]
  have hq_nonneg : 0 ≤ (l ^ 2)⁻¹ := by positivity
  have hq_lt1 : (l ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl2
  have hq_tend : Filter.Tendsto (fun N : ℕ => ((l ^ 2)⁻¹) ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt1
  have hq_eq : ∀ N : ℕ, (l ^ N)⁻¹ * (l ^ N)⁻¹ = ((l ^ 2)⁻¹) ^ N := by
    intro N
    rw [← inv_pow, ← inv_pow, ← mul_pow, ← sq, inv_pow]
  set r := Q 1 0
  set s := Q 1 1
  set u := Q 0 0
  set v := Q 0 1
  have hp2_ne : s * p2 - v ≠ 0 := by
    intro h0
    have : p2 = v / s := by rw [eq_div_iff h11]; linarith
    linarith [h2.1]
  have hq2_ne : s * q2 - v ≠ 0 := by
    intro h0
    have : q2 = v / s := by rw [eq_div_iff h11]; linarith
    linarith [h2.2]
  have hprod_neg : (r * (s * p2 - v)) * (r * (s * q2 - v)) < 0 := by
    have hfac : (r * (s * p2 - v)) * (r * (s * q2 - v)) =
        r ^ 2 * s ^ 2 * ((p2 - v / s) * (q2 - v / s)) := by
      field_simp [h11]
    rw [hfac]
    have hpos : 0 < r ^ 2 * s ^ 2 := mul_pos (sq_pos_of_ne_zero h10) (sq_pos_of_ne_zero h11)
    have hneg : (p2 - v / s) * (q2 - v / s) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr h2.1) (sub_pos.mpr h2.2)
    exact mul_neg_of_pos_of_neg hpos hneg
  let Fden : ℝ → ℕ → ℝ := fun t N =>
    r * (s * t - v) + ((l ^ 2)⁻¹) ^ N * s * (u - r * t)
  let Fnum : ℝ → ℕ → ℝ := fun t N =>
    u * (s * t - v) + ((l ^ 2)⁻¹) ^ N * v * (u - r * t)
  have hFden_tend : ∀ t : ℝ, Filter.Tendsto (Fden t) Filter.atTop (nhds (r * (s * t - v))) := by
    intro t
    have h1' : Filter.Tendsto (fun N : ℕ => ((l ^ 2)⁻¹) ^ N * s * (u - r * t)) Filter.atTop (nhds 0) := by
      have := (hq_tend.mul_const s).mul_const (u - r * t)
      simpa using this
    simpa [Fden] using h1'.const_add (r * (s * t - v))
  have hFnum_tend : ∀ t : ℝ, Filter.Tendsto (Fnum t) Filter.atTop (nhds (u * (s * t - v))) := by
    intro t
    have h1' : Filter.Tendsto (fun N : ℕ => ((l ^ 2)⁻¹) ^ N * v * (u - r * t)) Filter.atTop (nhds 0) := by
      have := (hq_tend.mul_const v).mul_const (u - r * t)
      simpa using this
    simpa [Fnum] using h1'.const_add (u * (s * t - v))
  have hprod_tend : Filter.Tendsto (fun N => Fden p2 N * Fden q2 N) Filter.atTop
      (nhds ((r * (s * p2 - v)) * (r * (s * q2 - v)))) :=
    (hFden_tend p2).mul (hFden_tend q2)
  have hmob_tend : ∀ t : ℝ, s * t - v ≠ 0 →
      Filter.Tendsto (fun N => Fnum t N / Fden t N) Filter.atTop (nhds (u / r)) := by
    intro t ht
    have hlim_eq : u * (s * t - v) / (r * (s * t - v)) = u / r := by field
    rw [← hlim_eq]
    exact (hFnum_tend t).div (hFden_tend t) (mul_ne_zero h10 ht)
  have hev1 : ∀ᶠ N in Filter.atTop, Fden p2 N * Fden q2 N < 0 :=
    hprod_tend.eventually (Iio_mem_nhds hprod_neg)
  have hev2 : ∀ᶠ N in Filter.atTop, p1 < Fnum q2 N / Fden q2 N :=
    (hmob_tend q2 hq2_ne).eventually (Ioi_mem_nhds h1.1)
  have hev3 : ∀ᶠ N in Filter.atTop, Fnum p2 N / Fden p2 N < q1 :=
    (hmob_tend p2 hp2_ne).eventually (Iio_mem_nhds h1.2)
  have hev := (hev1.and (hev2.and hev3))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N0, hN0⟩ := hev
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨h1N, h2N, h3N⟩ := hN0 N hN
  dsimp only
  rw [hpow N]
  set g := Q * diagSL (l ^ N) (pow_ne_zero N hl) * Q⁻¹
  have hL : l ^ N ≠ 0 := pow_ne_zero N hl
  have hL2 : 0 < (l ^ N) ^ 2 := sq_pos_of_ne_zero hL
  have hden_eq : ∀ t : ℝ, mobDenom g t = l ^ N * Fden t N := by
    intro t
    have hform := (conj_diagSL_mob_formulas Q (l ^ N) hL t).1
    rw [hform]
    dsimp only [Fden]
    rw [← hq_eq N]
    field
  have hnum_eq : ∀ t : ℝ, g 0 0 * t + g 0 1 = l ^ N * Fnum t N := by
    intro t
    have hform := (conj_diagSL_mob_formulas Q (l ^ N) hL t).2
    rw [hform]
    dsimp only [Fnum]
    rw [← hq_eq N]
    field
  have hmob_eq : ∀ t : ℝ, mob g t = Fnum t N / Fden t N := by
    intro t
    rw [mob, hnum_eq t, hden_eq t, mul_div_mul_left _ _ hL]
  refine ⟨?_, ?_, ?_⟩
  · rw [hden_eq p2, hden_eq q2]
    have : l ^ N * Fden p2 N * (l ^ N * Fden q2 N) = (l ^ N) ^ 2 * (Fden p2 N * Fden q2 N) := by ring
    rw [this]
    exact mul_neg_of_pos_of_neg hL2 h1N
  · rw [hmob_eq q2]; exact h2N
  · rw [hmob_eq p2]; exact h3N

lemma CocFuchsian.exists_conj_schottky {Γ : Subgroup SL(2, ℝ)} (hΓ : CocFuchsian Γ) :
    ∃ (P : SL(2, ℝ)), Nonempty (SchottkyData (conjSubgroup P Γ)) := by
  obtain ⟨P, Q_a, Q_b, l, hl, hl2, ha_mem, hb_mem, ha10, ha11, hb10, hb11,
    h_ap_am, h_ap_bp, h_ap_bm, h_am_bp, h_am_bm, h_bp_bm⟩ := hΓ.exists_conj_two_hyperbolic
  set ap := Q_a 0 0 / Q_a 1 0
  set am := Q_a 0 1 / Q_a 1 1
  set bp := Q_b 0 0 / Q_b 1 0
  set bm := Q_b 0 1 / Q_b 1 1
  set d0 : ℝ := min (min |ap - am| |ap - bp|) (min (min |ap - bm| |am - bp|) (min |am - bm| |bp - bm|))
  have hd0_pos : 0 < d0 := by
    dsimp only [d0]
    refine lt_min (lt_min ?_ ?_) (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) <;>
      exact abs_pos.mpr (sub_ne_zero.mpr (by assumption))
  set rad : ℝ := d0 / 4
  have hrad_pos : 0 < rad := by dsimp only [rad]; linarith
  have hsep : ∀ x y : ℝ, d0 ≤ |x - y| → x + rad < y - rad ∨ y + rad < x - rad := by
    intro x y hxy
    rcases le_or_gt x y with hle | hgt
    · left
      have : |x - y| = y - x := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      dsimp only [rad]; linarith
    · right
      have : |x - y| = x - y := abs_of_pos (sub_pos.mpr hgt)
      dsimp only [rad]; linarith
  have ha_pp := exists_pow_pingpong Q_a l hl hl2 ha10 ha11
    (p1 := ap - rad) (q1 := ap + rad) (p2 := am - rad) (q2 := am + rad)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hb_pp := exists_pow_pingpong Q_b l hl hl2 hb10 hb11
    (p1 := bp - rad) (q1 := bp + rad) (p2 := bm - rad) (q2 := bm + rad)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  obtain ⟨Na, hNa⟩ := ha_pp
  obtain ⟨Nb, hNb⟩ := hb_pp
  set N := max Na Nb
  obtain ⟨ha_pole, ha_lo, ha_hi⟩ := hNa N (le_max_left Na Nb)
  obtain ⟨hb_pole, hb_lo, hb_hi⟩ := hNb N (le_max_right Na Nb)
  refine ⟨P, ⟨{
    gen := fun s => if s then (Q_b * diagSL l hl * Q_b⁻¹) ^ N else (Q_a * diagSL l hl * Q_a⁻¹) ^ N
    mem := fun s => by
      cases s
      · exact pow_mem ha_mem N
      · exact pow_mem hb_mem N
    loP := fun s => if s then bp - rad else ap - rad
    hiP := fun s => if s then bp + rad else ap + rad
    loM := fun s => if s then bm - rad else am - rad
    hiM := fun s => if s then bm + rad else am + rad
    hltP := fun s => by cases s <;> simp <;> linarith
    hltM := fun s => by cases s <;> simp <;> linarith
    disj_PM := fun s t => by
      cases s <;> cases t <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hsep ap am (le_trans (min_le_left _ _) (min_le_left _ _))
      · exact hsep ap bm (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
      · exact (hsep am bp (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))).symm
      · exact hsep bp bm (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    disj_PP := hsep ap bp (le_trans (min_le_left _ _) (min_le_right _ _))
    disj_MM := hsep am bm (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    pole_neg := fun s => by
      cases s
      · exact ha_pole
      · exact hb_pole
    img_lo := fun s => by
      cases s
      · exact ha_lo
      · exact hb_lo
    img_hi := fun s => by
      cases s
      · exact ha_hi
      · exact hb_hi
  }⟩⟩

/-! ### Derived properties of SchottkyData -/

namespace SchottkyData

variable {Γ : Subgroup SL(2, ℝ)} (sd : SchottkyData Γ)

lemma c_ne_zero (s : Bool) : (sd.gen s) 1 0 ≠ 0 := by
  intro hc
  have h := sd.pole_neg s
  simp only [mobDenom, hc, zero_mul, zero_add] at h
  nlinarith [sq_nonneg ((sd.gen s) 1 1)]

lemma pole_between_M (s : Bool) :
    sd.loM s < -((sd.gen s) 1 1 / (sd.gen s) 1 0) ∧
    -((sd.gen s) 1 1 / (sd.gen s) 1 0) < sd.hiM s := by
  have hc := sd.c_ne_zero s
  have h := sd.pole_neg s
  have hfac : mobDenom (sd.gen s) (sd.loM s) * mobDenom (sd.gen s) (sd.hiM s) =
      (sd.gen s 1 0) ^ 2 *
        ((sd.loM s - -((sd.gen s) 1 1 / (sd.gen s) 1 0)) *
         (sd.hiM s - -((sd.gen s) 1 1 / (sd.gen s) 1 0))) := by
    simp only [mobDenom]; field
  rw [hfac] at h
  have hneg : (sd.loM s - -((sd.gen s) 1 1 / (sd.gen s) 1 0)) *
      (sd.hiM s - -((sd.gen s) 1 1 / (sd.gen s) 1 0)) < 0 :=
    neg_of_mul_neg_right h (sq_pos_of_ne_zero hc).le
  have hlt := sd.hltM s
  constructor <;> by_contra hle <;> push Not at hle <;> nlinarith

lemma img_hiM_lt_loM (s : Bool) : mob (sd.gen s) (sd.hiM s) < mob (sd.gen s) (sd.loM s) := by
  have h := sd.pole_neg s
  have hlo : mobDenom (sd.gen s) (sd.loM s) ≠ 0 := left_ne_zero_of_mul h.ne
  have hhi : mobDenom (sd.gen s) (sd.hiM s) ≠ 0 := right_ne_zero_of_mul h.ne
  have hsub := mob_sub (sd.gen s) (sd.loM s) (sd.hiM s) hlo hhi
  have hpos : 0 < mob (sd.gen s) (sd.loM s) - mob (sd.gen s) (sd.hiM s) := by
    rw [hsub]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (sd.hltM s)) h
  linarith

lemma pole_inv_between (s : Bool) :
    mob (sd.gen s) (sd.hiM s) < (sd.gen s) 0 0 / (sd.gen s) 1 0 ∧
    (sd.gen s) 0 0 / (sd.gen s) 1 0 < mob (sd.gen s) (sd.loM s) := by
  have hc := sd.c_ne_zero s
  have hp := sd.pole_between_M s
  have hdet := det_eq_one (sd.gen s)
  have hhi_pos : 0 < (sd.gen s) 1 0 * mobDenom (sd.gen s) (sd.hiM s) := by
    have : (sd.gen s) 1 0 * mobDenom (sd.gen s) (sd.hiM s) =
        ((sd.gen s) 1 0) ^ 2 * (sd.hiM s - -((sd.gen s) 1 1 / (sd.gen s) 1 0)) := by
      simp only [mobDenom]; field
    rw [this]
    exact mul_pos (sq_pos_of_ne_zero hc) (sub_pos.mpr hp.2)
  have hlo_neg : (sd.gen s) 1 0 * mobDenom (sd.gen s) (sd.loM s) < 0 := by
    have : (sd.gen s) 1 0 * mobDenom (sd.gen s) (sd.loM s) =
        ((sd.gen s) 1 0) ^ 2 * (sd.loM s - -((sd.gen s) 1 1 / (sd.gen s) 1 0)) := by
      simp only [mobDenom]; field
    rw [this]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc) (sub_neg.mpr hp.1)
  have hhi_ne : mobDenom (sd.gen s) (sd.hiM s) ≠ 0 := right_ne_zero_of_mul hhi_pos.ne'
  have hlo_ne : mobDenom (sd.gen s) (sd.loM s) ≠ 0 := right_ne_zero_of_mul hlo_neg.ne
  constructor
  · have hdiff : (sd.gen s) 0 0 / (sd.gen s) 1 0 - mob (sd.gen s) (sd.hiM s) =
        1 / ((sd.gen s) 1 0 * mobDenom (sd.gen s) (sd.hiM s)) := by
      simp only [mob, mobDenom] at hhi_ne ⊢
      rw [div_sub_div _ _ hc hhi_ne]
      congr 1
      linear_combination hdet
    have : 0 < (sd.gen s) 0 0 / (sd.gen s) 1 0 - mob (sd.gen s) (sd.hiM s) := by
      rw [hdiff]; exact one_div_pos.mpr hhi_pos
    linarith
  · have hdiff : mob (sd.gen s) (sd.loM s) - (sd.gen s) 0 0 / (sd.gen s) 1 0 =
        -1 / ((sd.gen s) 1 0 * mobDenom (sd.gen s) (sd.loM s)) := by
      simp only [mob, mobDenom] at hlo_ne ⊢
      rw [div_sub_div _ _ hlo_ne hc]
      congr 1
      · linear_combination -hdet
      · ring
    have : 0 < mob (sd.gen s) (sd.loM s) - (sd.gen s) 0 0 / (sd.gen s) 1 0 := by
      rw [hdiff]; exact div_pos_of_neg_of_neg (by norm_num) hlo_neg
    linarith

lemma pole_pos (s : Bool) :
    mobDenom (sd.gen s)⁻¹ (sd.loP s) * mobDenom (sd.gen s)⁻¹ (sd.hiP s) < 0 := by
  have hc := sd.c_ne_zero s
  have hinv := sd.pole_inv_between s
  have h1 : sd.loP s < (sd.gen s) 0 0 / (sd.gen s) 1 0 := (sd.img_lo s).trans hinv.1
  have h2 : (sd.gen s) 0 0 / (sd.gen s) 1 0 < sd.hiP s := hinv.2.trans (sd.img_hi s)
  have hfac : mobDenom (sd.gen s)⁻¹ (sd.loP s) * mobDenom (sd.gen s)⁻¹ (sd.hiP s) =
      ((sd.gen s) 1 0) ^ 2 *
        ((sd.loP s - (sd.gen s) 0 0 / (sd.gen s) 1 0) *
         (sd.hiP s - (sd.gen s) 0 0 / (sd.gen s) 1 0)) := by
    simp only [mobDenom, inv_10, inv_11]; field
  rw [hfac]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc)
    (mul_neg_of_neg_of_pos (sub_neg.mpr h1) (sub_pos.mpr h2))

lemma inv_img_lo (s : Bool) : sd.loM s < mob (sd.gen s)⁻¹ (sd.hiP s) := by
  have hc := sd.c_ne_zero s
  have hinv := sd.pole_inv_between s
  have hlo_ne : mobDenom (sd.gen s) (sd.loM s) ≠ 0 := left_ne_zero_of_mul (sd.pole_neg s).ne
  have hcancel := (mob_inv_cancel (sd.gen s) (sd.loM s) hlo_ne).2
  have hpos : 0 < mobDenom (sd.gen s)⁻¹ (mob (sd.gen s) (sd.loM s)) *
      mobDenom (sd.gen s)⁻¹ (sd.hiP s) := by
    have hfac : mobDenom (sd.gen s)⁻¹ (mob (sd.gen s) (sd.loM s)) *
        mobDenom (sd.gen s)⁻¹ (sd.hiP s) =
        ((sd.gen s) 1 0) ^ 2 *
          ((mob (sd.gen s) (sd.loM s) - (sd.gen s) 0 0 / (sd.gen s) 1 0) *
           (sd.hiP s - (sd.gen s) 0 0 / (sd.gen s) 1 0)) := by
      simp only [mobDenom, inv_10, inv_11]; field
    rw [hfac]
    exact mul_pos (sq_pos_of_ne_zero hc)
      (mul_pos (sub_pos.mpr hinv.2) (sub_pos.mpr (hinv.2.trans (sd.img_hi s))))
  have hlt := mob_strictMono_of_mul_pos (sd.gen s)⁻¹ (sd.img_hi s) hpos
  rwa [hcancel] at hlt

lemma inv_img_hi (s : Bool) : mob (sd.gen s)⁻¹ (sd.loP s) < sd.hiM s := by
  have hc := sd.c_ne_zero s
  have hinv := sd.pole_inv_between s
  have hhi_ne : mobDenom (sd.gen s) (sd.hiM s) ≠ 0 := right_ne_zero_of_mul (sd.pole_neg s).ne
  have hcancel := (mob_inv_cancel (sd.gen s) (sd.hiM s) hhi_ne).2
  have hpos : 0 < mobDenom (sd.gen s)⁻¹ (sd.loP s) *
      mobDenom (sd.gen s)⁻¹ (mob (sd.gen s) (sd.hiM s)) := by
    have hfac : mobDenom (sd.gen s)⁻¹ (sd.loP s) *
        mobDenom (sd.gen s)⁻¹ (mob (sd.gen s) (sd.hiM s)) =
        ((sd.gen s) 1 0) ^ 2 *
          ((sd.loP s - (sd.gen s) 0 0 / (sd.gen s) 1 0) *
           (mob (sd.gen s) (sd.hiM s) - (sd.gen s) 0 0 / (sd.gen s) 1 0)) := by
      simp only [mobDenom, inv_10, inv_11]; field
    rw [hfac]
    exact mul_pos (sq_pos_of_ne_zero hc)
      (mul_pos_of_neg_of_neg (sub_neg.mpr ((sd.img_lo s).trans hinv.1)) (sub_neg.mpr hinv.1))
  have hlt := mob_strictMono_of_mul_pos (sd.gen s)⁻¹ (sd.img_lo s) hpos
  rwa [hcancel] at hlt

lemma inv_img_hiP_lt_loP (s : Bool) :
    mob (sd.gen s)⁻¹ (sd.hiP s) < mob (sd.gen s)⁻¹ (sd.loP s) := by
  have h := sd.pole_pos s
  have hlo : mobDenom (sd.gen s)⁻¹ (sd.loP s) ≠ 0 := left_ne_zero_of_mul h.ne
  have hhi : mobDenom (sd.gen s)⁻¹ (sd.hiP s) ≠ 0 := right_ne_zero_of_mul h.ne
  have hsub := mob_sub (sd.gen s)⁻¹ (sd.loP s) (sd.hiP s) hlo hhi
  have hpos : 0 < mob (sd.gen s)⁻¹ (sd.loP s) - mob (sd.gen s)⁻¹ (sd.hiP s) := by
    rw [hsub]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (sd.hltP s)) h
  linarith

lemma mobDenom_pos_mul_pos (s t : Bool) {x y : ℝ}
    (hx : sd.loP t ≤ x ∧ x ≤ sd.hiP t) (hy : sd.loP t ≤ y ∧ y ≤ sd.hiP t) :
    0 < mobDenom (sd.gen s) x * mobDenom (sd.gen s) y := by
  have hc := sd.c_ne_zero s
  have hp := sd.pole_between_M s
  have hfac : mobDenom (sd.gen s) x * mobDenom (sd.gen s) y =
      ((sd.gen s) 1 0) ^ 2 *
        ((x - -((sd.gen s) 1 1 / (sd.gen s) 1 0)) *
         (y - -((sd.gen s) 1 1 / (sd.gen s) 1 0))) := by
    simp only [mobDenom]; field
  rw [hfac]
  refine mul_pos (sq_pos_of_ne_zero hc) ?_
  rcases sd.disj_PM t s with hlt | hgt
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · exact mul_pos (by linarith) (by linarith)

lemma mobDenom_pos_ne_zero (s t : Bool) {x : ℝ} (hx : sd.loP t ≤ x ∧ x ≤ sd.hiP t) :
    mobDenom (sd.gen s) x ≠ 0 :=
  left_ne_zero_of_mul (sd.mobDenom_pos_mul_pos s t hx hx).ne'

lemma mob_pos_maps_into (s t : Bool) {x : ℝ} (hx : sd.loP t ≤ x ∧ x ≤ sd.hiP t) :
    mob (sd.gen s) (sd.hiM s) < mob (sd.gen s) x ∧
    mob (sd.gen s) x < mob (sd.gen s) (sd.loM s) := by
  have hxne := sd.mobDenom_pos_ne_zero s t hx
  have hpole := sd.pole_neg s
  have hlone : mobDenom (sd.gen s) (sd.loM s) ≠ 0 := left_ne_zero_of_mul hpole.ne
  have hhine : mobDenom (sd.gen s) (sd.hiM s) ≠ 0 := right_ne_zero_of_mul hpole.ne
  have hprod : (mob (sd.gen s) x - mob (sd.gen s) (sd.loM s)) *
      (mob (sd.gen s) x - mob (sd.gen s) (sd.hiM s)) < 0 := by
    rw [mob_sub (sd.gen s) x (sd.loM s) hxne hlone,
      mob_sub (sd.gen s) x (sd.hiM s) hxne hhine, div_mul_div_comm]
    have hnum : 0 < (x - sd.loM s) * (x - sd.hiM s) := by
      have hm := sd.hltM s
      rcases sd.disj_PM t s with hlt | hgt
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · exact mul_pos (by linarith) (by linarith)
    have hden : mobDenom (sd.gen s) x * mobDenom (sd.gen s) (sd.loM s) *
        (mobDenom (sd.gen s) x * mobDenom (sd.gen s) (sd.hiM s)) < 0 := by
      have : mobDenom (sd.gen s) x * mobDenom (sd.gen s) (sd.loM s) *
          (mobDenom (sd.gen s) x * mobDenom (sd.gen s) (sd.hiM s)) =
          mobDenom (sd.gen s) x ^ 2 *
            (mobDenom (sd.gen s) (sd.loM s) * mobDenom (sd.gen s) (sd.hiM s)) := by ring
      rw [this]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hxne) hpole
    exact div_neg_of_pos_of_neg hnum hden
  have hlt := sd.img_hiM_lt_loM s
  constructor <;> by_contra hle <;> push Not at hle <;> nlinarith

lemma mobDenom_neg_mul_pos (s t : Bool) {x y : ℝ}
    (hx : sd.loM t ≤ x ∧ x ≤ sd.hiM t) (hy : sd.loM t ≤ y ∧ y ≤ sd.hiM t) :
    0 < mobDenom (sd.gen s)⁻¹ x * mobDenom (sd.gen s)⁻¹ y := by
  have hc := sd.c_ne_zero s
  have hinv := sd.pole_inv_between s
  have h1 : sd.loP s < (sd.gen s) 0 0 / (sd.gen s) 1 0 := (sd.img_lo s).trans hinv.1
  have h2 : (sd.gen s) 0 0 / (sd.gen s) 1 0 < sd.hiP s := hinv.2.trans (sd.img_hi s)
  have hfac : mobDenom (sd.gen s)⁻¹ x * mobDenom (sd.gen s)⁻¹ y =
      ((sd.gen s) 1 0) ^ 2 *
        ((x - (sd.gen s) 0 0 / (sd.gen s) 1 0) *
         (y - (sd.gen s) 0 0 / (sd.gen s) 1 0)) := by
    simp only [mobDenom, inv_10, inv_11]; field
  rw [hfac]
  refine mul_pos (sq_pos_of_ne_zero hc) ?_
  rcases sd.disj_PM s t with hlt | hgt
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

lemma mobDenom_neg_ne_zero (s t : Bool) {x : ℝ} (hx : sd.loM t ≤ x ∧ x ≤ sd.hiM t) :
    mobDenom (sd.gen s)⁻¹ x ≠ 0 :=
  left_ne_zero_of_mul (sd.mobDenom_neg_mul_pos s t hx hx).ne'

lemma mob_neg_maps_into (s t : Bool) {x : ℝ} (hx : sd.loM t ≤ x ∧ x ≤ sd.hiM t) :
    mob (sd.gen s)⁻¹ (sd.hiP s) < mob (sd.gen s)⁻¹ x ∧
    mob (sd.gen s)⁻¹ x < mob (sd.gen s)⁻¹ (sd.loP s) := by
  have hxne := sd.mobDenom_neg_ne_zero s t hx
  have hpole := sd.pole_pos s
  have hlone : mobDenom (sd.gen s)⁻¹ (sd.loP s) ≠ 0 := left_ne_zero_of_mul hpole.ne
  have hhine : mobDenom (sd.gen s)⁻¹ (sd.hiP s) ≠ 0 := right_ne_zero_of_mul hpole.ne
  have hprod : (mob (sd.gen s)⁻¹ x - mob (sd.gen s)⁻¹ (sd.loP s)) *
      (mob (sd.gen s)⁻¹ x - mob (sd.gen s)⁻¹ (sd.hiP s)) < 0 := by
    rw [mob_sub (sd.gen s)⁻¹ x (sd.loP s) hxne hlone,
      mob_sub (sd.gen s)⁻¹ x (sd.hiP s) hxne hhine, div_mul_div_comm]
    have hnum : 0 < (x - sd.loP s) * (x - sd.hiP s) := by
      have hp := sd.hltP s
      rcases sd.disj_PM s t with hlt | hgt
      · exact mul_pos (by linarith) (by linarith)
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have hden : mobDenom (sd.gen s)⁻¹ x * mobDenom (sd.gen s)⁻¹ (sd.loP s) *
        (mobDenom (sd.gen s)⁻¹ x * mobDenom (sd.gen s)⁻¹ (sd.hiP s)) < 0 := by
      have : mobDenom (sd.gen s)⁻¹ x * mobDenom (sd.gen s)⁻¹ (sd.loP s) *
          (mobDenom (sd.gen s)⁻¹ x * mobDenom (sd.gen s)⁻¹ (sd.hiP s)) =
          mobDenom (sd.gen s)⁻¹ x ^ 2 *
            (mobDenom (sd.gen s)⁻¹ (sd.loP s) * mobDenom (sd.gen s)⁻¹ (sd.hiP s)) := by ring
      rw [this]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hxne) hpole
    exact div_neg_of_pos_of_neg hnum hden
  have hlt := sd.inv_img_hiP_lt_loP s
  constructor <;> by_contra hle <;> push Not at hle <;> nlinarith

noncomputable def eps : ℝ :=
  min
    (min (min (mob (sd.gen false) (sd.hiM false) - sd.loP false)
              (sd.hiP false - mob (sd.gen false) (sd.loM false)))
         (min (mob (sd.gen true) (sd.hiM true) - sd.loP true)
              (sd.hiP true - mob (sd.gen true) (sd.loM true))))
    (min
      (min (min (mob (sd.gen false)⁻¹ (sd.loM false) - mob (sd.gen false)⁻¹ (sd.hiP false))
                (mob (sd.gen false)⁻¹ (sd.loP false) - mob (sd.gen false)⁻¹ (sd.hiM false)))
           (min (mob (sd.gen false)⁻¹ (sd.loM true) - mob (sd.gen false)⁻¹ (sd.hiP false))
                (mob (sd.gen false)⁻¹ (sd.loP false) - mob (sd.gen false)⁻¹ (sd.hiM true))))
      (min (min (mob (sd.gen true)⁻¹ (sd.loM false) - mob (sd.gen true)⁻¹ (sd.hiP true))
                (mob (sd.gen true)⁻¹ (sd.loP true) - mob (sd.gen true)⁻¹ (sd.hiM false)))
           (min (mob (sd.gen true)⁻¹ (sd.loM true) - mob (sd.gen true)⁻¹ (sd.hiP true))
                (mob (sd.gen true)⁻¹ (sd.loP true) - mob (sd.gen true)⁻¹ (sd.hiM true)))))

lemma eps_pos : 0 < sd.eps := by
  have hM : ∀ t : Bool, (sd.loM t ≤ sd.loM t ∧ sd.loM t ≤ sd.hiM t) ∧
      (sd.loM t ≤ sd.hiM t ∧ sd.hiM t ≤ sd.hiM t) := fun t =>
    ⟨⟨le_rfl, (sd.hltM t).le⟩, ⟨(sd.hltM t).le, le_rfl⟩⟩
  dsimp only [eps]
  refine lt_min (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_))
    (lt_min (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)))
  · linarith [sd.img_lo false]
  · linarith [sd.img_hi false]
  · linarith [sd.img_lo true]
  · linarith [sd.img_hi true]
  · linarith [(sd.mob_neg_maps_into false false (hM false).1).1]
  · linarith [(sd.mob_neg_maps_into false false (hM false).2).2]
  · linarith [(sd.mob_neg_maps_into false true (hM true).1).1]
  · linarith [(sd.mob_neg_maps_into false true (hM true).2).2]
  · linarith [(sd.mob_neg_maps_into true false (hM false).1).1]
  · linarith [(sd.mob_neg_maps_into true false (hM false).2).2]
  · linarith [(sd.mob_neg_maps_into true true (hM true).1).1]
  · linarith [(sd.mob_neg_maps_into true true (hM true).2).2]

lemma mob_pos_margin (s t : Bool) {x : ℝ} (hx : sd.loP t ≤ x ∧ x ≤ sd.hiP t) :
    sd.loP s + sd.eps ≤ mob (sd.gen s) x ∧ mob (sd.gen s) x ≤ sd.hiP s - sd.eps := by
  have hm := sd.mob_pos_maps_into s t hx
  have heps : sd.eps ≤ mob (sd.gen s) (sd.hiM s) - sd.loP s ∧
      sd.eps ≤ sd.hiP s - mob (sd.gen s) (sd.loM s) := by
    cases s
    · exact ⟨(min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
             (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))⟩
    · exact ⟨(min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
             (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  constructor <;> linarith

lemma mob_neg_margin (s t : Bool) {x : ℝ} (hx : sd.loM t ≤ x ∧ x ≤ sd.hiM t) :
    mob (sd.gen s)⁻¹ (sd.hiP s) + sd.eps ≤ mob (sd.gen s)⁻¹ x ∧
    mob (sd.gen s)⁻¹ x ≤ mob (sd.gen s)⁻¹ (sd.loP s) - sd.eps := by
  have hlo : mob (sd.gen s)⁻¹ (sd.loM t) ≤ mob (sd.gen s)⁻¹ x := by
    rcases hx.1.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (mob_strictMono_of_mul_pos _ hlt
        (sd.mobDenom_neg_mul_pos s t ⟨le_rfl, (sd.hltM t).le⟩ hx)).le
  have hhi : mob (sd.gen s)⁻¹ x ≤ mob (sd.gen s)⁻¹ (sd.hiM t) := by
    rcases hx.2.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (mob_strictMono_of_mul_pos _ hlt
        (sd.mobDenom_neg_mul_pos s t hx ⟨(sd.hltM t).le, le_rfl⟩)).le
  have heps : sd.eps ≤ mob (sd.gen s)⁻¹ (sd.loM t) - mob (sd.gen s)⁻¹ (sd.hiP s) ∧
      sd.eps ≤ mob (sd.gen s)⁻¹ (sd.loP s) - mob (sd.gen s)⁻¹ (sd.hiM t) := by
    cases s <;> cases t
    · exact ⟨(min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
             (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))⟩
    · exact ⟨(min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
             (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
    · exact ⟨(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
             (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))⟩
    · exact ⟨(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
             (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  constructor <;> linarith

lemma halfDisk_pingpong_pos (s : Bool) {z : ℍ} (hz : ¬ inOpenHalfDisk (sd.loM s) (sd.hiM s) z) :
    inOpenHalfDisk (sd.loP s) (sd.hiP s) (sd.gen s • z) := by
  have hpole := sd.pole_neg s
  have hlone : mobDenom (sd.gen s) (sd.loM s) ≠ 0 := left_ne_zero_of_mul hpole.ne
  have hhine : mobDenom (sd.gen s) (sd.hiM s) ≠ 0 := right_ne_zero_of_mul hpole.ne
  have htr := halfDisk_transform (sd.gen s) (sd.loM s) (sd.hiM s) hlone hhine z
  have hnorm_pos : 0 < Complex.normSq (((sd.gen s) 1 0 : ℂ) * z + (sd.gen s) 1 1) :=
    Complex.normSq_pos.mpr (sl_denom_ne_zero (sd.gen s) z)
  have hden_neg : Complex.normSq (((sd.gen s) 1 0 : ℂ) * z + (sd.gen s) 1 1) *
      mobDenom (sd.gen s) (sd.loM s) * mobDenom (sd.gen s) (sd.hiM s) < 0 := by
    rw [mul_assoc]; exact mul_neg_of_pos_of_neg hnorm_pos hpole
  simp only [inOpenHalfDisk, not_lt] at hz ⊢
  have hle : ((sd.gen s • z).re - mob (sd.gen s) (sd.loM s)) *
      ((sd.gen s • z).re - mob (sd.gen s) (sd.hiM s)) + (sd.gen s • z).im ^ 2 ≤ 0 := by
    rw [htr]; exact div_nonpos_of_nonneg_of_nonpos hz hden_neg.le
  have hbet : mob (sd.gen s) (sd.hiM s) < (sd.gen s • z).re ∧
      (sd.gen s • z).re < mob (sd.gen s) (sd.loM s) := by
    have him : 0 < (sd.gen s • z).im ^ 2 := sq_pos_of_pos (sd.gen s • z).im_pos
    have hlt := sd.img_hiM_lt_loM s
    constructor <;> by_contra h' <;> push Not at h' <;> nlinarith
  have h1 := sd.img_lo s
  have h2 := sd.img_hi s
  nlinarith

lemma halfDisk_pingpong_neg (s : Bool) {z : ℍ} (hz : ¬ inOpenHalfDisk (sd.loP s) (sd.hiP s) z) :
    inOpenHalfDisk (sd.loM s) (sd.hiM s) ((sd.gen s)⁻¹ • z) := by
  have hpole := sd.pole_pos s
  have hlone : mobDenom (sd.gen s)⁻¹ (sd.loP s) ≠ 0 := left_ne_zero_of_mul hpole.ne
  have hhine : mobDenom (sd.gen s)⁻¹ (sd.hiP s) ≠ 0 := right_ne_zero_of_mul hpole.ne
  have htr := halfDisk_transform (sd.gen s)⁻¹ (sd.loP s) (sd.hiP s) hlone hhine z
  have hnorm_pos : 0 < Complex.normSq ((((sd.gen s)⁻¹ : SL(2, ℝ)) 1 0 : ℂ) * z +
      ((sd.gen s)⁻¹ : SL(2, ℝ)) 1 1) :=
    Complex.normSq_pos.mpr (sl_denom_ne_zero (sd.gen s)⁻¹ z)
  have hden_neg : Complex.normSq ((((sd.gen s)⁻¹ : SL(2, ℝ)) 1 0 : ℂ) * z +
      ((sd.gen s)⁻¹ : SL(2, ℝ)) 1 1) *
      mobDenom (sd.gen s)⁻¹ (sd.loP s) * mobDenom (sd.gen s)⁻¹ (sd.hiP s) < 0 := by
    rw [mul_assoc]; exact mul_neg_of_pos_of_neg hnorm_pos hpole
  simp only [inOpenHalfDisk, not_lt] at hz ⊢
  have hle : (((sd.gen s)⁻¹ • z).re - mob (sd.gen s)⁻¹ (sd.loP s)) *
      (((sd.gen s)⁻¹ • z).re - mob (sd.gen s)⁻¹ (sd.hiP s)) + ((sd.gen s)⁻¹ • z).im ^ 2 ≤ 0 := by
    rw [htr]; exact div_nonpos_of_nonneg_of_nonpos hz hden_neg.le
  have hbet : mob (sd.gen s)⁻¹ (sd.hiP s) < ((sd.gen s)⁻¹ • z).re ∧
      ((sd.gen s)⁻¹ • z).re < mob (sd.gen s)⁻¹ (sd.loP s) := by
    have him : 0 < ((sd.gen s)⁻¹ • z).im ^ 2 := sq_pos_of_pos ((sd.gen s)⁻¹ • z).im_pos
    have hlt := sd.inv_img_hiP_lt_loP s
    constructor <;> by_contra h' <;> push Not at h' <;> nlinarith
  have h1 := sd.inv_img_lo s
  have h2 := sd.inv_img_hi s
  nlinarith

lemma halfDisk_small_neg_of_inOpenP (s : Bool) {z : ℍ}
    (hz : inOpenHalfDisk (sd.loP s) (sd.hiP s) z) :
    ¬ inOpenHalfDisk (mob (sd.gen s)⁻¹ (sd.hiP s)) (mob (sd.gen s)⁻¹ (sd.loP s))
      ((sd.gen s)⁻¹ • z) := by
  have hpole := sd.pole_pos s
  have hlone : mobDenom (sd.gen s)⁻¹ (sd.loP s) ≠ 0 := left_ne_zero_of_mul hpole.ne
  have hhine : mobDenom (sd.gen s)⁻¹ (sd.hiP s) ≠ 0 := right_ne_zero_of_mul hpole.ne
  have htr := halfDisk_transform (sd.gen s)⁻¹ (sd.loP s) (sd.hiP s) hlone hhine z
  have hnorm_pos : 0 < Complex.normSq ((((sd.gen s)⁻¹ : SL(2, ℝ)) 1 0 : ℂ) * z +
      ((sd.gen s)⁻¹ : SL(2, ℝ)) 1 1) :=
    Complex.normSq_pos.mpr (sl_denom_ne_zero (sd.gen s)⁻¹ z)
  have hden_neg : Complex.normSq ((((sd.gen s)⁻¹ : SL(2, ℝ)) 1 0 : ℂ) * z +
      ((sd.gen s)⁻¹ : SL(2, ℝ)) 1 1) *
      mobDenom (sd.gen s)⁻¹ (sd.loP s) * mobDenom (sd.gen s)⁻¹ (sd.hiP s) < 0 := by
    rw [mul_assoc]; exact mul_neg_of_pos_of_neg hnorm_pos hpole
  simp only [inOpenHalfDisk, not_lt] at hz ⊢
  have hpos : 0 < (((sd.gen s)⁻¹ • z).re - mob (sd.gen s)⁻¹ (sd.loP s)) *
      (((sd.gen s)⁻¹ • z).re - mob (sd.gen s)⁻¹ (sd.hiP s)) + ((sd.gen s)⁻¹ • z).im ^ 2 := by
    rw [htr]; exact div_pos_of_neg_of_neg hz hden_neg
  linarith

lemma halfDisk_disj_PM (s t : Bool) {z : ℍ} (hz : inOpenHalfDisk (sd.loM t) (sd.hiM t) z) :
    ¬ inOpenHalfDisk (sd.loP s) (sd.hiP s) z := by
  simp only [inOpenHalfDisk, not_lt] at hz ⊢
  have him : 0 < z.im ^ 2 := sq_pos_of_pos z.im_pos
  have hbet : sd.loM t < z.re ∧ z.re < sd.hiM t := by
    have hlt := sd.hltM t
    constructor <;> by_contra h' <;> push Not at h' <;> nlinarith
  have hp := sd.hltP s
  rcases sd.disj_PM s t with hlt | hgt <;> nlinarith

/-! ### Section 7: Positive words, nested intervals, fixed points, dynamics, and Crect -/

def evalWord : List Bool → SL(2, ℝ)
  | [] => 1
  | s :: l => sd.gen s * evalWord l

def evalWordInv : List Bool → SL(2, ℝ)
  | [] => 1
  | s :: l => (sd.gen s)⁻¹ * evalWordInv l

lemma evalWord_mem (l : List Bool) : sd.evalWord l ∈ Γ := by
  induction l with
  | nil => exact Γ.one_mem
  | cons s t ih => exact Γ.mul_mem (sd.mem s) ih

lemma evalWord_append (l1 l2 : List Bool) :
    sd.evalWord (l1 ++ l2) = sd.evalWord l1 * sd.evalWord l2 := by
  induction l1 with
  | nil => simp [evalWord]
  | cons s t ih => simp [evalWord, ih, mul_assoc]

lemma evalWordInv_append (l1 l2 : List Bool) :
    sd.evalWordInv (l1 ++ l2) = sd.evalWordInv l1 * sd.evalWordInv l2 := by
  induction l1 with
  | nil => simp [evalWordInv]
  | cons s t ih => simp [evalWordInv, ih, mul_assoc]

lemma evalWord_inv (l : List Bool) : (sd.evalWord l)⁻¹ = sd.evalWordInv l.reverse := by
  induction l with
  | nil => simp [evalWord, evalWordInv]
  | cons s t ih =>
    rw [evalWord, mul_inv_rev, ih, List.reverse_cons, evalWordInv_append]
    simp [evalWordInv]

noncomputable def loPos : Bool → List Bool → ℝ
  | s, [] => sd.loP s
  | s, t :: l => mob (sd.gen s) (loPos t l)

noncomputable def hiPos : Bool → List Bool → ℝ
  | s, [] => sd.hiP s
  | s, t :: l => mob (sd.gen s) (hiPos t l)

noncomputable def loNeg : Bool → List Bool → ℝ
  | s, [] => sd.loM s
  | s, t :: l => mob (sd.gen s)⁻¹ (loNeg t l)

noncomputable def hiNeg : Bool → List Bool → ℝ
  | s, [] => sd.hiM s
  | s, t :: l => mob (sd.gen s)⁻¹ (hiNeg t l)

lemma loPos_hiPos_props (l : List Bool) (s : Bool) :
    sd.loP s ≤ sd.loPos s l ∧ sd.loPos s l < sd.hiPos s l ∧ sd.hiPos s l ≤ sd.hiP s := by
  induction l generalizing s with
  | nil => exact ⟨le_rfl, sd.hltP s, le_rfl⟩
  | cons t r ih =>
    obtain ⟨h1, h2, h3⟩ := ih t
    have hlo_mem : sd.loP t ≤ sd.loPos t r ∧ sd.loPos t r ≤ sd.hiP t := ⟨h1, h2.le.trans h3⟩
    have hhi_mem : sd.loP t ≤ sd.hiPos t r ∧ sd.hiPos t r ≤ sd.hiP t := ⟨h1.trans h2.le, h3⟩
    have hm1 := sd.mob_pos_maps_into s t hlo_mem
    have hm2 := sd.mob_pos_maps_into s t hhi_mem
    have hlt := mob_strictMono_of_mul_pos (sd.gen s) h2 (sd.mobDenom_pos_mul_pos s t hlo_mem hhi_mem)
    exact ⟨(sd.img_lo s).le.trans hm1.1.le, hlt, hm2.2.le.trans (sd.img_hi s).le⟩

lemma loPos_hiPos_margin (s t : Bool) (l : List Bool) :
    sd.loP s + sd.eps ≤ sd.loPos s (t :: l) ∧ sd.hiPos s (t :: l) ≤ sd.hiP s - sd.eps := by
  obtain ⟨h1, h2, h3⟩ := sd.loPos_hiPos_props l t
  have hlo := sd.mob_pos_margin s t ⟨h1, h2.le.trans h3⟩
  have hhi := sd.mob_pos_margin s t ⟨h1.trans h2.le, h3⟩
  exact ⟨hlo.1, hhi.2⟩

lemma loNeg_hiNeg_props (l : List Bool) (s : Bool) :
    sd.loM s ≤ sd.loNeg s l ∧ sd.loNeg s l < sd.hiNeg s l ∧ sd.hiNeg s l ≤ sd.hiM s := by
  induction l generalizing s with
  | nil => exact ⟨le_rfl, sd.hltM s, le_rfl⟩
  | cons t r ih =>
    obtain ⟨h1, h2, h3⟩ := ih t
    have hlo_mem : sd.loM t ≤ sd.loNeg t r ∧ sd.loNeg t r ≤ sd.hiM t := ⟨h1, h2.le.trans h3⟩
    have hhi_mem : sd.loM t ≤ sd.hiNeg t r ∧ sd.hiNeg t r ≤ sd.hiM t := ⟨h1.trans h2.le, h3⟩
    have hm1 := sd.mob_neg_maps_into s t hlo_mem
    have hm2 := sd.mob_neg_maps_into s t hhi_mem
    have hlt := mob_strictMono_of_mul_pos (sd.gen s)⁻¹ h2 (sd.mobDenom_neg_mul_pos s t hlo_mem hhi_mem)
    exact ⟨(sd.inv_img_lo s).le.trans hm1.1.le, hlt, hm2.2.le.trans (sd.inv_img_hi s).le⟩

lemma loNeg_hiNeg_margin (s t : Bool) (l : List Bool) :
    mob (sd.gen s)⁻¹ (sd.hiP s) + sd.eps ≤ sd.loNeg s (t :: l) ∧
    sd.hiNeg s (t :: l) ≤ mob (sd.gen s)⁻¹ (sd.loP s) - sd.eps := by
  obtain ⟨h1, h2, h3⟩ := sd.loNeg_hiNeg_props l t
  have hlo := sd.mob_neg_margin s t ⟨h1, h2.le.trans h3⟩
  have hhi := sd.mob_neg_margin s t ⟨h1.trans h2.le, h3⟩
  exact ⟨hlo.1, hhi.2⟩

lemma loPos_hiPos_append (l1 l2 : List Bool) (s : Bool) :
    sd.loPos s l1 ≤ sd.loPos s (l1 ++ l2) ∧ sd.hiPos s (l1 ++ l2) ≤ sd.hiPos s l1 := by
  induction l1 generalizing s with
  | nil =>
    have hp := sd.loPos_hiPos_props l2 s
    exact ⟨hp.1, hp.2.2⟩
  | cons t r ih =>
    obtain ⟨hlo, hhi⟩ := ih t
    obtain ⟨a1, a2, a3⟩ := sd.loPos_hiPos_props r t
    obtain ⟨b1, b2, b3⟩ := sd.loPos_hiPos_props (r ++ l2) t
    have hlo' : sd.loPos s (t :: r) ≤ sd.loPos s (t :: (r ++ l2)) := by
      simp only [loPos]
      rcases hlo.eq_or_lt with heq | hlt
      · rw [heq]
      · exact (mob_strictMono_of_mul_pos _ hlt
          (sd.mobDenom_pos_mul_pos s t ⟨a1, a2.le.trans a3⟩ ⟨b1, b2.le.trans b3⟩)).le
    have hhi' : sd.hiPos s (t :: (r ++ l2)) ≤ sd.hiPos s (t :: r) := by
      simp only [hiPos]
      rcases hhi.eq_or_lt with heq | hlt
      · rw [heq]
      · exact (mob_strictMono_of_mul_pos _ hlt
          (sd.mobDenom_pos_mul_pos s t ⟨b1.trans b2.le, b3⟩ ⟨a1.trans a2.le, a3⟩)).le
    exact ⟨hlo', hhi'⟩

lemma loNeg_hiNeg_append (l1 l2 : List Bool) (s : Bool) :
    sd.loNeg s l1 ≤ sd.loNeg s (l1 ++ l2) ∧ sd.hiNeg s (l1 ++ l2) ≤ sd.hiNeg s l1 := by
  induction l1 generalizing s with
  | nil =>
    have hp := sd.loNeg_hiNeg_props l2 s
    exact ⟨hp.1, hp.2.2⟩
  | cons t r ih =>
    obtain ⟨hlo, hhi⟩ := ih t
    obtain ⟨a1, a2, a3⟩ := sd.loNeg_hiNeg_props r t
    obtain ⟨b1, b2, b3⟩ := sd.loNeg_hiNeg_props (r ++ l2) t
    have hlo' : sd.loNeg s (t :: r) ≤ sd.loNeg s (t :: (r ++ l2)) := by
      simp only [loNeg]
      rcases hlo.eq_or_lt with heq | hlt
      · rw [heq]
      · exact (mob_strictMono_of_mul_pos _ hlt
          (sd.mobDenom_neg_mul_pos s t ⟨a1, a2.le.trans a3⟩ ⟨b1, b2.le.trans b3⟩)).le
    have hhi' : sd.hiNeg s (t :: (r ++ l2)) ≤ sd.hiNeg s (t :: r) := by
      simp only [hiNeg]
      rcases hhi.eq_or_lt with heq | hlt
      · rw [heq]
      · exact (mob_strictMono_of_mul_pos _ hlt
          (sd.mobDenom_neg_mul_pos s t ⟨b1.trans b2.le, b3⟩ ⟨a1.trans a2.le, a3⟩)).le
    exact ⟨hlo', hhi'⟩

lemma mob_evalWord_mem (l : List Bool) (s t : Bool) {x : ℝ}
    (hx : sd.loP t ≤ x ∧ x ≤ sd.hiP t) :
    mobDenom (sd.evalWord (s :: l)) x ≠ 0 ∧
    sd.loPos s l ≤ mob (sd.evalWord (s :: l)) x ∧
    mob (sd.evalWord (s :: l)) x ≤ sd.hiPos s l := by
  induction l generalizing s with
  | nil =>
    have h1 : sd.evalWord [s] = sd.gen s := by simp [evalWord]
    rw [h1]
    have hne := sd.mobDenom_pos_ne_zero s t hx
    have hm := sd.mob_pos_maps_into s t hx
    exact ⟨hne, (sd.img_lo s).le.trans hm.1.le, hm.2.le.trans (sd.img_hi s).le⟩
  | cons u r ih =>
    obtain ⟨hne_r, hlo_r, hhi_r⟩ := ih u
    obtain ⟨p1, p2, p3⟩ := sd.loPos_hiPos_props r u
    have hmem_y : sd.loP u ≤ mob (sd.evalWord (u :: r)) x ∧
        mob (sd.evalWord (u :: r)) x ≤ sd.hiP u := ⟨p1.trans hlo_r, hhi_r.trans p3⟩
    have hne_s := sd.mobDenom_pos_ne_zero s u hmem_y
    have hden : mobDenom (sd.evalWord (s :: u :: r)) x ≠ 0 := by
      rw [evalWord, mobDenom_mul _ _ _ hne_r]
      exact mul_ne_zero hne_s hne_r
    have hmob : mob (sd.evalWord (s :: u :: r)) x =
        mob (sd.gen s) (mob (sd.evalWord (u :: r)) x) := by
      rw [evalWord, mob_mul _ _ _ hne_r hne_s]
    refine ⟨hden, ?_, ?_⟩
    · rw [hmob, loPos]
      rcases hlo_r.eq_or_lt with heq | hlt
      · rw [heq]
      · exact (mob_strictMono_of_mul_pos _ hlt
          (sd.mobDenom_pos_mul_pos s u ⟨p1, p2.le.trans p3⟩ hmem_y)).le
    · rw [hmob, hiPos]
      rcases hhi_r.eq_or_lt with heq | hlt
      · rw [heq]
      · exact (mob_strictMono_of_mul_pos _ hlt
          (sd.mobDenom_pos_mul_pos s u hmem_y ⟨p1.trans p2.le, p3⟩)).le

lemma mob_evalWordInv_mem (l : List Bool) (s t : Bool) {x : ℝ}
    (hx : sd.loM t ≤ x ∧ x ≤ sd.hiM t) :
    mobDenom (sd.evalWordInv (s :: l)) x ≠ 0 ∧
    sd.loNeg s l ≤ mob (sd.evalWordInv (s :: l)) x ∧
    mob (sd.evalWordInv (s :: l)) x ≤ sd.hiNeg s l := by
  induction l generalizing s with
  | nil =>
    have h1 : sd.evalWordInv [s] = (sd.gen s)⁻¹ := by simp [evalWordInv]
    rw [h1]
    have hne := sd.mobDenom_neg_ne_zero s t hx
    have hm := sd.mob_neg_maps_into s t hx
    exact ⟨hne, (sd.inv_img_lo s).le.trans hm.1.le, hm.2.le.trans (sd.inv_img_hi s).le⟩
  | cons u r ih =>
    obtain ⟨hne_r, hlo_r, hhi_r⟩ := ih u
    obtain ⟨p1, p2, p3⟩ := sd.loNeg_hiNeg_props r u
    have hmem_y : sd.loM u ≤ mob (sd.evalWordInv (u :: r)) x ∧
        mob (sd.evalWordInv (u :: r)) x ≤ sd.hiM u := ⟨p1.trans hlo_r, hhi_r.trans p3⟩
    have hne_s := sd.mobDenom_neg_ne_zero s u hmem_y
    have hden : mobDenom (sd.evalWordInv (s :: u :: r)) x ≠ 0 := by
      rw [evalWordInv, mobDenom_mul _ _ _ hne_r]
      exact mul_ne_zero hne_s hne_r
    have hmob : mob (sd.evalWordInv (s :: u :: r)) x =
        mob (sd.gen s)⁻¹ (mob (sd.evalWordInv (u :: r)) x) := by
      rw [evalWordInv, mob_mul _ _ _ hne_r hne_s]
    refine ⟨hden, ?_, ?_⟩
    · rw [hmob, loNeg]
      rcases hlo_r.eq_or_lt with heq | hlt
      · rw [heq]
      · exact (mob_strictMono_of_mul_pos _ hlt
          (sd.mobDenom_neg_mul_pos s u ⟨p1, p2.le.trans p3⟩ hmem_y)).le
    · rw [hmob, hiNeg]
      rcases hhi_r.eq_or_lt with heq | hlt
      · rw [heq]
      · exact (mob_strictMono_of_mul_pos _ hlt
          (sd.mobDenom_neg_mul_pos s u hmem_y ⟨p1.trans p2.le, p3⟩)).le

lemma mob_disj_intervals (g : SL(2, ℝ)) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hbc : b < c)
    (h1 : 0 < mobDenom g a * mobDenom g b) (h2 : 0 < mobDenom g c * mobDenom g d) :
    mob g b < mob g c ∨ mob g d < mob g a := by
  have ha : mobDenom g a ≠ 0 := left_ne_zero_of_mul h1.ne'
  have hb : mobDenom g b ≠ 0 := right_ne_zero_of_mul h1.ne'
  have hc : mobDenom g c ≠ 0 := left_ne_zero_of_mul h2.ne'
  have hd : mobDenom g d ≠ 0 := right_ne_zero_of_mul h2.ne'
  rcases lt_or_gt_of_ne (mul_ne_zero hb hc) with hneg | hpos
  · right
    have had_neg : mobDenom g a * mobDenom g d < 0 := by
      have hprod : (mobDenom g a * mobDenom g b) * (mobDenom g c * mobDenom g d) *
          (mobDenom g b * mobDenom g c) =
          (mobDenom g b) ^ 2 * (mobDenom g c) ^ 2 * (mobDenom g a * mobDenom g d) := by ring
      have hlhs_neg : (mobDenom g a * mobDenom g b) * (mobDenom g c * mobDenom g d) *
          (mobDenom g b * mobDenom g c) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos h1 h2) hneg
      rw [hprod] at hlhs_neg
      exact neg_of_mul_neg_right hlhs_neg (mul_pos (sq_pos_of_ne_zero hb) (sq_pos_of_ne_zero hc)).le
    have hsub := mob_sub g d a hd ha
    have hlt : mob g d - mob g a < 0 := by
      rw [hsub]
      exact div_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
  · left
    exact mob_strictMono_of_mul_pos g hbc hpos

lemma pos_interval_disj : ∀ (m : ℕ) (s1 s2 : Bool) (l1 l2 : List Bool),
    l1.length = m → l2.length = m → (s1, l1) ≠ (s2, l2) →
    sd.hiPos s1 l1 < sd.loPos s2 l2 ∨ sd.hiPos s2 l2 < sd.loPos s1 l1 := by
  intro m
  induction m with
  | zero =>
    intro s1 s2 l1 l2 hl1 hl2 hne
    rw [List.length_eq_zero_iff] at hl1 hl2
    subst hl1 hl2
    have hs : s1 ≠ s2 := fun h => hne (by simp [h])
    cases s1 <;> cases s2
    · exact absurd rfl hs
    · exact sd.disj_PP
    · exact sd.disj_PP.symm
    · exact absurd rfl hs
  | succ k ih =>
    intro s1 s2 l1 l2 hl1 hl2 hne
    rcases l1 with _ | ⟨t1, r1⟩
    · simp at hl1
    rcases l2 with _ | ⟨t2, r2⟩
    · simp at hl2
    by_cases hs : s1 = s2
    · subst hs
      have hne' : (t1, r1) ≠ (t2, r2) := fun h => hne (by cases h; rfl)
      have hdisj := ih t1 t2 r1 r2 (by simpa using hl1) (by simpa using hl2) hne'
      obtain ⟨a1, a2, a3⟩ := sd.loPos_hiPos_props r1 t1
      obtain ⟨b1, b2, b3⟩ := sd.loPos_hiPos_props r2 t2
      have hm1 := sd.mobDenom_pos_mul_pos s1 t1 ⟨a1, a2.le.trans a3⟩ ⟨a1.trans a2.le, a3⟩
      have hm2 := sd.mobDenom_pos_mul_pos s1 t2 ⟨b1, b2.le.trans b3⟩ ⟨b1.trans b2.le, b3⟩
      simp only [loPos, hiPos]
      rcases hdisj with hlt | hgt
      · exact mob_disj_intervals (sd.gen s1) a2 b2 hlt hm1 hm2
      · exact (mob_disj_intervals (sd.gen s1) b2 a2 hgt hm2 hm1).symm
    · obtain ⟨a1, _, a3⟩ := sd.loPos_hiPos_props (t1 :: r1) s1
      obtain ⟨b1, _, b3⟩ := sd.loPos_hiPos_props (t2 :: r2) s2
      cases s1 <;> cases s2
      · exact absurd rfl hs
      · rcases sd.disj_PP with h | h
        · left; linarith
        · right; linarith
      · rcases sd.disj_PP with h | h
        · right; linarith
        · left; linarith
      · exact absurd rfl hs

lemma neg_interval_disj : ∀ (m : ℕ) (s1 s2 : Bool) (l1 l2 : List Bool),
    l1.length = m → l2.length = m → (s1, l1) ≠ (s2, l2) →
    sd.hiNeg s1 l1 < sd.loNeg s2 l2 ∨ sd.hiNeg s2 l2 < sd.loNeg s1 l1 := by
  intro m
  induction m with
  | zero =>
    intro s1 s2 l1 l2 hl1 hl2 hne
    rw [List.length_eq_zero_iff] at hl1 hl2
    subst hl1 hl2
    have hs : s1 ≠ s2 := fun h => hne (by simp [h])
    cases s1 <;> cases s2
    · exact absurd rfl hs
    · exact sd.disj_MM
    · exact sd.disj_MM.symm
    · exact absurd rfl hs
  | succ k ih =>
    intro s1 s2 l1 l2 hl1 hl2 hne
    rcases l1 with _ | ⟨t1, r1⟩
    · simp at hl1
    rcases l2 with _ | ⟨t2, r2⟩
    · simp at hl2
    by_cases hs : s1 = s2
    · subst hs
      have hne' : (t1, r1) ≠ (t2, r2) := fun h => hne (by cases h; rfl)
      have hdisj := ih t1 t2 r1 r2 (by simpa using hl1) (by simpa using hl2) hne'
      obtain ⟨a1, a2, a3⟩ := sd.loNeg_hiNeg_props r1 t1
      obtain ⟨b1, b2, b3⟩ := sd.loNeg_hiNeg_props r2 t2
      have hm1 := sd.mobDenom_neg_mul_pos s1 t1 ⟨a1, a2.le.trans a3⟩ ⟨a1.trans a2.le, a3⟩
      have hm2 := sd.mobDenom_neg_mul_pos s1 t2 ⟨b1, b2.le.trans b3⟩ ⟨b1.trans b2.le, b3⟩
      simp only [loNeg, hiNeg]
      rcases hdisj with hlt | hgt
      · exact mob_disj_intervals (sd.gen s1)⁻¹ a2 b2 hlt hm1 hm2
      · exact (mob_disj_intervals (sd.gen s1)⁻¹ b2 a2 hgt hm2 hm1).symm
    · obtain ⟨a1, _, a3⟩ := sd.loNeg_hiNeg_props (t1 :: r1) s1
      obtain ⟨b1, _, b3⟩ := sd.loNeg_hiNeg_props (t2 :: r2) s2
      cases s1 <;> cases s2
      · exact absurd rfl hs
      · rcases sd.disj_MM with h | h
        · left; linarith
        · right; linarith
      · rcases sd.disj_MM with h | h
        · right; linarith
        · left; linarith
      · exact absurd rfl hs

lemma exists_fix_pos (s : Bool) (l : List Bool) :
    ∃ ξp : ℝ, sd.loPos s l ≤ ξp ∧ ξp ≤ sd.hiPos s l ∧
      mobDenom (sd.evalWord (s :: l)) ξp ≠ 0 ∧ mob (sd.evalWord (s :: l)) ξp = ξp := by
  set w := sd.evalWord (s :: l)
  let f : ℝ → ℝ := fun x => mob w x - x
  have hcont : ContinuousOn f (Set.Icc (sd.loP s) (sd.hiP s)) := by
    refine ContinuousOn.sub ?_ continuousOn_id
    unfold mob mobDenom
    refine ContinuousOn.div ?_ ?_ (fun x hx => (sd.mob_evalWord_mem l s s hx).1)
    · exact (continuousOn_const.mul continuousOn_id).add continuousOn_const
    · exact (continuousOn_const.mul continuousOn_id).add continuousOn_const
  obtain ⟨p1, _, p3⟩ := sd.loPos_hiPos_props l s
  have hlo : 0 ≤ f (sd.loP s) := by
    have hm := sd.mob_evalWord_mem l s s ⟨le_rfl, (sd.hltP s).le⟩
    dsimp only [f]; linarith
  have hhi : f (sd.hiP s) ≤ 0 := by
    have hm := sd.mob_evalWord_mem l s s ⟨(sd.hltP s).le, le_rfl⟩
    dsimp only [f]; linarith
  obtain ⟨ξp, hξ_mem, hξ0⟩ :=
    intermediate_value_Icc' (sd.hltP s).le hcont ⟨hhi, hlo⟩
  have hfix : mob w ξp = ξp := sub_eq_zero.mp hξ0
  have hm := sd.mob_evalWord_mem l s s hξ_mem
  rw [hfix] at hm
  exact ⟨ξp, hm.2.1, hm.2.2, hm.1, hfix⟩

lemma exists_fix_neg (s : Bool) (l : List Bool) :
    ∃ ξm : ℝ, sd.loNeg s l ≤ ξm ∧ ξm ≤ sd.hiNeg s l ∧
      mobDenom (sd.evalWordInv (s :: l)) ξm ≠ 0 ∧ mob (sd.evalWordInv (s :: l)) ξm = ξm := by
  set w := sd.evalWordInv (s :: l)
  let f : ℝ → ℝ := fun x => mob w x - x
  have hcont : ContinuousOn f (Set.Icc (sd.loM s) (sd.hiM s)) := by
    refine ContinuousOn.sub ?_ continuousOn_id
    unfold mob mobDenom
    refine ContinuousOn.div ?_ ?_ (fun x hx => (sd.mob_evalWordInv_mem l s s hx).1)
    · exact (continuousOn_const.mul continuousOn_id).add continuousOn_const
    · exact (continuousOn_const.mul continuousOn_id).add continuousOn_const
  obtain ⟨p1, _, p3⟩ := sd.loNeg_hiNeg_props l s
  have hlo : 0 ≤ f (sd.loM s) := by
    have hm := sd.mob_evalWordInv_mem l s s ⟨le_rfl, (sd.hltM s).le⟩
    dsimp only [f]; linarith
  have hhi : f (sd.hiM s) ≤ 0 := by
    have hm := sd.mob_evalWordInv_mem l s s ⟨(sd.hltM s).le, le_rfl⟩
    dsimp only [f]; linarith
  obtain ⟨ξm, hξ_mem, hξ0⟩ :=
    intermediate_value_Icc' (sd.hltM s).le hcont ⟨hhi, hlo⟩
  have hfix : mob w ξm = ξm := sub_eq_zero.mp hξ0
  have hm := sd.mob_evalWordInv_mem l s s hξ_mem
  rw [hfix] at hm
  exact ⟨ξm, hm.2.1, hm.2.2, hm.1, hfix⟩

lemma evalWord_ne_pm_one (s : Bool) (l : List Bool) :
    sd.evalWord (s :: l) ≠ 1 ∧
    ((sd.evalWord (s :: l) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) ≠ -1 := by
  set s' := !s
  have hm := sd.mob_evalWord_mem l s s' ⟨le_rfl, (sd.hltP s').le⟩
  obtain ⟨p1, _, p3⟩ := sd.loPos_hiPos_props l s
  have hne : mob (sd.evalWord (s :: l)) (sd.loP s') ≠ sd.loP s' := by
    intro heq
    have hin : sd.loP s ≤ sd.loP s' ∧ sd.loP s' ≤ sd.hiP s := ⟨p1.trans (heq ▸ hm.2.1), (heq ▸ hm.2.2).trans p3⟩
    have hlt := sd.hltP s'
    cases s <;> simp only [s', Bool.not_false, Bool.not_true] at hin hlt <;>
      rcases sd.disj_PP with h | h <;> linarith
  constructor
  · intro h1
    apply hne
    rw [h1]
    simp [mob, mobDenom]
  · intro h1
    apply hne
    have h00 : sd.evalWord (s :: l) 0 0 = -1 := by simpa using congr_fun (congr_fun h1 0) 0
    have h01 : sd.evalWord (s :: l) 0 1 = 0 := by simpa using congr_fun (congr_fun h1 0) 1
    have h10 : sd.evalWord (s :: l) 1 0 = 0 := by simpa using congr_fun (congr_fun h1 1) 0
    have h11 : sd.evalWord (s :: l) 1 1 = -1 := by simpa using congr_fun (congr_fun h1 1) 1
    simp [mob, mobDenom, h00, h01, h10, h11]

lemma evalWord_fix_axis_trace (s : Bool) (l : List Bool) :
    ∃ (t : Bool) (lr : List Bool) (ξp ξm : ℝ),
      (s :: l).reverse = t :: lr ∧
      sd.loPos s l ≤ ξp ∧ ξp ≤ sd.hiPos s l ∧
      sd.loNeg t lr ≤ ξm ∧ ξm ≤ sd.hiNeg t lr ∧
      ξp ≠ ξm ∧
      mobDenom (sd.evalWord (s :: l)) ξp ≠ 0 ∧ mob (sd.evalWord (s :: l)) ξp = ξp ∧
      mobDenom (sd.evalWord (s :: l)) ξm ≠ 0 ∧ mob (sd.evalWord (s :: l)) ξm = ξm ∧
      2 < |Matrix.trace ((sd.evalWord (s :: l) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)| ∧
      ∀ z : ℍ, z ∈ OMA.S_mo_195094.axis (sd.evalWord (s :: l)) ↔
        (z.re - ξp) * (z.re - ξm) + z.im ^ 2 = 0 := by
  have hrev_ne : (s :: l).reverse ≠ [] := by simp
  rcases hrev : (s :: l).reverse with _ | ⟨t, lr⟩
  · exact absurd hrev hrev_ne
  obtain ⟨ξp, hp1, hp2, hpden, hpfix⟩ := sd.exists_fix_pos s l
  obtain ⟨ξm, hm1, hm2, hmden_inv, hmfix_inv⟩ := sd.exists_fix_neg t lr
  have hinv_eq : (sd.evalWord (s :: l))⁻¹ = sd.evalWordInv (t :: lr) := by
    rw [sd.evalWord_inv, hrev]
  rw [← hinv_eq] at hmden_inv hmfix_inv
  obtain ⟨hmden, hmfix⟩ := mob_fix_of_inv_fix (sd.evalWord (s :: l)) hmden_inv hmfix_inv
  have hne_fix : ξp ≠ ξm := by
    obtain ⟨a1, _, a3⟩ := sd.loPos_hiPos_props l s
    obtain ⟨b1, _, b3⟩ := sd.loNeg_hiNeg_props lr t
    rcases sd.disj_PM s t with h | h <;> linarith
  have hne_pm := sd.evalWord_ne_pm_one s l
  have htr := trace_gt_two_of_two_real_fix hne_fix ⟨hpden, hpfix⟩ ⟨hmden, hmfix⟩ hne_pm
  have hax := axis_of_two_real_fix hne_fix ⟨hpden, hpfix⟩ ⟨hmden, hmfix⟩ hne_pm
  exact ⟨t, lr, ξp, ξm, rfl, hp1, hp2, hm1, hm2, hne_fix, hpden, hpfix, hmden, hmfix, htr, hax⟩

lemma tendsto_conj_diagSL_pow_gt (P : SL(2, ℝ)) (h10 : P 1 0 ≠ 0) {lam : ℝ}
    (hlam : lam ≠ 0) (hgt : 1 < lam ^ 2) (z : ℍ) :
    Filter.Tendsto (fun r : ℕ => (((P * diagSL lam hlam * P⁻¹) ^ r • z : ℍ) : ℂ))
      Filter.atTop (nhds ((P 0 0 / P 1 0 : ℝ) : ℂ)) := by
  set z' := P⁻¹ • z
  have hz'_ne : (z' : ℂ) ≠ 0 := by
    intro h0
    have := congr_arg Complex.im h0
    simp only [UpperHalfPlane.coe_im, Complex.zero_im] at this
    exact z'.im_ne_zero this
  have hq_tend : Filter.Tendsto (fun r : ℕ => ((lam ^ 2)⁻¹) ^ r) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hgt)
  have hqC_tend : Filter.Tendsto (fun r : ℕ => ((((lam ^ 2)⁻¹) ^ r : ℝ) : ℂ) * (z' : ℂ)⁻¹)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun r : ℕ => ((((lam ^ 2)⁻¹) ^ r : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
      have hcomp := (Complex.continuous_ofReal.continuousAt.tendsto).comp hq_tend
      simpa only [Function.comp_def, Complex.ofReal_zero] using hcomp
    simpa using h1.mul_const (z' : ℂ)⁻¹
  have hnum_tend : Filter.Tendsto
      (fun r : ℕ => (P 0 0 : ℂ) + (P 0 1 : ℂ) * (((((lam ^ 2)⁻¹) ^ r : ℝ) : ℂ) * (z' : ℂ)⁻¹))
      Filter.atTop (nhds (P 0 0 : ℂ)) := by
    simpa using (hqC_tend.const_mul (P 0 1 : ℂ)).const_add (P 0 0 : ℂ)
  have hden_tend : Filter.Tendsto
      (fun r : ℕ => (P 1 0 : ℂ) + (P 1 1 : ℂ) * (((((lam ^ 2)⁻¹) ^ r : ℝ) : ℂ) * (z' : ℂ)⁻¹))
      Filter.atTop (nhds (P 1 0 : ℂ)) := by
    simpa using (hqC_tend.const_mul (P 1 1 : ℂ)).const_add (P 1 0 : ℂ)
  have hdiv_tend : Filter.Tendsto
      (fun r : ℕ => ((P 0 0 : ℂ) + (P 0 1 : ℂ) * (((((lam ^ 2)⁻¹) ^ r : ℝ) : ℂ) * (z' : ℂ)⁻¹)) /
        ((P 1 0 : ℂ) + (P 1 1 : ℂ) * (((((lam ^ 2)⁻¹) ^ r : ℝ) : ℂ) * (z' : ℂ)⁻¹)))
      Filter.atTop (nhds ((P 0 0 / P 1 0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_div]
    exact hnum_tend.div hden_tend (Complex.ofReal_ne_zero.mpr h10)
  refine hdiv_tend.congr fun r => ?_
  have hpow : (P * diagSL lam hlam * P⁻¹) ^ r • z =
      P • (diagSL (lam ^ r) (pow_ne_zero r hlam) • z') := by
    rw [conj_pow, diagSL_pow, mul_smul, mul_smul]
  rw [hpow]
  conv_rhs => rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have hdiag_coe : ((diagSL (lam ^ r) (pow_ne_zero r hlam) • z' : ℍ) : ℂ) =
      (((lam ^ 2) ^ r : ℝ) : ℂ) * (z' : ℂ) := by
    obtain ⟨hre, him⟩ := diagSL_smul (lam ^ r) (pow_ne_zero r hlam) z'
    have hsq : (lam ^ r) ^ 2 = (lam ^ 2) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm]
    apply Complex.ext
    · rw [UpperHalfPlane.coe_re, hre, hsq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, UpperHalfPlane.coe_re]
    · rw [UpperHalfPlane.coe_im, him, hsq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, UpperHalfPlane.coe_im]
  rw [hdiag_coe]
  have hlamC : (((lam ^ 2) ^ r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hscale_ne : (((lam ^ 2) ^ r : ℝ) : ℂ) * (z' : ℂ) ≠ 0 :=
    mul_ne_zero hlamC hz'_ne
  have hinv_scale : ((((lam ^ 2) ^ r : ℝ) : ℂ) * (z' : ℂ))⁻¹ =
      ((((lam ^ 2)⁻¹) ^ r : ℝ) : ℂ) * (z' : ℂ)⁻¹ := by
    rw [mul_inv, inv_pow, Complex.ofReal_inv]
  have hdz := sl_denom_ne_zero P (diagSL (lam ^ r) (pow_ne_zero r hlam) • z')
  rw [hdiag_coe] at hdz
  have hden2_ne : (P 1 0 : ℂ) + (P 1 1 : ℂ) * (((((lam ^ 2)⁻¹) ^ r : ℝ) : ℂ) * (z' : ℂ)⁻¹) ≠ 0 := by
    intro h0
    apply hdz
    calc (P 1 0 : ℂ) * ((((lam ^ 2) ^ r : ℝ) : ℂ) * (z' : ℂ)) + (P 1 1 : ℂ)
        = (((P 1 0 : ℂ) + (P 1 1 : ℂ) * (((((lam ^ 2)⁻¹) ^ r : ℝ) : ℂ) * (z' : ℂ)⁻¹)) *
            ((((lam ^ 2) ^ r : ℝ) : ℂ) * (z' : ℂ))) := by
          rw [← hinv_scale, mul_inv]; field
      _ = 0 := by rw [h0, zero_mul]
  rw [div_eq_div_iff hden2_ne hdz, ← hinv_scale, mul_inv]
  field

lemma tendsto_conj_diagSL_pow_lt (P : SL(2, ℝ)) (h11 : P 1 1 ≠ 0) {lam : ℝ}
    (hlam : lam ≠ 0) (hlt : lam ^ 2 < 1) (z : ℍ) :
    Filter.Tendsto (fun r : ℕ => (((P * diagSL lam hlam * P⁻¹) ^ r • z : ℍ) : ℂ))
      Filter.atTop (nhds ((P 0 1 / P 1 1 : ℝ) : ℂ)) := by
  set z' := P⁻¹ • z
  have hq_tend : Filter.Tendsto (fun r : ℕ => (lam ^ 2) ^ r) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg lam) hlt
  have hqC_tend : Filter.Tendsto (fun r : ℕ => (((lam ^ 2) ^ r : ℝ) : ℂ) * (z' : ℂ))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun r : ℕ => (((lam ^ 2) ^ r : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
      have hcomp := (Complex.continuous_ofReal.continuousAt.tendsto).comp hq_tend
      simpa only [Function.comp_def, Complex.ofReal_zero] using hcomp
    simpa using h1.mul_const (z' : ℂ)
  have hnum_tend : Filter.Tendsto
      (fun r : ℕ => (P 0 0 : ℂ) * ((((lam ^ 2) ^ r : ℝ) : ℂ) * (z' : ℂ)) + (P 0 1 : ℂ))
      Filter.atTop (nhds (P 0 1 : ℂ)) := by
    simpa using (hqC_tend.const_mul (P 0 0 : ℂ)).add_const (P 0 1 : ℂ)
  have hden_tend : Filter.Tendsto
      (fun r : ℕ => (P 1 0 : ℂ) * ((((lam ^ 2) ^ r : ℝ) : ℂ) * (z' : ℂ)) + (P 1 1 : ℂ))
      Filter.atTop (nhds (P 1 1 : ℂ)) := by
    simpa using (hqC_tend.const_mul (P 1 0 : ℂ)).add_const (P 1 1 : ℂ)
  have hdiv_tend : Filter.Tendsto
      (fun r : ℕ => ((P 0 0 : ℂ) * ((((lam ^ 2) ^ r : ℝ) : ℂ) * (z' : ℂ)) + (P 0 1 : ℂ)) /
        ((P 1 0 : ℂ) * ((((lam ^ 2) ^ r : ℝ) : ℂ) * (z' : ℂ)) + (P 1 1 : ℂ)))
      Filter.atTop (nhds ((P 0 1 / P 1 1 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_div]
    exact hnum_tend.div hden_tend (Complex.ofReal_ne_zero.mpr h11)
  refine hdiv_tend.congr fun r => ?_
  have hpow : (P * diagSL lam hlam * P⁻¹) ^ r • z =
      P • (diagSL (lam ^ r) (pow_ne_zero r hlam) • z') := by
    rw [conj_pow, diagSL_pow, mul_smul, mul_smul]
  rw [hpow]
  conv_rhs => rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have hdiag_coe : ((diagSL (lam ^ r) (pow_ne_zero r hlam) • z' : ℍ) : ℂ) =
      (((lam ^ 2) ^ r : ℝ) : ℂ) * (z' : ℂ) := by
    obtain ⟨hre, him⟩ := diagSL_smul (lam ^ r) (pow_ne_zero r hlam) z'
    have hsq : (lam ^ r) ^ 2 = (lam ^ 2) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm]
    apply Complex.ext
    · rw [UpperHalfPlane.coe_re, hre, hsq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, UpperHalfPlane.coe_re]
    · rw [UpperHalfPlane.coe_im, him, hsq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, UpperHalfPlane.coe_im]
  rw [hdiag_coe]

lemma evalWord_maps_outside_M_into_P (s : Bool) (l : List Bool) {z : ℍ}
    (hz : ∀ b : Bool, ¬ inOpenHalfDisk (sd.loM b) (sd.hiM b) z) :
    inOpenHalfDisk (sd.loP s) (sd.hiP s) (sd.evalWord (s :: l) • z) := by
  induction l generalizing s with
  | nil =>
    have h1 : sd.evalWord [s] = sd.gen s := by simp [evalWord]
    rw [h1]
    exact sd.halfDisk_pingpong_pos s (hz s)
  | cons u r ih =>
    have hstep := ih u
    have hout : ¬ inOpenHalfDisk (sd.loM s) (sd.hiM s) (sd.evalWord (u :: r) • z) := by
      intro hin
      exact sd.halfDisk_disj_PM u s hin hstep
    rw [evalWord, mul_smul]
    exact sd.halfDisk_pingpong_pos s hout

lemma evalWord_dynamics (s u : Bool) (l : List Bool) (z : ℍ) :
    (∃ r : ℕ, inOpenHalfDisk (sd.loP s) (sd.hiP s) (sd.evalWord (s :: u :: l) ^ r • z)) ∧
    (∃ r : ℕ, ¬ inOpenHalfDisk (sd.loP s) (sd.hiP s) ((sd.evalWord (s :: u :: l))⁻¹ ^ r • z)) := by
  set w := sd.evalWord (s :: u :: l)
  obtain ⟨t, lr, ξp, ξm, _, hp1, hp2, hm1, hm2, hne_fix, hpden, hpfix, hmden, hmfix, _, _⟩ :=
    sd.evalWord_fix_axis_trace s (u :: l)
  have hne_pm := sd.evalWord_ne_pm_one s (u :: l)
  have hP_ex : ∃ (P : SL(2, ℝ)) (lam : ℝ) (hlam : lam ≠ 0),
      lam ^ 2 ≠ 1 ∧ P 1 0 ≠ 0 ∧ P 1 1 ≠ 0 ∧
      P 0 0 / P 1 0 = ξp ∧ P 0 1 / P 1 1 = ξm ∧
      w = P * diagSL lam hlam * P⁻¹ := by
    rcases lt_or_gt_of_ne hne_fix with hlt | hgt
    · let S : SL(2, ℝ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
      set P0 := conjOfTwoFix hlt
      have hdiag := conjOfTwoFix_diag hlt ⟨hmden, hmfix⟩ ⟨hpden, hpfix⟩
      have hlam2 := diagSL_ne_one_of_conj hmden hdiag hne_pm
      set P := P0 * S
      have hsq : √(ξm - ξp) ≠ 0 := Real.sqrt_ne_zero'.mpr (sub_pos.mpr hlt)
      have hP00 : P 0 0 = ξp / √(ξm - ξp) := by
        dsimp only [P]; rw [Matrix.SpecialLinearGroup.coe_mul]
        simp [P0, S, conjOfTwoFix, Matrix.mul_apply, Fin.sum_univ_two]
      have hP01 : P 0 1 = -(ξm / √(ξm - ξp)) := by
        dsimp only [P]; rw [Matrix.SpecialLinearGroup.coe_mul]
        simp [P0, S, conjOfTwoFix, Matrix.mul_apply, Fin.sum_univ_two]
      have hP10 : P 1 0 = 1 / √(ξm - ξp) := by
        dsimp only [P]; rw [Matrix.SpecialLinearGroup.coe_mul]
        simp [P0, S, conjOfTwoFix, Matrix.mul_apply, Fin.sum_univ_two]
      have hP11 : P 1 1 = -(1 / √(ξm - ξp)) := by
        dsimp only [P]; rw [Matrix.SpecialLinearGroup.coe_mul]
        simp [P0, S, conjOfTwoFix, Matrix.mul_apply, Fin.sum_univ_two]
      refine ⟨P, (mobDenom w ξm)⁻¹, inv_ne_zero hmden, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h1; apply hlam2; rw [inv_pow, inv_eq_one] at h1; exact h1
      · rw [hP10]; exact one_div_ne_zero hsq
      · rw [hP11]; exact neg_ne_zero.mpr (one_div_ne_zero hsq)
      · rw [hP00, hP10]; field
      · rw [hP01, hP11]; field
      · have hSconj : S⁻¹ * diagSL (mobDenom w ξm) hmden * S =
            diagSL (mobDenom w ξm)⁻¹ (inv_ne_zero hmden) := by
          ext i j
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
            Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
          fin_cases i <;> fin_cases j <;>
            simp [S, diagSL, Matrix.mul_apply, Fin.sum_univ_two]
        rw [← hSconj, ← hdiag]
        dsimp only [P, P0, w]; group
    · set P := conjOfTwoFix hgt
      have hdiag := conjOfTwoFix_diag hgt ⟨hpden, hpfix⟩ ⟨hmden, hmfix⟩
      have hlam2 := diagSL_ne_one_of_conj hpden hdiag hne_pm
      have hsq : √(ξp - ξm) ≠ 0 := Real.sqrt_ne_zero'.mpr (sub_pos.mpr hgt)
      have hP00 : P 0 0 = ξp / √(ξp - ξm) := rfl
      have hP01 : P 0 1 = ξm / √(ξp - ξm) := rfl
      have hP10 : P 1 0 = 1 / √(ξp - ξm) := rfl
      have hP11 : P 1 1 = 1 / √(ξp - ξm) := rfl
      refine ⟨P, mobDenom w ξp, hpden, hlam2, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hP10]; exact one_div_ne_zero hsq
      · rw [hP11]; exact one_div_ne_zero hsq
      · rw [hP00, hP10]; field
      · rw [hP01, hP11]; field
      · rw [← hdiag]; dsimp only [P, w]; group
  obtain ⟨P, lam, hlam, hlam2, hP10, hP11, hPinf, hPzero, hw_eq⟩ := hP_ex
  have hlam_gt : 1 < lam ^ 2 := by
    rcases lt_or_gt_of_ne hlam2 with hlt | hgt
    · exfalso
      set R : ℝ := max |sd.loM false| (max |sd.hiM false| (max |sd.loM true| |sd.hiM true|)) + 1
      have hR_pos : 0 < R := by positivity
      let z0 : ℍ := ⟨⟨0, R⟩, hR_pos⟩
      have hz0_out : ∀ b : Bool, ¬ inOpenHalfDisk (sd.loM b) (sd.hiM b) z0 := by
        intro b
        simp only [inOpenHalfDisk, not_lt]
        have hre : z0.re = 0 := rfl
        have him : z0.im = R := rfl
        rw [hre, him]
        have hlo : |sd.loM b| < R := by
          cases b <;> dsimp only [R] <;>
            linarith [le_max_left |sd.loM false| (max |sd.hiM false| (max |sd.loM true| |sd.hiM true|)),
              le_max_right |sd.loM false| (max |sd.hiM false| (max |sd.loM true| |sd.hiM true|)),
              le_max_right |sd.hiM false| (max |sd.loM true| |sd.hiM true|),
              le_max_left |sd.loM true| |sd.hiM true|]
        have hhi : |sd.hiM b| < R := by
          cases b <;> dsimp only [R] <;>
            linarith [le_max_right |sd.loM false| (max |sd.hiM false| (max |sd.loM true| |sd.hiM true|)),
              le_max_left |sd.hiM false| (max |sd.loM true| |sd.hiM true|),
              le_max_right |sd.hiM false| (max |sd.loM true| |sd.hiM true|),
              le_max_right |sd.loM true| |sd.hiM true|]
        have hmul : |sd.loM b * sd.hiM b| ≤ R ^ 2 := by
          rw [abs_mul]; nlinarith [abs_nonneg (sd.loM b), abs_nonneg (sd.hiM b)]
        have := neg_abs_le (sd.loM b * sd.hiM b)
        linarith
      have hpow_in : ∀ r : ℕ, 1 ≤ r → inOpenHalfDisk (sd.loP s) (sd.hiP s) (w ^ r • z0) := by
        intro r hr
        induction r, hr using Nat.le_induction with
        | base => rw [pow_one]; exact sd.evalWord_maps_outside_M_into_P s (u :: l) hz0_out
        | succ k _ ih =>
          rw [pow_succ', mul_smul]
          refine sd.evalWord_maps_outside_M_into_P s (u :: l) fun b hin => ?_
          exact sd.halfDisk_disj_PM s b hin ih
      have htend := tendsto_conj_diagSL_pow_lt P hP11 hlam hlt z0
      rw [← hw_eq, hPzero] at htend
      let gfun : ℂ → ℝ := fun c => (c.re - sd.loP s) * (c.re - sd.hiP s) + c.im ^ 2
      have hg_cont : Continuous gfun := by
        dsimp only [gfun]; fun_prop
      have hg_tend : Filter.Tendsto (fun r => gfun ((w ^ r • z0 : ℍ) : ℂ))
          Filter.atTop (nhds (gfun (ξm : ℂ))) :=
        (hg_cont.continuousAt.tendsto).comp htend
      have hg_pos : 0 < gfun (ξm : ℂ) := by
        simp only [gfun, Complex.ofReal_re, Complex.ofReal_im, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero]
        obtain ⟨b1, _, b3⟩ := sd.loNeg_hiNeg_props lr t
        have hltP := sd.hltP s
        rcases sd.disj_PM s t with h | h <;> nlinarith
      have hev := hg_tend.eventually (Ioi_mem_nhds hg_pos)
      rw [Filter.eventually_atTop] at hev
      obtain ⟨r0, hr0⟩ := hev
      have hpos_r := hr0 (max r0 1) (le_max_left r0 1)
      have hin_r := hpow_in (max r0 1) (le_max_right r0 1)
      simp only [gfun, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hpos_r
      simp only [inOpenHalfDisk] at hin_r
      linarith
    · exact hgt
  let gfun : ℂ → ℝ := fun c => (c.re - sd.loP s) * (c.re - sd.hiP s) + c.im ^ 2
  have hg_cont : Continuous gfun := by dsimp only [gfun]; fun_prop
  constructor
  · have htend := tendsto_conj_diagSL_pow_gt P hP10 hlam hlam_gt z
    rw [← hw_eq, hPinf] at htend
    have hg_tend : Filter.Tendsto (fun r => gfun ((w ^ r • z : ℍ) : ℂ))
        Filter.atTop (nhds (gfun (ξp : ℂ))) :=
      (hg_cont.continuousAt.tendsto).comp htend
    have hg_neg : gfun (ξp : ℂ) < 0 := by
      simp only [gfun, Complex.ofReal_re, Complex.ofReal_im, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      obtain ⟨hm1', hm2'⟩ := sd.loPos_hiPos_margin s u l
      have heps := sd.eps_pos
      nlinarith
    have hev := hg_tend.eventually (Iio_mem_nhds hg_neg)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨r0, hr0⟩ := hev
    exact ⟨r0, hr0 r0 le_rfl⟩
  · have hw_inv : w⁻¹ = P * diagSL lam⁻¹ (inv_ne_zero hlam) * P⁻¹ := by
      rw [hw_eq, ← diagSL_inv lam hlam]; group
    have hlam_inv_lt : (lam⁻¹) ^ 2 < 1 := by
      rw [inv_pow]; exact inv_lt_one_of_one_lt₀ hlam_gt
    have htend := tendsto_conj_diagSL_pow_lt P hP11 (inv_ne_zero hlam) hlam_inv_lt z
    rw [← hw_inv, hPzero] at htend
    have hg_tend : Filter.Tendsto (fun r => gfun ((w⁻¹ ^ r • z : ℍ) : ℂ))
        Filter.atTop (nhds (gfun (ξm : ℂ))) :=
      (hg_cont.continuousAt.tendsto).comp htend
    have hg_pos : 0 < gfun (ξm : ℂ) := by
      simp only [gfun, Complex.ofReal_re, Complex.ofReal_im, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      obtain ⟨b1, _, b3⟩ := sd.loNeg_hiNeg_props lr t
      have hltP := sd.hltP s
      rcases sd.disj_PM s t with h | h <;> nlinarith
    have hev := hg_tend.eventually (Ioi_mem_nhds hg_pos)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨r0, hr0⟩ := hev
    exact ⟨r0, not_lt.mpr (hr0 r0 le_rfl).le⟩

/-! ### Section 8: Compact rectangle reduction, monotone counting, and main theorem -/

def Mmin : ℝ :=
  min (min (sd.loP false) (sd.loP true)) (min (sd.loM false) (sd.loM true))

def Mmax : ℝ :=
  max (max (sd.hiP false) (sd.hiP true)) (max (sd.hiM false) (sd.hiM true))

lemma Mmin_le_loP (s : Bool) : sd.Mmin ≤ sd.loP s := by
  cases s
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)

lemma Mmin_le_loM (s : Bool) : sd.Mmin ≤ sd.loM s := by
  cases s
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

lemma hiP_le_Mmax (s : Bool) : sd.hiP s ≤ sd.Mmax := by
  cases s
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)

lemma hiM_le_Mmax (s : Bool) : sd.hiM s ≤ sd.Mmax := by
  cases s
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

noncomputable def Crect : Set ℍ :=
  {z : ℍ | sd.Mmin ≤ z.re ∧ z.re ≤ sd.Mmax ∧
    sd.eps / √2 ≤ z.im ∧ z.im ≤ (sd.Mmax - sd.Mmin) / 2}

lemma isCompact_Crect : IsCompact sd.Crect := by
  rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff]
  let S : Set (ℝ × ℝ) :=
    Set.Icc sd.Mmin sd.Mmax ×ˢ Set.Icc (sd.eps / √2) ((sd.Mmax - sd.Mmin) / 2)
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  let e : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
  have hT : IsCompact (e ⁻¹' S) := e.isCompact_preimage.mpr hS
  have heq : ((↑) : ℍ → ℂ) '' sd.Crect = e ⁻¹' S := by
    ext c
    simp only [Set.mem_image, Set.mem_preimage, S, Set.mem_prod, Set.mem_Icc, Crect,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, ⟨h1, h2, h3, h4⟩, rfl⟩
      exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      have hpos : 0 < c.im := lt_of_lt_of_le (div_pos sd.eps_pos (Real.sqrt_pos.mpr zero_lt_two)) h3
      exact ⟨⟨c, hpos⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
  rw [heq]
  exact hT

def wordElem {L : ℕ} (w : Fin L → Bool) : SL(2, ℝ) :=
  sd.evalWord (List.ofFn w)

lemma wordElem_mem {L : ℕ} (w : Fin L → Bool) : sd.wordElem w ∈ Γ :=
  sd.evalWord_mem (List.ofFn w)

def shiftWord {L : ℕ} (hL : 0 < L) (r : Fin L) (w : Fin L → Bool) : Fin L → Bool :=
  fun i => w ⟨(i.val + r.val) % L, Nat.mod_lt _ hL⟩

lemma shiftWord_bijective {L : ℕ} (hL : 0 < L) (r : Fin L) :
    Function.Bijective (shiftWord hL r) := by
  let r' : Fin L := ⟨(L - r.val) % L, Nat.mod_lt _ hL⟩
  have hleft : ∀ w : Fin L → Bool, shiftWord hL r' (shiftWord hL r w) = w := by
    intro w; funext i
    simp only [shiftWord, r']
    congr 1; apply Fin.ext
    have hr := r.isLt
    have hi := i.isLt
    have hmod : ((i.val + (L - r.val) % L) % L + r.val) % L = i.val := by
      rw [Nat.mod_add_mod, add_right_comm, Nat.add_mod_mod, add_assoc]
      have : r.val + (L - r.val) = L := Nat.add_sub_of_le hr.le
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    exact hmod
  have hright : ∀ w : Fin L → Bool, shiftWord hL r (shiftWord hL r' w) = w := by
    intro w; funext i
    simp only [shiftWord, r']
    congr 1; apply Fin.ext
    have hr := r.isLt
    have hi := i.isLt
    have hmod : ((i.val + r.val) % L + (L - r.val) % L) % L = i.val := by
      rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]
      have : r.val + (L - r.val) = L := Nat.add_sub_of_le hr.le
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    exact hmod
  exact Function.bijective_iff_has_inverse.mpr ⟨shiftWord hL r', hleft, hright⟩

def posPrefix {L : ℕ} (hL : 0 < L) (w : Fin L → Bool) : ℕ → SL(2, ℝ)
  | 0 => 1
  | k + 1 => posPrefix hL w k * sd.gen (w ⟨k % L, Nat.mod_lt _ hL⟩)

lemma posPrefix_mem {L : ℕ} (hL : 0 < L) (w : Fin L → Bool) (k : ℕ) :
    sd.posPrefix hL w k ∈ Γ := by
  induction k with
  | zero => exact Γ.one_mem
  | succ k ih => exact Γ.mul_mem ih (sd.mem _)

lemma posPrefix_eq_evalWord_take {L : ℕ} (hL : 0 < L) (w : Fin L → Bool) :
    ∀ k ≤ L, sd.posPrefix hL w k = sd.evalWord ((List.ofFn w).take k) := by
  intro k
  induction k with
  | zero => intro _; simp [posPrefix, evalWord]
  | succ k ih =>
    intro hk
    have hklt : k < (List.ofFn w).length := by rw [List.length_ofFn]; omega
    rw [List.take_succ_eq_append_getElem hklt, sd.evalWord_append, ← ih (by omega)]
    simp only [posPrefix, evalWord, mul_one, List.getElem_ofFn, Nat.mod_eq_of_lt (by omega : k < L)]

lemma posPrefix_length {L : ℕ} (hL : 0 < L) (w : Fin L → Bool) :
    sd.posPrefix hL w L = sd.wordElem w := by
  rw [sd.posPrefix_eq_evalWord_take hL w L le_rfl,
    List.take_of_length_le (by rw [List.length_ofFn]), wordElem]

lemma ofFn_shiftWord {L : ℕ} (hL : 0 < L) (r : Fin L) (w : Fin L → Bool) :
    List.ofFn (shiftWord hL r w) = (List.ofFn w).drop r.val ++ (List.ofFn w).take r.val := by
  have hr := r.isLt
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    rw [List.length_ofFn] at hi1
    rw [List.getElem_ofFn]
    by_cases hlt : i < L - r.val
    · have hlen : i < ((List.ofFn w).drop r.val).length := by simp; omega
      rw [List.getElem_append_left hlen, List.getElem_drop, List.getElem_ofFn]
      simp only [shiftWord]
      congr 1; apply Fin.ext; dsimp only
      rw [Nat.mod_eq_of_lt (by omega : i + r.val < L)]
      omega
    · have hlen : ¬ i < ((List.ofFn w).drop r.val).length := by simp; omega
      rw [List.getElem_append_right (not_lt.mp hlen), List.getElem_take, List.getElem_ofFn]
      simp only [shiftWord]
      congr 1; apply Fin.ext; dsimp only
      have hlen_drop : ((List.ofFn w).drop r.val).length = L - r.val := by simp
      rw [hlen_drop]
      have hsub : i + r.val = (i - (L - r.val)) + L := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma wordElem_shiftWord {L : ℕ} (hL : 0 < L) (r : Fin L) (w : Fin L → Bool) :
    (sd.posPrefix hL w r.val)⁻¹ * sd.wordElem w * sd.posPrefix hL w r.val =
      sd.wordElem (shiftWord hL r w) := by
  have h1 : sd.posPrefix hL w r.val = sd.evalWord ((List.ofFn w).take r.val) :=
    sd.posPrefix_eq_evalWord_take hL w r.val r.isLt.le
  have h2 : sd.wordElem w =
      sd.evalWord ((List.ofFn w).take r.val) * sd.evalWord ((List.ofFn w).drop r.val) := by
    rw [wordElem, ← sd.evalWord_append, List.take_append_drop]
  have h3 : sd.wordElem (shiftWord hL r w) =
      sd.evalWord ((List.ofFn w).drop r.val) * sd.evalWord ((List.ofFn w).take r.val) := by
    rw [wordElem, ofFn_shiftWord hL r w, sd.evalWord_append]
  rw [h1, h2, h3]
  group

def zPrefix {L : ℕ} (hL : 0 < L) (w : Fin L → Bool) (n : ℤ) : SL(2, ℝ) :=
  (sd.wordElem w) ^ (n / (L : ℤ)) * sd.posPrefix hL w (n % (L : ℤ)).toNat

lemma zPrefix_mem {L : ℕ} (hL : 0 < L) (w : Fin L → Bool) (n : ℤ) :
    sd.zPrefix hL w n ∈ Γ :=
  Γ.mul_mem (Γ.zpow_mem (sd.wordElem_mem w) _) (sd.posPrefix_mem hL w _)

lemma emod_toNat_lt {L : ℕ} (hL : 0 < L) (n : ℤ) : (n % (L : ℤ)).toNat < L := by
  have hpos : (0 : ℤ) < L := Int.natCast_pos.mpr hL
  have hlt := Int.emod_lt_of_pos n hpos
  omega

lemma zPrefix_succ {L : ℕ} (hL : 0 < L) (w : Fin L → Bool) (n : ℤ) :
    sd.zPrefix hL w (n + 1) =
      sd.zPrefix hL w n * sd.gen (w ⟨(n % (L : ℤ)).toNat, emod_toNat_lt hL n⟩) := by
  have hpos : (0 : ℤ) < L := Int.natCast_pos.mpr hL
  have hnn : 0 ≤ n % (L : ℤ) := Int.emod_nonneg n hpos.ne'
  have hlt : n % (L : ℤ) < L := Int.emod_lt_of_pos n hpos
  set r := (n % (L : ℤ)).toNat
  have hr_eq : (r : ℤ) = n % (L : ℤ) := Int.toNat_of_nonneg hnn
  have hr_lt : r < L := by omega
  have hn_eq : n = (L : ℤ) * (n / (L : ℤ)) + r := by
    rw [hr_eq]; exact (Int.mul_ediv_add_emod n L).symm
  have hfin_mod : (⟨r % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨r, hr_lt⟩ := by
    apply Fin.ext; exact Nat.mod_eq_of_lt hr_lt
  by_cases hcase : r + 1 < L
  · have hdiv : (n + 1) / (L : ℤ) = n / (L : ℤ) := by
      have : n + 1 = (r + 1 : ℤ) + (L : ℤ) * (n / (L : ℤ)) := by linarith
      rw [this, Int.add_mul_ediv_left _ _ hpos.ne',
        Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    have hmod : (n + 1) % (L : ℤ) = (r + 1 : ℕ) := by
      have : n + 1 = ((r + 1 : ℕ) : ℤ) + (L : ℤ) * (n / (L : ℤ)) := by push_cast; linarith
      rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    dsimp only [zPrefix]
    rw [hdiv, hmod, Int.toNat_natCast, posPrefix, hfin_mod, mul_assoc]
  · have hr_last : r + 1 = L := by omega
    have hdiv : (n + 1) / (L : ℤ) = n / (L : ℤ) + 1 := by
      have : n + 1 = (L : ℤ) * (n / (L : ℤ) + 1) := by
        have hL_eq : (L : ℤ) = (r : ℤ) + 1 := by exact_mod_cast hr_last.symm
        linarith
      rw [this, Int.mul_ediv_cancel_left _ hpos.ne']
    have hmod : (n + 1) % (L : ℤ) = 0 := by
      have : n + 1 = (L : ℤ) * (n / (L : ℤ) + 1) := by
        have hL_eq : (L : ℤ) = (r : ℤ) + 1 := by exact_mod_cast hr_last.symm
        linarith
      rw [this, Int.mul_emod_right]
    have hstepL : sd.wordElem w = sd.posPrefix hL w r * sd.gen (w ⟨r, hr_lt⟩) := by
      rw [← sd.posPrefix_length hL w]
      have h1 : sd.posPrefix hL w L = sd.posPrefix hL w (r + 1) := by rw [hr_last]
      rw [h1, posPrefix, hfin_mod]
    dsimp only [zPrefix]
    rw [hdiv, hmod, Int.toNat_zero, posPrefix, mul_one, zpow_add_one, hstepL, mul_assoc]

lemma zPrefix_mul_L {L : ℕ} (hL : 0 < L) (w : Fin L → Bool) (q : ℤ) :
    sd.zPrefix hL w (q * (L : ℤ)) = (sd.wordElem w) ^ q := by
  have hpos : (0 : ℤ) < L := Int.natCast_pos.mpr hL
  dsimp only [zPrefix]
  rw [Int.mul_ediv_cancel q hpos.ne', Int.mul_emod_left, Int.toNat_zero, posPrefix, mul_one]

lemma zPrefix_conj_wordElem {L : ℕ} (hL : 0 < L) (w : Fin L → Bool) (n : ℤ) :
    (sd.zPrefix hL w n)⁻¹ * sd.wordElem w * sd.zPrefix hL w n =
      sd.wordElem (shiftWord hL ⟨(n % (L : ℤ)).toNat, emod_toNat_lt hL n⟩ w) := by
  dsimp only [zPrefix]
  set q := n / (L : ℤ)
  set r : Fin L := ⟨(n % (L : ℤ)).toNat, emod_toNat_lt hL n⟩
  have hcomm : ((sd.wordElem w) ^ q)⁻¹ * sd.wordElem w * (sd.wordElem w) ^ q = sd.wordElem w := by
    rw [← zpow_neg, ← zpow_add_one, ← zpow_add]
    have : -q + 1 + q = 1 := by ring
    rw [this, zpow_one]
  calc ((sd.wordElem w) ^ q * sd.posPrefix hL w r.val)⁻¹ * sd.wordElem w *
        ((sd.wordElem w) ^ q * sd.posPrefix hL w r.val)
      = (sd.posPrefix hL w r.val)⁻¹ * (((sd.wordElem w) ^ q)⁻¹ * sd.wordElem w *
          (sd.wordElem w) ^ q) * sd.posPrefix hL w r.val := by group
    _ = (sd.posPrefix hL w r.val)⁻¹ * sd.wordElem w * sd.posPrefix hL w r.val := by rw [hcomm]
    _ = sd.wordElem (shiftWord hL r w) := sd.wordElem_shiftWord hL r w

lemma transition_to_Crect {L : ℕ} (hL2 : 2 ≤ L) (w : Fin L → Bool) {z : ℍ}
    (hz : z ∈ OMA.S_mo_195094.axis (sd.wordElem w)) :
    ∃ (r : Fin L) (γ : SL(2, ℝ)),
      γ ∈ Γ ∧ γ • z ∈ sd.Crect ∧
      γ • z ∈ OMA.S_mo_195094.axis (sd.wordElem (shiftWord (by omega) r w)) := by
  have hL : 0 < L := by omega
  let t : ℤ → Bool := fun n => w ⟨(n % (L : ℤ)).toNat, emod_toNat_lt hL n⟩
  let P : ℤ → Prop := fun n =>
    inOpenHalfDisk (sd.loP (t n)) (sd.hiP (t n)) ((sd.zPrefix hL w n)⁻¹ • z)
  have hmono : ∀ n : ℤ, ¬ P n → ¬ P (n + 1) := by
    intro n hnp
    have hstep : (sd.zPrefix hL w (n + 1))⁻¹ • z =
        (sd.gen (t n))⁻¹ • ((sd.zPrefix hL w n)⁻¹ • z) := by
      rw [sd.zPrefix_succ hL w n, mul_inv_rev, mul_smul]
    have hinM : inOpenHalfDisk (sd.loM (t n)) (sd.hiM (t n)) ((sd.zPrefix hL w (n + 1))⁻¹ • z) := by
      rw [hstep]
      exact sd.halfDisk_pingpong_neg (t n) hnp
    exact sd.halfDisk_disj_PM (t (n + 1)) (t n) hinM
  have hlist_ge2 : ∃ (s0 u0 : Bool) (rest : List Bool),
      List.ofFn w = s0 :: u0 :: rest ∧ s0 = w ⟨0, hL⟩ := by
    rcases hof : List.ofFn w with _ | ⟨s0, _ | ⟨u0, rest⟩⟩
    · have := congr_arg List.length hof; simp at this; omega
    · have := congr_arg List.length hof; simp at this; omega
    · have hs0 : s0 = w ⟨0, hL⟩ := by
        have := congr_arg (fun l => l[0]?) hof
        simp only [List.getElem?_cons_zero, List.getElem?_ofFn, hL, ↓reduceDIte, Option.some.injEq] at this
        exact this.symm
      exact ⟨s0, u0, rest, rfl, hs0⟩
  obtain ⟨s0, u0, rest, hof, hs0⟩ := hlist_ge2
  have hdyn := sd.evalWord_dynamics s0 u0 rest z
  rw [← hof] at hdyn
  obtain ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := hdyn
  have ht_mul : ∀ q : ℤ, t (q * (L : ℤ)) = s0 := by
    intro q
    simp only [t, Int.mul_emod_left, Int.toNat_zero, hs0]
  have hP1 : P (-(k1 : ℤ) * (L : ℤ)) := by
    dsimp only [P]
    rw [ht_mul (-k1), sd.zPrefix_mul_L hL w (-k1), zpow_neg, inv_inv, zpow_natCast]
    exact hk1
  have hP2 : ¬ P ((k2 : ℤ) * (L : ℤ)) := by
    dsimp only [P]
    rw [ht_mul k2, sd.zPrefix_mul_L hL w k2, zpow_natCast, ← inv_pow]
    exact hk2
  set n1 : ℤ := -(k1 : ℤ) * (L : ℤ)
  set n2 : ℤ := (k2 : ℤ) * (L : ℤ)
  have hle12 : n1 ≤ n2 := by
    dsimp only [n1, n2]
    have : 0 ≤ ((k1 : ℤ) + (k2 : ℤ)) * (L : ℤ) := by positivity
    linarith
  have hex_k : ∃ k : ℕ, ¬ P (n1 + (k : ℤ)) := by
    refine ⟨(n2 - n1).toNat, ?_⟩
    have : n1 + ((n2 - n1).toNat : ℤ) = n2 := by omega
    rw [this]; exact hP2
  classical
  let k0 : ℕ := Nat.find hex_k
  have hk0_spec : ¬ P (n1 + (k0 : ℤ)) := Nat.find_spec hex_k
  have hk0_pos : 0 < k0 := by
    by_contra h0
    have heq : k0 = 0 := by omega
    rw [heq, Nat.cast_zero, add_zero] at hk0_spec
    exact hk0_spec hP1
  set n0 : ℤ := n1 + ((k0 - 1 : ℕ) : ℤ)
  have hPn0 : P n0 := by
    have hlt : k0 - 1 < k0 := by omega
    exact not_not.mp (Nat.find_min hex_k hlt)
  have hPn01 : ¬ P (n0 + 1) := by
    have heq : n0 + 1 = n1 + (k0 : ℤ) := by
      dsimp only [n0]; omega
    rw [heq]; exact hk0_spec
  set r : Fin L := ⟨((n0 + 1) % (L : ℤ)).toNat, emod_toNat_lt hL (n0 + 1)⟩
  set γ : SL(2, ℝ) := (sd.zPrefix hL w (n0 + 1))⁻¹
  set z' : ℍ := γ • z
  set w' := shiftWord hL r w
  have hγ_mem : γ ∈ Γ := Γ.inv_mem (sd.zPrefix_mem hL w (n0 + 1))
  have hz'_ax : z' ∈ OMA.S_mo_195094.axis (sd.wordElem w') := by
    have hconj := sd.zPrefix_conj_wordElem hL w (n0 + 1)
    change z' ∈ OMA.S_mo_195094.axis (sd.wordElem (shiftWord hL r w))
    rw [← hconj]
    have hax := axis_conj (sd.zPrefix hL w (n0 + 1))⁻¹ (sd.wordElem w) z'
    have heq1 : (sd.zPrefix hL w (n0 + 1))⁻¹ * sd.wordElem w * ((sd.zPrefix hL w (n0 + 1))⁻¹)⁻¹ =
        (sd.zPrefix hL w (n0 + 1))⁻¹ * sd.wordElem w * sd.zPrefix hL w (n0 + 1) := by simp
    rw [heq1] at hax
    rw [hax]
    simpa [z', γ] using hz
  have hlist_w' : ∃ (s1 u1 : Bool) (rest1 : List Bool),
      List.ofFn w' = s1 :: u1 :: rest1 ∧ s1 = t (n0 + 1) := by
    rcases hof' : List.ofFn w' with _ | ⟨s1, _ | ⟨u1, rest1⟩⟩
    · have := congr_arg List.length hof'; simp at this; omega
    · have := congr_arg List.length hof'; simp at this; omega
    · have hs1 : s1 = t (n0 + 1) := by
        have := congr_arg (fun l => l[0]?) hof'
        simp only [List.getElem?_cons_zero, List.getElem?_ofFn, hL, ↓reduceDIte, Option.some.injEq] at this
        rw [← this]
        simp only [w', shiftWord, zero_add, Nat.mod_eq_of_lt r.isLt, t, r]
      exact ⟨s1, u1, rest1, rfl, hs1⟩
  obtain ⟨s1, u1, rest1, hof', hs1⟩ := hlist_w'
  obtain ⟨t1, lr1, ξp, ξm, hrev', hp1, hp2, hm1, hm2, _, _, _, _, _, _, hax'⟩ :=
    sd.evalWord_fix_axis_trace s1 (u1 :: rest1)
  have ht1_eq : t1 = t n0 := by
    have hhead := congr_arg (fun l => l[0]?) hrev'
    simp only [List.getElem?_cons_zero] at hhead
    rw [← hof'] at hhead
    have hget_rev : (List.ofFn w').reverse[0]? = some (w' ⟨L - 1, by omega⟩) := by
      have hpos_rev : 0 < (List.ofFn w').reverse.length := by simp; omega
      rw [List.getElem?_eq_getElem hpos_rev, List.getElem_reverse, List.getElem_ofFn]
      congr 1; congr 1; apply Fin.ext; simp
    rw [hget_rev, Option.some.injEq] at hhead
    rw [← hhead]
    simp only [w', shiftWord, t, r]
    congr 1; apply Fin.ext; dsimp only
    have hpos : (0 : ℤ) < L := by omega
    have hnn0 : 0 ≤ n0 % (L : ℤ) := Int.emod_nonneg _ hpos.ne'
    have hlt0 : n0 % (L : ℤ) < L := Int.emod_lt_of_pos _ hpos
    set r0 := (n0 % (L : ℤ)).toNat
    have hr0_eq : (r0 : ℤ) = n0 % (L : ℤ) := Int.toNat_of_nonneg hnn0
    have hr0_lt : r0 < L := by omega
    by_cases hc : r0 + 1 < L
    · have hmod1 : (n0 + 1) % (L : ℤ) = ((r0 + 1 : ℕ) : ℤ) := by
        rw [Int.add_emod, ← hr0_eq, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < L),
          Int.emod_eq_of_lt (by omega) (by omega)]
        push_cast; rfl
      rw [hmod1, Int.toNat_natCast]
      have hsum : L - 1 + (r0 + 1) = r0 + L := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hr0_lt]
    · have hr0_last : r0 = L - 1 := by omega
      have hmod1 : (n0 + 1) % (L : ℤ) = 0 := by
        have hlast : (r0 : ℤ) + 1 = L := by omega
        rw [Int.add_emod, ← hr0_eq, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < L),
          hlast, Int.emod_self]
      rw [hmod1, Int.toNat_zero, add_zero, Nat.mod_eq_of_lt (by omega : L - 1 < L), hr0_last]
  have hlr1_ne : ∃ v1 rest2, lr1 = v1 :: rest2 := by
    rcases lr1 with _ | ⟨v1, rest2⟩
    · have := congr_arg List.length hrev'
      simp at this
    · exact ⟨v1, rest2, rfl⟩
  obtain ⟨v1, rest2, hlr1⟩ := hlr1_ne
  rw [wordElem, hof'] at hz'_ax
  have hgeo : (z'.re - ξp) * (z'.re - ξm) + z'.im ^ 2 = 0 := (hax' z').mp hz'_ax
  have hmP := sd.loPos_hiPos_margin s1 u1 rest1
  have hmM := sd.loNeg_hiNeg_margin t1 v1 rest2
  rw [← hlr1] at hmM
  have hout1 : ¬ inOpenHalfDisk (sd.loP s1) (sd.hiP s1) z' := by
    rw [hs1]; exact hPn01
  have hout2 : ¬ inOpenHalfDisk (mob (sd.gen t1)⁻¹ (sd.hiP t1))
      (mob (sd.gen t1)⁻¹ (sd.loP t1)) z' := by
    rw [ht1_eq]
    have hstep : z' = (sd.gen (t n0))⁻¹ • ((sd.zPrefix hL w n0)⁻¹ • z) := by
      dsimp only [z', γ]
      rw [sd.zPrefix_succ hL w n0, mul_inv_rev, mul_smul]
    rw [hstep]
    exact sd.halfDisk_small_neg_of_inOpenP (t n0) hPn0
  have hdisj : sd.hiP s1 < mob (sd.gen t1)⁻¹ (sd.hiP t1) ∨
      mob (sd.gen t1)⁻¹ (sd.loP t1) < sd.loP s1 := by
    have hlo := sd.inv_img_lo t1
    have hhi := sd.inv_img_hi t1
    rcases sd.disj_PM s1 t1 with h | h
    · left; linarith
    · right; linarith
  have him_sq : sd.eps ^ 2 / 2 ≤ z'.im ^ 2 :=
    im_lower_bound_of_geodesic sd.eps_pos hdisj
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hgeo hout1 hout2
  have him_lo : sd.eps / √2 ≤ z'.im := by
    have hsq_eq : (sd.eps / √2) ^ 2 = sd.eps ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
    have hle_sq : (sd.eps / √2) ^ 2 ≤ z'.im ^ 2 := by linarith
    nlinarith [z'.im_pos, div_pos sd.eps_pos (Real.sqrt_pos.mpr zero_lt_two)]
  have hξp_bounds : sd.Mmin ≤ ξp ∧ ξp ≤ sd.Mmax := by
    obtain ⟨a1, _, a3⟩ := sd.loPos_hiPos_props (u1 :: rest1) s1
    exact ⟨(sd.Mmin_le_loP s1).trans (a1.trans hp1), (hp2.trans a3).trans (sd.hiP_le_Mmax s1)⟩
  have hξm_bounds : sd.Mmin ≤ ξm ∧ ξm ≤ sd.Mmax := by
    obtain ⟨b1, _, b3⟩ := sd.loNeg_hiNeg_props lr1 t1
    exact ⟨(sd.Mmin_le_loM t1).trans (b1.trans hm1), (hm2.trans b3).trans (sd.hiM_le_Mmax t1)⟩
  have hre_bounds : sd.Mmin ≤ z'.re ∧ z'.re ≤ sd.Mmax := by
    have hprod : (z'.re - ξp) * (z'.re - ξm) < 0 := by
      have : 0 < z'.im ^ 2 := sq_pos_of_pos z'.im_pos; linarith
    constructor <;> by_contra h' <;> push Not at h' <;> nlinarith
  have him_hi : z'.im ≤ (sd.Mmax - sd.Mmin) / 2 := by
    have h1 : z'.im ^ 2 = (z'.re - ξp) * (ξm - z'.re) := by linarith
    have h2 : (z'.re - ξp) * (ξm - z'.re) ≤ ((ξm - ξp) / 2) ^ 2 := by
      nlinarith [sq_nonneg ((z'.re - ξp) - (ξm - z'.re))]
    have h3 : |ξm - ξp| ≤ sd.Mmax - sd.Mmin := by
      rw [abs_le]; constructor <;> linarith
    have h4 : ((ξm - ξp) / 2) ^ 2 ≤ ((sd.Mmax - sd.Mmin) / 2) ^ 2 := by
      have : (ξm - ξp) ^ 2 ≤ (sd.Mmax - sd.Mmin) ^ 2 := by
        rw [← sq_abs (ξm - ξp)]
        exact sq_le_sq' (by linarith [abs_nonneg (ξm - ξp)]) h3
      linarith
    have h5 : z'.im ^ 2 ≤ ((sd.Mmax - sd.Mmin) / 2) ^ 2 := by linarith
    have hnn : 0 ≤ (sd.Mmax - sd.Mmin) / 2 := by linarith [sd.hltP false, sd.Mmin_le_loP false, sd.hiP_le_Mmax false]
    nlinarith [z'.im_pos]
  refine ⟨r, γ, hγ_mem, ⟨hre_bounds.1, hre_bounds.2, him_lo, him_hi⟩, ?_⟩
  rw [wordElem, hof']
  exact hz'_ax

/-! ### Counting bad words of length 2m -/

open scoped Classical in
lemma card_words_hitting_point_le (sd : SchottkyData Γ) {m : ℕ} (hm : 1 ≤ m) (q : ℍ) :
    ((Finset.univ : Finset (Fin (2 * m) → Bool)).filter
      (fun w => q ∈ OMA.S_mo_195094.axis (sd.wordElem w))).card ≤ 5 * 2 ^ m := by
  let splitEquiv : (Fin (2 * m) → Bool) ≃ (Fin m → Bool) × (Fin m → Bool) :=
    { toFun := fun w => (fun i => w ⟨i.val, by omega⟩, fun i => w ⟨m + i.val, by omega⟩)
      invFun := fun p i => if h : i.val < m then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - m, by omega⟩
      left_inv := fun w => by
        funext i
        by_cases h : i.val < m
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; apply Fin.ext; simp; omega
      right_inv := fun ⟨u, v⟩ => by
        apply Prod.ext <;> funext i
        · simp [i.isLt]
        · have hnot : ¬ m + i.val < m := by omega
          simp [hnot] }
  let uHead : (Fin m → Bool) → Bool := fun u => u ⟨0, hm⟩
  let uTail : (Fin m → Bool) → List Bool :=
    fun u => List.ofFn (fun i : Fin (m - 1) => u ⟨i.val + 1, by omega⟩)
  let vHead : (Fin m → Bool) → Bool := fun v => v ⟨m - 1, by omega⟩
  let vTail : (Fin m → Bool) → List Bool :=
    fun v => List.ofFn (fun i : Fin (m - 1) => v ⟨m - 2 - i.val, by omega⟩)
  let uLo : (Fin m → Bool) → ℝ := fun u => sd.loPos (uHead u) (uTail u)
  let uHi : (Fin m → Bool) → ℝ := fun u => sd.hiPos (uHead u) (uTail u)
  let vLo : (Fin m → Bool) → ℝ := fun v => sd.loNeg (vHead v) (vTail v)
  let vHi : (Fin m → Bool) → ℝ := fun v => sd.hiNeg (vHead v) (vTail v)
  have hu_ofFn : ∀ u : Fin m → Bool, List.ofFn u = uHead u :: uTail u := by
    intro u
    apply List.ext_getElem
    · simp [uTail]; omega
    · intro i hi1 _
      rw [List.length_ofFn] at hi1
      cases i with
      | zero => simp [uHead]
      | succ k => simp [uTail]
  have hv_rev : ∀ v : Fin m → Bool, (List.ofFn v).reverse = vHead v :: vTail v := by
    intro v
    apply List.ext_getElem
    · simp [vTail]; omega
    · intro i hi1 _
      simp only [List.length_reverse, List.length_ofFn] at hi1
      rw [List.getElem_reverse, List.getElem_ofFn]
      cases i with
      | zero => simp [vHead]
      | succ k =>
        simp only [List.getElem_cons_succ, vTail, List.getElem_ofFn, List.length_ofFn]
        congr 1; apply Fin.ext; simp; omega
  have hjoin_ofFn : ∀ p : (Fin m → Bool) × (Fin m → Bool),
      List.ofFn (splitEquiv.symm p) = List.ofFn p.1 ++ List.ofFn p.2 := by
    intro ⟨u, v⟩
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 _
      rw [List.length_ofFn] at hi1
      rw [List.getElem_ofFn]
      by_cases hlt : i < m
      · have hlen : i < (List.ofFn u).length := by simp; omega
        rw [List.getElem_append_left hlen, List.getElem_ofFn]
        simp [splitEquiv, hlt]
      · have hlen : ¬ i < (List.ofFn u).length := by simp; omega
        rw [List.getElem_append_right (not_lt.mp hlen), List.getElem_ofFn]
        simp [splitEquiv, hlt]
  have hu_lt : ∀ u, uLo u < uHi u := fun u => (sd.loPos_hiPos_props (uTail u) (uHead u)).2.1
  have hv_lt : ∀ v, vLo v < vHi v := fun v => (sd.loNeg_hiNeg_props (vTail v) (vHead v)).2.1
  have hu_disj : ∀ u1 u2 : Fin m → Bool, u1 ≠ u2 → uHi u1 < uLo u2 ∨ uHi u2 < uLo u1 := by
    intro u1 u2 hne
    refine sd.pos_interval_disj (m - 1) (uHead u1) (uHead u2) (uTail u1) (uTail u2)
      (by simp [uTail]) (by simp [uTail]) ?_
    intro heq
    apply hne
    have hlist : List.ofFn u1 = List.ofFn u2 := by
      rw [hu_ofFn u1, hu_ofFn u2]
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      rw [h1, h2]
    exact List.ofFn_injective hlist
  have hv_disj : ∀ v1 v2 : Fin m → Bool, v1 ≠ v2 → vHi v1 < vLo v2 ∨ vHi v2 < vLo v1 := by
    intro v1 v2 hne
    refine sd.neg_interval_disj (m - 1) (vHead v1) (vHead v2) (vTail v1) (vTail v2)
      (by simp [vTail]) (by simp [vTail]) ?_
    intro heq
    apply hne
    have hlist : (List.ofFn v1).reverse = (List.ofFn v2).reverse := by
      rw [hv_rev v1, hv_rev v2]
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      rw [h1, h2]
    exact List.ofFn_injective (List.reverse_injective hlist)
  have huLo_inj : Function.Injective uLo := by
    intro u1 u2 heq
    by_contra hne
    rcases hu_disj u1 u2 hne with h | h <;> linarith [hu_lt u1, hu_lt u2]
  have hvLo_inj : Function.Injective vLo := by
    intro v1 v2 heq
    by_contra hne
    rcases hv_disj v1 v2 hne with h | h <;> linarith [hv_lt v1, hv_lt v2]
  let Rel : (Fin m → Bool) → (Fin m → Bool) → Prop := fun u v =>
    ∃ t s : ℝ, uLo u ≤ t ∧ t ≤ uHi u ∧ vLo v ≤ s ∧ s ≤ vHi v ∧
      (q.re - t) * (q.re - s) + q.im ^ 2 = 0
  have hhit_rel : ∀ p : (Fin m → Bool) × (Fin m → Bool),
      q ∈ OMA.S_mo_195094.axis (sd.wordElem (splitEquiv.symm p)) → Rel p.1 p.2 := by
    intro ⟨u, v⟩ hq
    have hof : List.ofFn (splitEquiv.symm (u, v)) = uHead u :: (uTail u ++ List.ofFn v) := by
      rw [hjoin_ofFn (u, v), hu_ofFn u, List.cons_append]
    have hrev : (uHead u :: (uTail u ++ List.ofFn v)).reverse =
        vHead v :: (vTail v ++ (List.ofFn u).reverse) := by
      rw [← hof, hjoin_ofFn (u, v), List.reverse_append, hv_rev v, List.cons_append]
    obtain ⟨t1, lr1, ξp, ξm, hrev', hp1, hp2, hm1, hm2, _, _, _, _, _, _, hax⟩ :=
      sd.evalWord_fix_axis_trace (uHead u) (uTail u ++ List.ofFn v)
    rw [hrev] at hrev'
    rcases List.cons.inj hrev' with ⟨ht1, hlr1⟩
    subst ht1 hlr1
    rw [wordElem, hof] at hq
    have hgeo := (hax q).mp hq
    have hsub_p := sd.loPos_hiPos_append (uTail u) (List.ofFn v) (uHead u)
    have hsub_m := sd.loNeg_hiNeg_append (vTail v) (List.ofFn u).reverse (vHead v)
    exact ⟨ξp, ξm, hsub_p.1.trans hp1, hp2.trans hsub_p.2,
      hsub_m.1.trans hm1, hm2.trans hsub_m.2, hgeo⟩
  let Sbad : Finset ((Fin m → Bool) × (Fin m → Bool)) :=
    Finset.univ.filter (fun p => Rel p.1 p.2)
  have hcard_le_Sbad : ((Finset.univ : Finset (Fin (2 * m) → Bool)).filter
      (fun w => q ∈ OMA.S_mo_195094.axis (sd.wordElem w))).card ≤ Sbad.card := by
    rw [← Finset.card_image_of_injective _ splitEquiv.injective]
    refine Finset.card_le_card ?_
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨Finset.mem_univ _, hhit_rel (splitEquiv w) ?_⟩
    simpa only [Equiv.symm_apply_apply] using hw.2
  let Ult : Finset (Fin m → Bool) := Finset.univ.filter (fun u => uHi u < q.re)
  let Ugt : Finset (Fin m → Bool) := Finset.univ.filter (fun u => q.re < uLo u)
  let Umid : Finset (Fin m → Bool) := Finset.univ.filter (fun u => uLo u ≤ q.re ∧ q.re ≤ uHi u)
  have hpart : Sbad ⊆ (Sbad.filter (fun p => p.1 ∈ Umid)) ∪
      ((Sbad.filter (fun p => p.1 ∈ Ult)) ∪ (Sbad.filter (fun p => p.1 ∈ Ugt))) := by
    intro ⟨u, v⟩ hp
    simp only [Finset.mem_union, Finset.mem_filter, Umid, Ult, Ugt, Finset.mem_univ, true_and]
    by_cases h1 : uHi u < q.re
    · exact Or.inr (Or.inl ⟨hp, h1⟩)
    · by_cases h2 : q.re < uLo u
      · exact Or.inr (Or.inr ⟨hp, h2⟩)
      · exact Or.inl ⟨hp, not_lt.mp h2, not_lt.mp h1⟩
  have hUmid_card : Umid.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u1 hu1 u2 hu2
    simp only [Umid, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
    by_contra hne
    rcases hu_disj u1 u2 hne with h | h <;> linarith
  have hmid_bound : (Sbad.filter (fun p => p.1 ∈ Umid)).card ≤ 2 ^ m := by
    have hsub : Sbad.filter (fun p => p.1 ∈ Umid) ⊆ Umid ×ˢ (Finset.univ : Finset (Fin m → Bool)) := by
      intro p hp
      rw [Finset.mem_product]
      exact ⟨(Finset.mem_filter.mp hp).2, Finset.mem_univ _⟩
    calc (Sbad.filter (fun p => p.1 ∈ Umid)).card
        ≤ (Umid ×ˢ (Finset.univ : Finset (Fin m → Bool))).card := Finset.card_le_card hsub
      _ = Umid.card * (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_product _ _
      _ = Umid.card * 2 ^ m := by simp
      _ ≤ 1 * 2 ^ m := Nat.mul_le_mul_right _ hUmid_card
      _ = 2 ^ m := one_mul _
  have hside_bound : ∀ U : Finset (Fin m → Bool),
      ((∀ u ∈ U, uHi u < q.re) ∨ (∀ u ∈ U, q.re < uLo u)) →
      (Sbad.filter (fun p => p.1 ∈ U)).card ≤ 2 * 2 ^ m := by
    intro U hU
    let A : Finset ℝ := U.image uLo
    let B : Finset ℝ := (Finset.univ : Finset (Fin m → Bool)).image vLo
    let eA : Fin A.card ≃o A := A.orderIsoOfFin rfl
    let eB : Fin B.card ≃o B := B.orderIsoOfFin rfl
    let S' : Finset ((Fin m → Bool) × (Fin m → Bool)) := Sbad.filter (fun p => p.1 ∈ U)
    by_cases hUempty : U = ∅
    · subst hUempty
      have hSe : S' = ∅ := by ext p; simp [S']
      change S'.card ≤ 2 * 2 ^ m
      rw [hSe, Finset.card_empty]; positivity
    · have hApos : 0 < A.card := Finset.card_pos.mpr (Finset.Nonempty.image (Finset.nonempty_iff_ne_empty.mpr hUempty) uLo)
      have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨vLo (fun _ : Fin m => false),
        Finset.mem_image_of_mem vLo (Finset.mem_univ (fun _ : Fin m => false))⟩
      let ψ : (Fin m → Bool) × (Fin m → Bool) → Fin A.card × Fin B.card := fun p =>
        if hp : p.1 ∈ U then
          (eA.symm ⟨uLo p.1, Finset.mem_image_of_mem uLo hp⟩,
           eB.symm ⟨vLo p.2, Finset.mem_image_of_mem vLo (Finset.mem_univ p.2)⟩)
        else (⟨0, hApos⟩, ⟨0, hBpos⟩)
      have hψ_inj : Set.InjOn ψ (S' : Set _) := by
        intro p1 hp1 p2 hp2 heq
        have hu1 : p1.1 ∈ U := (Finset.mem_filter.mp hp1).2
        have hu2 : p2.1 ∈ U := (Finset.mem_filter.mp hp2).2
        simp only [ψ, hu1, hu2, ↓reduceDIte, Prod.mk.injEq] at heq
        have h1 : uLo p1.1 = uLo p2.1 := by
          have := congr_arg Subtype.val (eA.symm.injective heq.1)
          exact this
        have h2 : vLo p1.2 = vLo p2.2 := by
          have := congr_arg Subtype.val (eB.symm.injective heq.2)
          exact this
        exact Prod.ext (huLo_inj h1) (hvLo_inj h2)
      have hmono : ∀ a ∈ S'.image ψ, ∀ b ∈ S'.image ψ, a.1 < b.1 → a.2 ≤ b.2 := by
        intro a ha b hb hlt
        rcases Finset.mem_image.mp ha with ⟨⟨u1, v1⟩, h1, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨⟨u2, v2⟩, h2, rfl⟩
        have hu1 : u1 ∈ U := (Finset.mem_filter.mp h1).2
        have hu2 : u2 ∈ U := (Finset.mem_filter.mp h2).2
        have hrel1 : Rel u1 v1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have hrel2 : Rel u2 v2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        simp only [ψ, hu1, hu2, ↓reduceDIte] at hlt ⊢
        have huLo_lt : uLo u1 < uLo u2 := by
          have := (eA.symm.lt_iff_lt).mp hlt
          exact this
        have hu_ne : u1 ≠ u2 := fun h => by rw [h] at huLo_lt; exact lt_irrefl _ huLo_lt
        have huHi_lt : uHi u1 < uLo u2 := by
          rcases hu_disj u1 u2 hu_ne with h | h
          · exact h
          · linarith [hu_lt u1, hu_lt u2]
        obtain ⟨t1, s1, ht1a, ht1b, hs1a, hs1b, hgeo1⟩ := hrel1
        obtain ⟨t2, s2, ht2a, ht2b, hs2a, hs2b, hgeo2⟩ := hrel2
        have ht12 : t1 < t2 := by linarith
        have hsame_sign : 0 < (t1 - q.re) * (t2 - q.re) := by
          rcases hU with hlt_q | hgt_q
          · have h1q := hlt_q u1 hu1
            have h2q := hlt_q u2 hu2
            exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
          · have h1q := hgt_q u1 hu1
            have h2q := hgt_q u2 hu2
            exact mul_pos (by linarith) (by linarith)
        have ht1_ne : t1 - q.re ≠ 0 := left_ne_zero_of_mul hsame_sign.ne'
        have ht2_ne : t2 - q.re ≠ 0 := right_ne_zero_of_mul hsame_sign.ne'
        have hs1_eq : s1 = q.re - q.im ^ 2 / (t1 - q.re) := by
          have : (t1 - q.re) * (s1 - q.re) = -q.im ^ 2 := by linarith
          field_simp [ht1_ne]; linarith
        have hs2_eq : s2 = q.re - q.im ^ 2 / (t2 - q.re) := by
          have : (t2 - q.re) * (s2 - q.re) = -q.im ^ 2 := by linarith
          field_simp [ht2_ne]; linarith
        have hs12 : s1 < s2 := by
          have hdiff : s2 - s1 = q.im ^ 2 * (t2 - t1) / ((t1 - q.re) * (t2 - q.re)) := by
            rw [hs1_eq, hs2_eq]; field
          have hpos : 0 < s2 - s1 := by
            rw [hdiff]
            exact div_pos (mul_pos (sq_pos_of_pos q.im_pos) (sub_pos.mpr ht12)) hsame_sign
          linarith
        by_contra hgt_b
        push Not at hgt_b
        have hvLo_gt : vLo v2 < vLo v1 := (eB.symm.lt_iff_lt).mp hgt_b
        have hv_ne : v1 ≠ v2 := fun h => by rw [h] at hvLo_gt; exact lt_irrefl _ hvLo_gt
        have hvHi_lt : vHi v2 < vLo v1 := by
          rcases hv_disj v1 v2 hv_ne with h | h
          · linarith [hv_lt v1, hv_lt v2]
          · exact h
        linarith
      have hcard_img := card_monotone_rel (S'.image ψ) hmono
      rw [Finset.card_image_of_injOn hψ_inj] at hcard_img
      have hA_le : A.card ≤ 2 ^ m := by
        calc A.card ≤ U.card := Finset.card_image_le
          _ ≤ (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_le_univ U
          _ = 2 ^ m := by simp
      have hB_le : B.card ≤ 2 ^ m := by
        calc B.card ≤ (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_image_le
          _ = 2 ^ m := by simp
      change S'.card ≤ 2 * 2 ^ m
      omega
  have hlt_bound : (Sbad.filter (fun p => p.1 ∈ Ult)).card ≤ 2 * 2 ^ m :=
    hside_bound Ult (Or.inl fun u hu => (Finset.mem_filter.mp hu).2)
  have hgt_bound : (Sbad.filter (fun p => p.1 ∈ Ugt)).card ≤ 2 * 2 ^ m :=
    hside_bound Ugt (Or.inr fun u hu => (Finset.mem_filter.mp hu).2)
  have hSbad_bound : Sbad.card ≤ 5 * 2 ^ m := by
    calc Sbad.card
        ≤ ((Sbad.filter (fun p => p.1 ∈ Umid)) ∪
            ((Sbad.filter (fun p => p.1 ∈ Ult)) ∪ (Sbad.filter (fun p => p.1 ∈ Ugt)))).card :=
          Finset.card_le_card hpart
      _ ≤ (Sbad.filter (fun p => p.1 ∈ Umid)).card +
            ((Sbad.filter (fun p => p.1 ∈ Ult)) ∪ (Sbad.filter (fun p => p.1 ∈ Ugt))).card :=
          Finset.card_union_le _ _
      _ ≤ (Sbad.filter (fun p => p.1 ∈ Umid)).card +
            ((Sbad.filter (fun p => p.1 ∈ Ult)).card + (Sbad.filter (fun p => p.1 ∈ Ugt)).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ 2 ^ m + (2 * 2 ^ m + 2 * 2 ^ m) := by omega
      _ = 5 * 2 ^ m := by ring
  exact hcard_le_Sbad.trans hSbad_bound

lemma sq_lt_two_pow : ∀ m : ℕ, 5 ≤ m → m ^ 2 < 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) ^ 2 < 2 * k ^ 2 := by nlinarith
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

lemma exists_geodesic_avoiding (sd : SchottkyData Γ) (hΓ : CocFuchsian Γ) (n : ℕ) (x : Fin n → ℍ) :
    ∃ g ∈ Γ, 2 < |Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ)| ∧
      ∀ i : Fin n, ∀ h ∈ Γ, h • x i ∉ OMA.S_mo_195094.axis g := by
  classical
  let FC : Set ℍ := {z ∈ sd.Crect | ∃ i : Fin n, ∃ h ∈ Γ, h • x i = z}
  have hFC_fin : FC.Finite := by
    have hsub : FC ⊆ ⋃ i : Fin n, {z ∈ sd.Crect | ∃ h ∈ Γ, h • x i = z} := by
      intro z ⟨hzC, i, h, hh, hhz⟩
      exact Set.mem_iUnion.mpr ⟨i, hzC, h, hh, hhz⟩
    refine Set.Finite.subset (Set.finite_iUnion fun i => ?_) hsub
    let Ki : Set ℍ := sd.Crect ∪ {x i}
    have hKi : IsCompact Ki := sd.isCompact_Crect.union isCompact_singleton
    have hfin := hΓ.proper Ki hKi
    refine (hfin.image (fun h : SL(2, ℝ) => h • x i)).subset ?_
    intro z ⟨hzC, h, hh, hhz⟩
    refine ⟨h, ⟨hh, z, ⟨x i, Or.inr rfl, hhz⟩, Or.inl hzC⟩, hhz⟩
  let Ffin : Finset ℍ := hFC_fin.toFinset
  set M : ℕ := Ffin.card
  set m : ℕ := max 5 (10 * M + 1)
  have hm5 : 5 ≤ m := le_max_left 5 (10 * M + 1)
  have hm1 : 1 ≤ m := by omega
  have hL : 0 < 2 * m := by omega
  let Bad : Finset (Fin (2 * m) → Bool) :=
    Ffin.biUnion fun q =>
      (Finset.univ : Finset (Fin (2 * m))).biUnion fun r =>
        Finset.univ.filter (fun w => q ∈ OMA.S_mo_195094.axis (sd.wordElem (shiftWord hL r w)))
  have hBad_card : Bad.card ≤ 10 * M * m * 2 ^ m := by
    calc Bad.card
        ≤ ∑ q ∈ Ffin, ((Finset.univ : Finset (Fin (2 * m))).biUnion fun r =>
            Finset.univ.filter (fun w =>
              q ∈ OMA.S_mo_195094.axis (sd.wordElem (shiftWord hL r w)))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ q ∈ Ffin, ∑ r : Fin (2 * m),
            (Finset.univ.filter (fun w =>
              q ∈ OMA.S_mo_195094.axis (sd.wordElem (shiftWord hL r w)))).card :=
          Finset.sum_le_sum fun q _ => Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ Ffin, ∑ _r : Fin (2 * m), (5 * 2 ^ m) := by
          refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ => ?_
          have hbij := shiftWord_bijective hL r
          let e := Equiv.ofBijective (shiftWord hL r) hbij
          have hcard_eq : ((Finset.univ : Finset (Fin (2 * m) → Bool)).filter (fun w =>
              q ∈ OMA.S_mo_195094.axis (sd.wordElem (shiftWord hL r w)))).card =
              ((Finset.univ : Finset (Fin (2 * m) → Bool)).filter (fun w =>
                q ∈ OMA.S_mo_195094.axis (sd.wordElem w))).card := by
            refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
            · intro w hw
              rw [Finset.mem_filter] at hw ⊢
              exact ⟨Finset.mem_univ _, hw.2⟩
            · intro w1 _ w2 _ h; exact e.injective h
            · intro w hw
              refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
              rw [Finset.mem_filter] at hw ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              have hew : shiftWord hL r (e.symm w) = w := e.apply_symm_apply w
              rw [hew]
              exact hw.2
          rw [hcard_eq]
          exact sd.card_words_hitting_point_le hm1 q
      _ = M * (2 * m * (5 * 2 ^ m)) := by
          simp [M]
      _ = 10 * M * m * 2 ^ m := by ring
  have hlt_total : Bad.card < (Finset.univ : Finset (Fin (2 * m) → Bool)).card := by
    have htotal : (Finset.univ : Finset (Fin (2 * m) → Bool)).card = 2 ^ m * 2 ^ m := by
      simp [two_mul, pow_add]
    rw [htotal]
    have h1 : 10 * M < m := by
      have : 10 * M + 1 ≤ m := le_max_right 5 (10 * M + 1); omega
    have h2 : 10 * M * m < m ^ 2 := by nlinarith
    have h3 : m ^ 2 < 2 ^ m := sq_lt_two_pow m hm5
    have h4 : 10 * M * m < 2 ^ m := h2.trans h3
    have h5 : 10 * M * m * 2 ^ m < 2 ^ m * 2 ^ m :=
      Nat.mul_lt_mul_of_pos_right h4 (by positivity)
    exact lt_of_le_of_lt hBad_card h5
  obtain ⟨w, _, hw_notBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_total
  refine ⟨sd.wordElem w, sd.wordElem_mem w, ?_, ?_⟩
  · rcases hof : List.ofFn w with _ | ⟨s0, rest⟩
    · have := congr_arg List.length hof; simp at this; omega
    · rw [wordElem, hof]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, htr, _⟩ := sd.evalWord_fix_axis_trace s0 rest
      exact htr
  · intro i h hh hmem
    obtain ⟨r, γ, hγ_mem, hC, hax⟩ := sd.transition_to_Crect (by omega : 2 ≤ 2 * m) w hmem
    have hq_FC : γ • (h • x i) ∈ FC :=
      ⟨hC, i, γ * h, Γ.mul_mem hγ_mem hh, by rw [mul_smul]⟩
    have hq_Ffin : γ • (h • x i) ∈ Ffin := hFC_fin.mem_toFinset.mpr hq_FC
    apply hw_notBad
    rw [Finset.mem_biUnion]
    refine ⟨γ • (h • x i), hq_Ffin, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨r, Finset.mem_univ r, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ w, hax⟩

end SchottkyData

end Mo195094Proof

theorem OMA.solution : type_of% @OMA.S_mo_195094.main := by
  intro Γ hfree hprop hcocomp n x
  have hΓ : Mo195094Proof.CocFuchsian Γ := ⟨hfree, hprop, hcocomp⟩
  obtain ⟨P, ⟨sd⟩⟩ := hΓ.exists_conj_schottky
  have hΓ' : Mo195094Proof.CocFuchsian (Mo195094Proof.conjSubgroup P Γ) := hΓ.conj P
  obtain ⟨g', hg', htr', havoid'⟩ := sd.exists_geodesic_avoiding hΓ' n (fun i => P • x i)
  rcases Mo195094Proof.mem_conjSubgroup.mp hg' with ⟨g, hg, rfl⟩
  refine ⟨g, hg, ?_, ?_⟩
  · rwa [Mo195094Proof.trace_conj] at htr'
  · intro i h hh hmem
    apply havoid' i (P * h * P⁻¹) (Mo195094Proof.mem_conjSubgroup.mpr ⟨h, hh, rfl⟩)
    rw [Mo195094Proof.axis_conj]
    have heq : P⁻¹ • ((P * h * P⁻¹) • (P • x i)) = h • x i := by
      simp only [← mul_smul]; congr 1; group
    rw [heq]
    exact hmem
