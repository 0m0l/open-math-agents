import OMAStatements.S_mo_151344
import Mathlib

open MeasureTheory Complex
open scoped BigOperators Matrix

namespace MO151344Lemmas

/-- 1D shifted complex Gaussian integral over `ℂ` (with standard Lebesgue measure `volume`). -/
lemma integral_complex_gaussian_shifted {a : ℂ} (ha : 0 < a.re) (b c : ℂ) :
    ∫ z : ℂ, Complex.exp (-a * (star z * z) + b * z + c * star z) =
      ((Real.pi : ℂ) / a) * Complex.exp (b * c / a) := by
  have ha_ne : a ≠ 0 := by intro h; simp [h] at ha
  have hneg : (-a).re < 0 := by simpa using ha
  have hpi_ne : (Real.pi : ℂ) / a ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ha_ne
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp']
  have hsplit : ∀ p : ℝ × ℝ,
      Complex.exp (-a * (star (Complex.measurableEquivRealProd.symm p) * Complex.measurableEquivRealProd.symm p) +
        b * Complex.measurableEquivRealProd.symm p + c * star (Complex.measurableEquivRealProd.symm p)) =
      Complex.exp (-a * (p.1 : ℂ) ^ 2 + (b + c) * (p.1 : ℂ) + 0) *
      Complex.exp (-a * (p.2 : ℂ) ^ 2 + (I * (b - c)) * (p.2 : ℂ) + 0) := by
    intro ⟨x, y⟩
    rw [← Complex.exp_add]
    congr 1
    have hval : Complex.measurableEquivRealProd.symm (x, y) = (x : ℂ) + (y : ℂ) * I := by
      apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]
    have hstar : star ((x : ℂ) + (y : ℂ) * I) = (x : ℂ) - (y : ℂ) * I := by
      simp [sub_eq_add_neg]
    rw [hval, hstar]
    ring_nf
    simp [Complex.I_sq]
    ring
  simp_rw [hsplit]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    MeasureTheory.integral_prod_mul
      (f := fun x : ℝ => Complex.exp (-a * (x : ℂ) ^ 2 + (b + c) * (x : ℂ) + 0))
      (g := fun y : ℝ => Complex.exp (-a * (y : ℂ) ^ 2 + (I * (b - c)) * (y : ℂ) + 0)),
    integral_cexp_quadratic hneg (b + c) 0,
    integral_cexp_quadratic hneg (I * (b - c)) 0]
  have hpow : ((Real.pi : ℂ) / - -a) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) / - -a) ^ (1 / 2 : ℂ) =
      (Real.pi : ℂ) / a := by
    rw [neg_neg, ← Complex.cpow_add _ _ hpi_ne]
    norm_num
  calc
    ((Real.pi : ℂ) / - -a) ^ (1 / 2 : ℂ) * Complex.exp (0 - (b + c) ^ 2 / (4 * -a)) *
      (((Real.pi : ℂ) / - -a) ^ (1 / 2 : ℂ) * Complex.exp (0 - (I * (b - c)) ^ 2 / (4 * -a)))
      = (((Real.pi : ℂ) / - -a) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) / - -a) ^ (1 / 2 : ℂ)) *
        (Complex.exp (0 - (b + c) ^ 2 / (4 * -a)) * Complex.exp (0 - (I * (b - c)) ^ 2 / (4 * -a))) := by
        ring
    _ = ((Real.pi : ℂ) / a) * Complex.exp (b * c / a) := by
        rw [hpow, ← Complex.exp_add]
        congr 2
        field_simp [ha_ne]
        ring_nf
        simp [Complex.I_sq]
        ring

/-- Strict accretivity: `0 < Re(vᴴ M v)` for every nonzero `v`. -/
def Accretive {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : Prop :=
  ∀ v : ι → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ M.mulVec v).re

lemma accretive_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : Accretive M) : M.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := hM v hv_ne
  rw [hv_ker, dotProduct_zero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

lemma accretive_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : Accretive M) : Accretive M⁻¹ := by
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (accretive_det_ne_zero hM)
  intro u hu
  let v := M⁻¹.mulVec u
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hu
    have := congrArg M.mulVec hv0
    simp only [v, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact this
  have hMv : M.mulVec v = u := by
    simp [v, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet]
  have hpos := hM v hv_ne
  have hconj : star (star v ⬝ᵥ M.mulVec v) = star u ⬝ᵥ v := by
    rw [hMv]
    simp [dotProduct, mul_comm]
  have hre : (star u ⬝ᵥ v).re = (star v ⬝ᵥ M.mulVec v).re := by
    rw [← hconj, Complex.star_def, Complex.conj_re]
  simpa [v, hre] using hpos

/-- 1-step Schur complement of `M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ` with respect to `M 0 0`. -/
noncomputable def schur1 {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => M i.succ j.succ - M i.succ 0 * (M 0 0)⁻¹ * M 0 j.succ

lemma accretive_diag_pos {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hM : Accretive M) : 0 < (M 0 0).re := by
  let e0 : Fin (n + 1) → ℂ := Pi.single 0 1
  have he0 : e0 ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [e0] at this
  have hpos := hM e0 he0
  simpa [e0, dotProduct, Matrix.mulVec, Pi.single_apply] using hpos

lemma accretive_schur1 {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hM : Accretive M) : Accretive (schur1 M) := by
  have h00_pos := accretive_diag_pos hM
  have h00_ne : M 0 0 ≠ 0 := by intro h; simp [h] at h00_pos
  have hdetM : IsUnit M.det := isUnit_iff_ne_zero.mpr (accretive_det_ne_zero hM)
  have hMinv : Accretive M⁻¹ := accretive_inv hM
  -- The bottom-right block of M⁻¹ is a right/left inverse of schur1 M!
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => M⁻¹ i.succ j.succ
  have hB_acc : Accretive B := by
    intro w hw
    let u : Fin (n + 1) → ℂ := Fin.cons 0 w
    have hu : u ≠ 0 := by
      intro h0
      apply hw
      ext i
      have := congrFun h0 i.succ
      simpa [u] using this
    have hpos := hMinv u hu
    have heq : star u ⬝ᵥ M⁻¹.mulVec u = star w ⬝ᵥ B.mulVec w := by
      simp [u, B, dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
    simpa [heq] using hpos
  -- Show schur1 M * B = 1, hence schur1 M = B⁻¹ is accretive!
  have hmul_id : schur1 M * B = 1 := by
    ext i j
    have h1 : (M * M⁻¹) i.succ j.succ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i.succ j.succ := by
      rw [Matrix.mul_nonsing_inv M hdetM]
    have h0 : (M * M⁻¹) 0 j.succ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) 0 j.succ := by
      rw [Matrix.mul_nonsing_inv M hdetM]
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Fin.succ_inj] at h1 h0
    rw [if_neg (Fin.succ_ne_zero j).symm] at h0
    have h0' : M⁻¹ 0 j.succ = -((M 0 0)⁻¹ * ∑ k : Fin n, M 0 k.succ * M⁻¹ k.succ j.succ) := by
      have hmul0 := congrArg ((M 0 0)⁻¹ * ·) h0
      simp only [mul_add, ← mul_assoc, inv_mul_cancel₀ h00_ne, one_mul, mul_zero] at hmul0
      exact eq_neg_of_add_eq_zero_left hmul0
    simp only [Matrix.mul_apply, schur1, B, Matrix.of_apply, Matrix.one_apply, sub_mul,
      Finset.sum_sub_distrib]
    have hsum : ∑ k : Fin n, M i.succ 0 * (M 0 0)⁻¹ * M 0 k.succ * M⁻¹ k.succ j.succ =
        -(M i.succ 0 * M⁻¹ 0 j.succ) := by
      rw [h0']
      have : ∀ k : Fin n, M i.succ 0 * (M 0 0)⁻¹ * M 0 k.succ * M⁻¹ k.succ j.succ =
          M i.succ 0 * ((M 0 0)⁻¹ * (M 0 k.succ * M⁻¹ k.succ j.succ)) := fun k => by ring
      simp_rw [this, ← Finset.mul_sum]
      ring
    rw [hsum, sub_neg_eq_add, add_comm]
    exact h1
  have hBdet : IsUnit B.det := isUnit_iff_ne_zero.mpr (accretive_det_ne_zero hB_acc)
  have hS_eq : schur1 M = B⁻¹ := by
    calc schur1 M = schur1 M * (B * B⁻¹) := by rw [Matrix.mul_nonsing_inv B hBdet, Matrix.mul_one]
      _ = (schur1 M * B) * B⁻¹ := by rw [Matrix.mul_assoc]
      _ = B⁻¹ := by rw [hmul_id, Matrix.one_mul]
  rw [hS_eq]
  exact accretive_inv hB_acc

lemma det_schur1 {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hM : Accretive M) : M.det = M 0 0 * (schur1 M).det := by
  have h00_pos := accretive_diag_pos hM
  have h00_ne : M 0 0 ≠ 0 := by intro h; simp [h] at h00_pos
  let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
    (finSumFinEquiv (m := 1) (n := n)).trans (finCongr (Nat.add_comm 1 n))
  have he0 : e (Sum.inl 0) = 0 := by ext; simp [e]
  have hei : ∀ i : Fin n, e (Sum.inr i) = i.succ := by
    intro i; ext; simp [e]
  let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => M 0 0
  let B : Matrix (Fin 1) (Fin n) ℂ := Matrix.of fun _ j => M 0 j.succ
  let C : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun i _ => M i.succ 0
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => M i.succ j.succ
  have hblk : M.submatrix e e = Matrix.fromBlocks A B C D := by
    ext x y
    cases x with
    | inl a =>
      fin_cases a
      cases y with
      | inl b => fin_cases b; simp [A, he0]
      | inr j => simp [B, he0, hei]
    | inr i =>
      cases y with
      | inl b => fin_cases b; simp [C, he0, hei]
      | inr j => simp [D, hei]
  have hAdet : A.det = M 0 0 := by simp [A]
  have hAunit : IsUnit A.det := by rw [hAdet]; exact isUnit_iff_ne_zero.mpr h00_ne
  let : Invertible A := Matrix.invertibleOfIsUnitDet A hAunit
  have hAinv : ⅟A = Matrix.of fun _ _ => (M 0 0)⁻¹ := by
    rw [Matrix.invOf_eq_nonsing_inv]
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j
    simp [A, Matrix.mul_apply, mul_inv_cancel₀ h00_ne]
  have hschur : D - C * ⅟A * B = schur1 M := by
    ext i j
    simp [D, C, B, hAinv, schur1, Matrix.mul_apply]
  calc
    M.det = (M.submatrix e e).det := (Matrix.det_submatrix_equiv_self e M).symm
    _ = (Matrix.fromBlocks A B C D).det := by rw [hblk]
    _ = A.det * (D - C * ⅟A * B).det := Matrix.det_fromBlocks₁₁ A B C D
    _ = M 0 0 * (schur1 M).det := by rw [hAdet, hschur]

lemma accretive_coercive {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : Accretive M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Fin n → ℂ, δ * (∑ i : Fin n, ‖v i‖ ^ 2) ≤ (star v ⬝ᵥ M.mulVec v).re := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, zero_lt_one, fun v => by simp [dotProduct]⟩
  · have hcomp : IsCompact (Metric.sphere (0 : Fin n → ℂ) 1) := isCompact_sphere 0 1
    have hne : (Metric.sphere (0 : Fin n → ℂ) 1).Nonempty := by
      have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      refine ⟨fun _ => (1 : ℂ), ?_⟩
      simp [Pi.norm_def, Finset.sup_const Finset.univ_nonempty]
    let f : (Fin n → ℂ) → ℝ := fun v => (star v ⬝ᵥ M.mulVec v).re
    have hf_cont : Continuous f := by
      unfold f
      refine Complex.continuous_re.comp ?_
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    obtain ⟨v0, hv0_mem, hv0_min⟩ := hcomp.exists_isMinOn hne hf_cont.continuousOn
    have hv0_ne : v0 ≠ 0 := by
      intro h0
      simp [h0] at hv0_mem
    have hmin_pos : 0 < f v0 := hM v0 hv0_ne
    refine ⟨f v0 / (n : ℝ), div_pos hmin_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)), fun v => ?_⟩
    by_cases hv : v = 0
    · simp [hv, dotProduct]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : Fin n → ℂ := (‖v‖⁻¹ : ℝ) • v
      have hu_mem : u ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']
      have hfu : f v0 ≤ f u := hv0_min hu_mem
      have hscale : f v = ‖v‖ ^ 2 * f u := by
        have h1 : star v ⬝ᵥ M.mulVec v = ((‖v‖ ^ 2 : ℝ) : ℂ) * (star u ⬝ᵥ M.mulVec u) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          have hinv : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnv.ne'
          have hui : star u i = ((‖v‖⁻¹ : ℝ) : ℂ) * star v i := by
            simp [u, Pi.star_apply, Pi.smul_apply, Complex.real_smul]
          have huj : u j = ((‖v‖⁻¹ : ℝ) : ℂ) * v j := by
            simp [u, Pi.smul_apply, Complex.real_smul]
          rw [hui, huj]
          push_cast
          field_simp [hinv]
        have hre := congrArg Complex.re h1
        rw [Complex.re_ofReal_mul] at hre
        exact hre
      have hsum_le : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ (n : ℝ) * ‖v‖ ^ 2 := by
        calc
          ∑ i : Fin n, ‖v i‖ ^ 2 ≤ ∑ _i : Fin n, ‖v‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
          _ = (n : ℝ) * ‖v‖ ^ 2 := by simp
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      calc
        f v0 / (n : ℝ) * ∑ i : Fin n, ‖v i‖ ^ 2
            ≤ f v0 / (n : ℝ) * ((n : ℝ) * ‖v‖ ^ 2) := by
              exact mul_le_mul_of_nonneg_left hsum_le (div_nonneg hmin_pos.le hn_pos.le)
        _ = ‖v‖ ^ 2 * f v0 := by field_simp [hn_pos.ne']
        _ ≤ ‖v‖ ^ 2 * f u := mul_le_mul_of_nonneg_left hfu (sq_nonneg _)
        _ = f v := hscale.symm

lemma integrable_complex_gaussian_1d {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun z : ℂ => Real.exp (-δ * ‖z‖ ^ 2)) := by
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  have hsplit : ∀ p : ℝ × ℝ,
      Real.exp (-δ * ‖Complex.measurableEquivRealProd.symm p‖ ^ 2) =
      Real.exp (-δ * p.1 ^ 2) * Real.exp (-δ * p.2 ^ 2) := by
    intro ⟨x, y⟩
    rw [← Real.exp_add]
    congr 1
    have hnorm : ‖Complex.measurableEquivRealProd.symm (x, y)‖ ^ 2 = x ^ 2 + y ^ 2 := by
      have hval : Complex.measurableEquivRealProd.symm (x, y) = (x : ℂ) + (y : ℂ) * I := by
        apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]
      rw [hval, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    rw [hnorm]
    ring
  have hfun : (fun z : ℂ => Real.exp (-δ * ‖z‖ ^ 2)) ∘ Complex.measurableEquivRealProd.symm =
      fun p : ℝ × ℝ => Real.exp (-δ * p.1 ^ 2) * Real.exp (-δ * p.2 ^ 2) := funext hsplit
  rw [hfun]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
  exact (integrable_exp_neg_mul_sq hδ).mul_prod (integrable_exp_neg_mul_sq hδ)

lemma integrable_complex_gaussian_fin {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : Accretive M) :
    Integrable (fun v : Fin n → ℂ => Complex.exp (-(star v ⬝ᵥ M.mulVec v))) := by
  obtain ⟨δ, hδ, hcoerc⟩ := accretive_coercive hM
  have hdom : Integrable (fun v : Fin n → ℂ => ∏ i : Fin n, Real.exp (-δ * ‖v i‖ ^ 2)) := by
    change Integrable (fun v : Fin n → ℂ => ∏ i : Fin n, Real.exp (-δ * ‖v i‖ ^ 2))
      (Measure.pi fun _ : Fin n => (volume : Measure ℂ))
    exact Integrable.fintype_prod (f := fun (_ : Fin n) (z : ℂ) => Real.exp (-δ * ‖z‖ ^ 2))
      fun _ => integrable_complex_gaussian_1d hδ
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  · rw [Complex.norm_exp, Complex.neg_re, ← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have h1 := hcoerc v
    have h2 : ∑ i : Fin n, -δ * ‖v i‖ ^ 2 = -(δ * ∑ i : Fin n, ‖v i‖ ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith

theorem integral_complex_gaussian_fin :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ),
      Accretive M →
      ∫ v : Fin n → ℂ, Complex.exp (-(star v ⬝ᵥ M.mulVec v)) =
        (Real.pi : ℂ) ^ n / M.det
  | 0, M, _ => by
    have hvol : (volume : Measure (Fin 0 → ℂ)) Set.univ = 1 := by
      change (Measure.pi fun _ : Fin 0 => (volume : Measure ℂ)) Set.univ = 1
      simp
    simp [dotProduct, Matrix.det_fin_zero, Measure.real, hvol]
  | n + 1, M, hM => by
    have h00_pos := accretive_diag_pos hM
    have h00_ne : M 0 0 ≠ 0 := by intro h; simp [h] at h00_pos
    have hS : Accretive (schur1 M) := accretive_schur1 hM
    have hdet : M.det = M 0 0 * (schur1 M).det := det_schur1 hM
    have hint : Integrable (fun v : Fin (n + 1) → ℂ => Complex.exp (-(star v ⬝ᵥ M.mulVec v))) :=
      integrable_complex_gaussian_fin hM
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
    rw [← hmp.symm.integral_comp']
    have hint_prod : Integrable (fun p : ℂ × (Fin n → ℂ) =>
        Complex.exp (-(star (e.symm p) ⬝ᵥ M.mulVec (e.symm p)))) (volume.prod volume) :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
    rw [MeasureTheory.integral_prod_symm _ hint_prod]
    have hinner : ∀ w : Fin n → ℂ,
        (∫ z : ℂ, Complex.exp (-(star (e.symm (z, w)) ⬝ᵥ M.mulVec (e.symm (z, w))))) =
          ((Real.pi : ℂ) / M 0 0) * Complex.exp (-(star w ⬝ᵥ (schur1 M).mulVec w)) := by
      intro w
      let b : ℂ := -(∑ i : Fin n, star (w i) * M i.succ 0)
      let c : ℂ := -(∑ j : Fin n, M 0 j.succ * w j)
      let q : ℂ := -(∑ i : Fin n, star (w i) * ∑ j : Fin n, M i.succ j.succ * w j)
      have hexp : ∀ z : ℂ,
          Complex.exp (-(star (e.symm (z, w)) ⬝ᵥ M.mulVec (e.symm (z, w)))) =
            Complex.exp (-M 0 0 * (star z * z) + b * z + c * star z) * Complex.exp q := by
        intro z
        rw [← Complex.exp_add]
        congr 1
        have hcons : e.symm (z, w) = Fin.cons z w := by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp [e]
        rw [hcons]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          Pi.star_apply, b, c, q, mul_add, Finset.sum_add_distrib]
        have hz : ∑ x : Fin n, star (w x) * (M x.succ 0 * z) =
            (∑ x : Fin n, star (w x) * M x.succ 0) * z := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hz]
        ring
      simp_rw [hexp, MeasureTheory.integral_mul_const]
      rw [integral_complex_gaussian_shifted h00_pos b c, mul_assoc, ← Complex.exp_add]
      congr 2
      have hschur_quad :
          b * c / M 0 0 + q = -(star w ⬝ᵥ (schur1 M).mulVec w) := by
        simp only [b, c, q, schur1, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply,
          sub_mul, Finset.sum_sub_distrib, mul_sub]
        have hbc : b * c / M 0 0 =
            ∑ i : Fin n, star (w i) * ∑ j : Fin n, M i.succ 0 * (M 0 0)⁻¹ * M 0 j.succ * w j := by
          simp only [b, c, neg_mul, mul_neg, neg_neg, div_eq_mul_inv]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hneg : -(∑ i : Fin n, star (w i) * ∑ j : Fin n, M i.succ j.succ * w j -
            ∑ i : Fin n, star (w i) * ∑ j : Fin n, M i.succ 0 * (M 0 0)⁻¹ * M 0 j.succ * w j) =
            (∑ i : Fin n, star (w i) * ∑ j : Fin n, M i.succ 0 * (M 0 0)⁻¹ * M 0 j.succ * w j) +
            -(∑ i : Fin n, star (w i) * ∑ j : Fin n, M i.succ j.succ * w j) := by ring
        rw [hbc, hneg]
      exact hschur_quad
    simp_rw [hinner]
    rw [MeasureTheory.integral_const_mul, integral_complex_gaussian_fin (schur1 M) hS, hdet]
    have hSdet : (schur1 M).det ≠ 0 := accretive_det_ne_zero hS
    field_simp [h00_ne, hSdet]
    ring

end MO151344Lemmas

namespace OMA.S_mo_151344

private theorem edgeSum {r : ℕ} (L : Fin r → Fin r → Prop) [DecidableRel L]
    (hs : ∀ i j, L i j → L j i) (T : Fin r → Fin r → ℂ) :
    ∑ i, ∑ j, (sCoeff L i j : ℂ) * T i j =
    ∑ e : linkedEdges L, (T e.1.1 e.1.2 - T e.1.2 e.1.1) := by
  let U (i j : Fin r) (x : ℂ) := if i < j ∧ L i j then x else 0
  have h i j : (sCoeff L i j : ℂ) * T i j = U i j (T i j) - U j i (T i j) := by
    by_cases hl : L i j
    · have hr := hs i j hl
      rcases lt_trichotomy i j with hij | rfl | hji <;> simp_all [sCoeff, U, asymm]
    · have hr : ¬ L j i := fun hh => hl (hs j i hh)
      simp [sCoeff, U, hl, hr]
  simp_rw [h, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => U j i (T i j)), ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_coe_sort (f := fun e : Fin r × Fin r => T e.1 e.2 - T e.2 e.1)]
  simp only [linkedEdges, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases ht : i < j ∧ L i j <;> simp [U, ht]

theorem trace_split {r : ℕ} (N : Fin r → ℕ) (L : Fin r → Fin r → Prop) [DecidableRel L]
    (hs : ∀ i j, L i j → L j i)
    (Φ : (i : Fin r) → Matrix (Fin (N i)) (Fin (N i)) ℂ)
    (Q : (e : linkedEdges L) → EdgeMat N e.1) :
    ∑ i, ∑ j, (sCoeff L i j : ℂ) * Matrix.trace (fullQ L Q i j * Φ j * fullQ L Q j i) =
    ∑ e : linkedEdges L, (sCoeff L e.1.1 e.1.2 : ℂ) *
      (Matrix.trace (Matrix.of (Q e) * Φ e.1.2 * (Matrix.of (Q e)).conjTranspose) -
       Matrix.trace ((Matrix.of (Q e)).conjTranspose * Φ e.1.1 * Matrix.of (Q e))) := by
  rw [edgeSum L hs]
  apply Finset.sum_congr rfl
  rintro ⟨⟨i,j⟩,h⟩ _
  obtain ⟨hlt, hl⟩ : i < j ∧ L i j := (Finset.mem_filter.mp h).2
  have hn : (j,i) ∉ linkedEdges L := fun hh => (asymm hlt) (Finset.mem_filter.mp hh).2.1
  simp [fullQ, h, hn, sCoeff, hlt, hl]

open scoped Matrix Kronecker

theorem vec_trace {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin m) (Fin n) ℂ) :
    star X.vec ⬝ᵥ ((Bᵀ ⊗ₖ (1 : Matrix (Fin m) _ ℂ) -
      (1 : Matrix (Fin n) _ ℂ) ⊗ₖ A) *ᵥ X.vec) =
    (X * B * Xᴴ).trace - (Xᴴ * A * X).trace := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.kronecker_mulVec_vec,
    Matrix.kronecker_mulVec_vec]
  simp only [Matrix.one_mul, Matrix.transpose_transpose, Matrix.transpose_one, Matrix.mul_one,
    Matrix.star_vec_dotProduct_vec]
  rw [Matrix.trace_mul_comm Xᴴ (X * B)]; simp only [Matrix.mul_assoc]

end OMA.S_mo_151344



open Matrix
open scoped Matrix Kronecker
namespace MO151344Alg

abbrev kd {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :=
  A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) - (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ B

theorem eigen_col {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) :
    ∃ (P : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (k : Fin (m+1)),
      IsUnit P.det ∧ ∀ i, i ≠ k → (P⁻¹ * A * P) i k = 0 := by
  classical
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue A.mulVecLin
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  obtain ⟨k,hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra! he; exact hv.2 (funext he)
  let P := (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℂ).updateCol k v
  have hp : IsUnit P.det := by
    dsimp [P]; rw [← Matrix.cramer_apply, Matrix.cramer_one]; exact isUnit_iff_ne_zero.mpr hk
  refine ⟨P,k,hp,?_⟩
  let e : Fin (m+1) → ℂ := Pi.single k 1
  have he : P *ᵥ e = v := by ext i; simp [e,P,Matrix.updateCol_self]
  have heig : A *ᵥ v = c • v := hv.apply_eq_smul
  have hcol : (P⁻¹ * A * P) *ᵥ e = c • e := by
    rw [← Matrix.mulVec_mulVec, he, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul,
      ← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hp, Matrix.one_mulVec]
  intro i hi
  simpa [e,Pi.single_eq_of_ne hi] using congrFun hcol i

theorem kd_conj {m n : ℕ} (A P : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (hp : IsUnit P.det) : (kd (P⁻¹ * A * P) B).det = (kd A B).det := by
  let I' := (1 : Matrix (Fin n) (Fin n) ℂ)
  have h : kd (P⁻¹ * A * P) B = (P⁻¹ ⊗ₖ I') * kd A B * (P ⊗ₖ I') := by
    simp [kd,I',Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul _ hp]
  rw [h,Matrix.det_mul,Matrix.det_mul, Matrix.det_kronecker, Matrix.det_kronecker]
  have hpi : P⁻¹.det * P.det = 1 := by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hp, Matrix.det_one]
  simp only [I',Matrix.det_one,one_pow,mul_one]
  rw [mul_right_comm, ← mul_pow,hpi,one_pow,one_mul]

private def splitIx {m n : ℕ} (k : Fin (m+1)) :
    Fin n ⊕ (Fin m × Fin n) ≃ (Fin (m+1) × Fin n) where
  toFun := Sum.elim (fun j => (k,j)) (fun p => (k.succAbove p.1,p.2))
  invFun := fun p => Fin.succAboveCases k (Sum.inl p.2) (fun i => Sum.inr (i,p.2)) p.1
  left_inv x := by rcases x with j | ⟨i,j⟩ <;> simp
  right_inv x := by
    rcases x with ⟨i,j⟩; induction i using Fin.succAboveCases k <;> simp

private theorem kd_split {m n : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (k : Fin (m+1)) (hk : ∀ i, i ≠ k → A i k = 0) :
    (kd A B).det = (A k k • (1 : Matrix (Fin n) (Fin n) ℂ) - B).det *
      (kd (A.submatrix k.succAbove k.succAbove) B).det := by
  let e := splitIx (n:=n) k
  rw [← Matrix.det_submatrix_equiv_self e (kd A B)]
  let C : Matrix (Fin n) (Fin m × Fin n) ℂ :=
    fun i p => kd A B (k,i) (k.succAbove p.1,p.2)
  have hb : (kd A B).submatrix e e = Matrix.fromBlocks (A k k • 1 - B) C 0
      (kd (A.submatrix k.succAbove k.succAbove) B) := by
    ext u v
    rcases u with i | ⟨i,j⟩ <;> rcases v with t | ⟨s,t⟩ <;>
      simp [C,e,splitIx,kd,Matrix.fromBlocks,Matrix.one_apply,hk,
        Fin.succAbove_ne, Fin.succAbove_right_injective.eq_iff, Matrix.submatrix,Matrix.of_apply] <;> split_ifs <;> simp_all
  rw [hb, Matrix.det_fromBlocks_zero₂₁]

theorem kd_det_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    (kd A Bᵀ).det = (kd A B).det := by
  induction m with
  | zero => simp [Matrix.det_isEmpty]
  | succ m ih =>
    obtain ⟨P,k,hp,hk⟩ := eigen_col A
    rw [← kd_conj A P Bᵀ hp, ← kd_conj A P B hp, kd_split _ Bᵀ k hk, kd_split _ B k hk, ih]
    congr 1
    rw [← Matrix.det_transpose ( _ - B)]
    simp

end MO151344Alg

namespace MO151344Glue
open MeasureTheory Matrix OMA.S_mo_151344 MO151344Alg
open scoped Matrix Kronecker

private def flatten {m n : ℕ} : (Fin m → Fin n → ℂ) ≃ᵐ (Fin (n*m) → ℂ) where
  toFun X := (Matrix.of X).vec ∘ finProdFinEquiv.symm
  invFun v i j := v (finProdFinEquiv (j,i))
  left_inv X := by funext i j; change X _ _ = _; rw [Equiv.symm_apply_apply]
  right_inv v := by funext t; exact congrArg v (finProdFinEquiv.apply_symm_apply t)
  measurable_toFun := by apply measurable_pi_lambda; intro t; change Measurable (fun X : Fin m → Fin n → ℂ => X (finProdFinEquiv.symm t).2 (finProdFinEquiv.symm t).1); exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  measurable_invFun := by apply measurable_pi_lambda; intro i; apply measurable_pi_lambda; intro j; exact measurable_pi_apply _

private theorem flatten_preserves {m n : ℕ} : MeasurePreserving (flatten (m:=m) (n:=n)) := by
  refine ⟨flatten.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
  rw [MeasurableEquiv.map_apply]
  have hr : flatten ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i : Fin m => Set.univ.pi (fun j : Fin n => s (finProdFinEquiv (j,i)))) := by
    ext X; simp only [Set.mem_preimage,Set.mem_univ_pi]
    constructor
    · intro h i j; simpa [flatten,flip] using h (finProdFinEquiv (j,i))
    · intro h t; obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective t
      simpa [flatten,flip] using h i j
  rw [hr, volume_pi_pi, ← finProdFinEquiv.prod_comp (fun t => volume (s t))]
  simp only [volume_pi_pi,Fintype.prod_prod_type]
  exact Finset.prod_comm

private theorem edgeIntegral {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) (g : ℂ) (hp : EdgePosDef g A B)
    (gauss : ∀ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ),
      (∀ v : Fin d → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ M.mulVec v).re) →
      ∫ v : Fin d → ℂ, Complex.exp (-(star v ⬝ᵥ M.mulVec v)) = (Real.pi : ℂ)^d / M.det) :
    (kronDiff A B).det ≠ 0 ∧
    (∫ X : Fin m → Fin n → ℂ, Complex.exp (-(1 / g) *
       (((Matrix.of X) * B * (Matrix.of X)ᴴ).trace - ((Matrix.of X)ᴴ * A * Matrix.of X).trace))) =
      (-(Real.pi : ℂ) * g)^(m*n) * (kronDiff A B).det⁻¹ := by
  let e : Fin (n*m) ≃ Fin n × Fin m := finProdFinEquiv.symm
  let J := Bᵀ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) - (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ A
  let M := g⁻¹ • J.submatrix e e
  have hq (X : Fin m → Fin n → ℂ) :
      star (flatten X) ⬝ᵥ M.mulVec (flatten X) = g⁻¹ *
        (((Matrix.of X) * B * (Matrix.of X)ᴴ).trace - ((Matrix.of X)ᴴ * A * Matrix.of X).trace) := by
    change (star (Matrix.of X).vec ∘ e) ⬝ᵥ ((g⁻¹ • J.submatrix e e) *ᵥ ((Matrix.of X).vec ∘ e)) = _
    rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.submatrix_mulVec_equiv]
    simp only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,comp_equiv_dotProduct_comp_equiv,
      smul_eq_mul]
    rw [← vec_trace A B (Matrix.of X)]
  have hm (v : Fin (n*m) → ℂ) (hv : v ≠ 0) : 0 < (star v ⬝ᵥ M.mulVec v).re := by
    obtain ⟨X,rfl⟩ := flatten.surjective v
    rw [hq]
    rw [← one_div]; apply hp (Matrix.of X); intro h
    apply hv
    change (Matrix.of X).vec ∘ e = 0
    rw [h,Matrix.vec_zero]; rfl
  have hn : M.det ≠ 0 := by
    intro hd
    obtain ⟨v,hv,h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    simpa [h0] using hm v hv
  have hs : J = (-kd A Bᵀ).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext ⟨i,j⟩ ⟨k,l⟩; change B k i * (1 : Matrix (Fin m) (Fin m) ℂ) j l - (1 : Matrix (Fin n) (Fin n) ℂ) i k * A j l = -(A j l * (1 : Matrix (Fin n) (Fin n) ℂ) i k - (1 : Matrix (Fin m) (Fin m) ℂ) j l * B k i); ring
  have hd : M.det = (-g⁻¹)^(n*m) * (kronDiff A B).det := by
    simp only [M,Matrix.det_smul, Matrix.det_submatrix_equiv_self, hs, Matrix.det_neg,
      Fintype.card_fin,Fintype.card_prod,kd_det_transpose]
    change _ = _ * (kd A B).det
    rw [mul_comm m n, ← mul_assoc, ← mul_pow]; ring
  refine ⟨fun hz => hn (by simp [hd,hz]),?_⟩
  calc
    _ = ∫ X : Fin m → Fin n → ℂ, Complex.exp (-(star (flatten X) ⬝ᵥ M.mulVec (flatten X))) := by
      apply integral_congr_ae; filter_upwards with X; rw [hq]; simp
    _ = _ := flatten_preserves.integral_comp' (fun v => Complex.exp (-(star v ⬝ᵥ M.mulVec v)))
    _ = _ := gauss M hm
    _ = _ := by rw [hd,Nat.mul_comm m n]; rw [div_eq_mul_inv, _root_.mul_inv_rev, ← inv_pow, inv_neg, inv_inv]; rw [show -(Real.pi : ℂ) * g = (Real.pi : ℂ) * (-g) by ring, mul_pow]; ring

end MO151344Glue

open MeasureTheory OMA.S_mo_151344 MO151344Glue MO151344Lemmas in
theorem OMA.solution : type_of% @OMA.S_mo_151344.main := by
  intro r N L inst hs _ Φ g _hg
  refine ⟨trace_split N L hs Φ, ?_⟩
  intro h
  have edge (e : linkedEdges L) := edgeIntegral (Φ e.1.1) (Φ e.1.2) g (h e)
    @integral_complex_gaussian_fin
  refine ⟨fun e => (edge e).1, ?_⟩
  have hc (e : linkedEdges L) : (sCoeff L e.1.1 e.1.2 : ℂ) = 1 := by
    obtain ⟨hlt,hl⟩ := (Finset.mem_filter.mp e.property).2
    simp [sCoeff,hlt,hl]
  simp_rw [hc, Complex.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod (fun (e : linkedEdges L) (X : EdgeMat N e.1) => Complex.exp (-(1 / g) * (((Matrix.of X) * Φ e.1.2 * (Matrix.of X)ᴴ).trace - ((Matrix.of X)ᴴ * Φ e.1.1 * Matrix.of X).trace)))]
  exact Finset.prod_congr rfl fun e _ => (edge e).2
