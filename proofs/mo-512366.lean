import OMAStatements.S_mo_512366
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_512366

lemma bd (z c : ℂ) (j : ℕ) : ∀ x : ℝ, 0 < x →
    bDerivIter j (fun t : ℝ => (t : ℂ) ^ z * c) x = z ^ j * ((x : ℂ) ^ z * c) := by
  induction j with
  | zero => intro x hx; simp [bDerivIter]
  | succ j ih =>
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have h1 : bDerivIter j (fun t : ℝ => (t : ℂ) ^ z * c) =ᶠ[nhds x]
        fun t : ℝ => z ^ j * ((t : ℂ) ^ z * c) := by
      filter_upwards [lt_mem_nhds hx] with t ht using ih t ht
    have h2 : HasDerivAt (fun w : ℂ => w ^ z) (z * (x : ℂ) ^ (z - 1) * 1) (x : ℂ) :=
      (hasDerivAt_id (x : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.2 hx)
    have h3 := ((h2.comp_ofReal.mul_const c).const_mul (z ^ j)).deriv
    change (x : ℂ) * deriv (bDerivIter j (fun t : ℝ => (t : ℂ) ^ z * c)) x = _
    rw [h1.deriv_eq, h3, Complex.cpow_sub _ _ hx0, Complex.cpow_one]
    field_simp
    ring

/-- entry sum -/
noncomputable def S {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖

lemma S_nonneg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ S M := by
  unfold S; positivity

lemma S_bound {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) :
    ‖M.mulVec v‖ ≤ S M * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (S_nonneg M) (norm_nonneg v))).2 fun i => ?_
  calc ‖M.mulVec v i‖ ≤ ∑ j, ‖M i j * v j‖ := by
        change ‖∑ j, M i j * v j‖ ≤ _
        exact norm_sum_le _ _
    _ ≤ ∑ j, ‖M i j‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)
    _ = (∑ j, ‖M i j‖) * ‖v‖ := by rw [Finset.sum_mul]
    _ ≤ S M * ‖v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
        exact Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖)
          (fun i _ => by positivity) (Finset.mem_univ i)

lemma inv_bound {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (h : M.det ≠ 0) (v : Fin N → ℂ) :
    ‖v‖ ≤ S M⁻¹ * ‖M.mulVec v‖ := by
  have := S_bound M⁻¹ (M.mulVec v)
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h),
    Matrix.one_mulVec] at this

lemma det_ne {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (c : ℝ) (hc : 0 < c)
    (h : ∀ v, c * ‖v‖ ≤ ‖M.mulVec v‖) : M.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have := h v
  rw [hv0, norm_zero] at this
  have := mul_pos hc (norm_pos_iff.2 hv)
  linarith

lemma ind_mulVec {N : ℕ} (k : ℕ) (A : Fin (k + 1) → Matrix (Fin N) (Fin N) ℂ) (z : ℂ)
    (v : Fin N → ℂ) : (indicial k A z).mulVec v = ∑ j, z ^ j.val • (A j).mulVec v := by
  simp only [indicial, Matrix.sum_mulVec, Matrix.smul_mulVec]

lemma norm_z (lam α : ℝ) : |lam| ≤ ‖Complex.I * (lam : ℂ) + (α : ℂ)‖ ∧
    ‖Complex.I * (lam : ℂ) + (α : ℂ)‖ ≤ (1 + |α|) * (1 + |lam|) := by
  constructor
  · simpa using Complex.abs_im_le_norm (Complex.I * (lam : ℂ) + (α : ℂ))
  · have := norm_add_le (Complex.I * (lam : ℂ)) (α : ℂ)
    simp at this
    nlinarith [abs_nonneg lam, abs_nonneg α, mul_nonneg (abs_nonneg lam) (abs_nonneg α)]

lemma upper {N : ℕ} (k : ℕ) (A : Fin (k + 1) → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (r : ℝ)
    (hr : 1 ≤ r) (hz : ‖z‖ ≤ r) (v : Fin N → ℂ) :
    ‖(indicial k A z).mulVec v‖ ≤ (∑ j, S (A j)) * r ^ k * ‖v‖ := by
  rw [ind_mulVec, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, norm_pow]
  have h1 : ‖z‖ ^ j.val ≤ r ^ k :=
    (pow_le_pow_left₀ (norm_nonneg z) hz _).trans (pow_le_pow_right₀ hr (by omega))
  calc _ ≤ r ^ k * (S (A j) * ‖v‖) :=
        mul_le_mul h1 (S_bound _ _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma lower {N : ℕ} (k : ℕ) (A : Fin (k + 1) → Matrix (Fin N) (Fin N) ℂ)
    (h : (A (Fin.last k)).det ≠ 0) : ∃ R c : ℝ, 1 ≤ R ∧ 0 < c ∧ ∀ z : ℂ, R ≤ ‖z‖ →
      ∀ v, c * ‖z‖ ^ k * ‖v‖ ≤ ‖(indicial k A z).mulVec v‖ := by
  set T := S (A (Fin.last k))⁻¹ + 1 with hT
  set M := ∑ j : Fin k, S (A j.castSucc) with hM
  have hT0 : 0 < T := by have := S_nonneg (A (Fin.last k))⁻¹; linarith
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => S_nonneg _
  refine ⟨2 * T * M + 1, 1 / (2 * T), by nlinarith [mul_nonneg hT0.le hM0], by positivity, ?_⟩
  intro z hz v
  have hz1 : 1 ≤ ‖z‖ := by nlinarith [mul_nonneg hT0.le hM0]
  have hv : ‖v‖ ≤ T * ‖(A (Fin.last k)).mulVec v‖ :=
    (inv_bound _ h v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hlow : ‖z‖ * ‖∑ j : Fin k, z ^ j.val • (A j.castSucc).mulVec v‖ ≤ M * ‖z‖ ^ k * ‖v‖ := by
    rw [hM, Finset.sum_mul, Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg z)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul, norm_pow]
    have h1 : ‖z‖ ^ (j.val + 1) ≤ ‖z‖ ^ k := pow_le_pow_right₀ hz1 (by omega)
    calc _ = ‖z‖ ^ (j.val + 1) * ‖(A j.castSucc).mulVec v‖ := by ring
      _ ≤ ‖z‖ ^ k * (S (A j.castSucc) * ‖v‖) :=
        mul_le_mul h1 (S_bound _ _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [ind_mulVec, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  set L := ∑ j : Fin k, z ^ j.val • (A j.castSucc).mulVec v
  have htri : ‖z‖ ^ k * ‖(A (Fin.last k)).mulVec v‖ - ‖L‖ ≤
      ‖L + z ^ k • (A (Fin.last k)).mulVec v‖ := by
    have := norm_sub_le (L + z ^ k • (A (Fin.last k)).mulVec v) L
    rw [add_sub_cancel_left, norm_smul, norm_pow] at this
    linarith
  have hP : 0 ≤ ‖z‖ ^ k * ‖v‖ := by positivity
  have hL : 2 * T * ‖L‖ ≤ ‖z‖ ^ k * ‖v‖ := by
    have h1 : ‖z‖ * (2 * T * ‖L‖) ≤ ‖z‖ * (‖z‖ ^ k * ‖v‖) := by
      calc _ = 2 * T * (‖z‖ * ‖L‖) := by ring
        _ ≤ 2 * T * (M * ‖z‖ ^ k * ‖v‖) := mul_le_mul_of_nonneg_left hlow (by positivity)
        _ = (2 * T * M) * (‖z‖ ^ k * ‖v‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hP
    exact le_of_mul_le_mul_left h1 (by linarith)
  have hA : ‖z‖ ^ k * ‖v‖ ≤ T * (‖z‖ ^ k * ‖(A (Fin.last k)).mulVec v‖) := by
    calc _ ≤ ‖z‖ ^ k * (T * ‖(A (Fin.last k)).mulVec v‖) :=
          mul_le_mul_of_nonneg_left hv (by positivity)
      _ = _ := by ring
  refine le_trans ?_ htri
  rw [mul_assoc, one_div, inv_mul_le_iff₀ (by positivity)]
  nlinarith

lemma line {N : ℕ} (k : ℕ) (A : Fin (k + 1) → Matrix (Fin N) (Fin N) ℂ) (α : ℝ)
    (h : (A (Fin.last k)).det ≠ 0) : ∃ R c : ℝ, 0 < R ∧ 0 < c ∧
        ∀ lam : ℝ, R ≤ |lam| →
          (indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).det ≠ 0 ∧
          ∀ v : Fin N → ℂ, c * (1 + |lam|) ^ k * ‖v‖ ≤
              ‖(indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).mulVec v‖ := by
  obtain ⟨R, c, hR, hc, H⟩ := lower k A h
  refine ⟨R, c / 2 ^ k, by linarith, by positivity, fun lam hl => ?_⟩
  have hz := (norm_z lam α).1
  have key : ∀ v : Fin N → ℂ, c / 2 ^ k * (1 + |lam|) ^ k * ‖v‖ ≤
      ‖(indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).mulVec v‖ := by
    intro v
    refine le_trans ?_ (H _ (hl.trans hz) v)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
    have : ((1 + |lam|) / 2) ^ k ≤ ‖Complex.I * (lam : ℂ) + (α : ℂ)‖ ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    calc _ = c * ((1 + |lam|) / 2) ^ k := by rw [div_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hc.le
  exact ⟨det_ne _ (c / 2 ^ k * (1 + |lam|) ^ k) (by positivity) key, key⟩

lemma fin_line {N : ℕ} (k : ℕ) (A : Fin (k + 1) → Matrix (Fin N) (Fin N) ℂ) (α : ℝ)
    (h : (A (Fin.last k)).det ≠ 0) :
    Set.Finite {lam : ℝ | (indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).det = 0} := by
  let Q : Matrix (Fin N) (Fin N) (Polynomial ℂ) :=
    ∑ j : Fin (k + 1), (Polynomial.X ^ j.val : Polynomial ℂ) • (A j).map Polynomial.C
  have hQ : ∀ z, Q.det.eval z = (indicial k A z).det := by
    intro z
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext a b
    simp [Q, indicial, Matrix.sum_apply, Polynomial.eval_finset_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  obtain ⟨R, c, hR, hc, H⟩ := line k A α h
  have hQ0 : Q.det ≠ 0 := by
    intro h0
    apply (H R (le_abs_self R)).1
    rw [← hQ, h0, Polynomial.eval_zero]
  have hf := Polynomial.finite_setOf_isRoot hQ0
  refine (hf.preimage (f := fun lam : ℝ => Complex.I * (lam : ℂ) + (α : ℂ)) ?_).subset ?_
  · intro a _ b _ hab
    simpa using hab
  · intro lam hl
    change Q.det.eval _ = 0
    rw [hQ]; exact hl

lemma cont {N : ℕ} (k : ℕ) (A : Fin (k + 1) → Matrix (Fin N) (Fin N) ℂ) (α : ℝ) :
    Continuous fun lam : ℝ => indicial k A (Complex.I * (lam : ℂ) + (α : ℂ)) := by
  unfold indicial
  fun_prop

end OMA_Helpers

open OMA.S_mo_512366 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_512366.main := by
  have shift : ∀ (lam α : ℝ), Complex.I * (lam : ℂ) + (α : ℂ) =
      Complex.I * ((lam : ℂ) - Complex.I * (α : ℂ)) := by
    intro lam α
    linear_combination (α : ℂ) * Complex.I_mul_I
  have spec : ∀ (N k : ℕ) (A : Fin (k + 1) → Matrix (Fin N) (Fin N) ℂ) (α : ℝ),
      (∀ lam : ℝ, (indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).det ≠ 0) ↔
        ∀ μ ∈ specB k A, α ≠ -μ.im := by
    intro N k A α
    constructor
    · intro H μ hμ hα
      apply H μ.re
      have : Complex.I * (μ.re : ℂ) + (α : ℂ) = Complex.I * μ := by
        apply Complex.ext <;> simp [hα]
      rw [this]; exact hμ
    · intro H lam h0
      refine H ((lam : ℂ) - Complex.I * (α : ℂ)) ?_ (by simp)
      rw [shift] at h0
      exact h0
  refine ⟨?_, fun N k A α => ⟨fun lam => by rw [shift], spec N k A α⟩,
    fun N k A α h => ⟨line k A α h, fin_line k A α h⟩, ?_⟩
  · intro N k A z v x hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have hxz : (x : ℂ) ^ (-z) * (x : ℂ) ^ z = 1 := by
      rw [← Complex.cpow_add _ _ hx0]; simp
    intro px
    have h1 : bOp k A (fun t s => px t * v s) x =
        (x : ℂ) ^ z • (indicial k A z).mulVec v := by
      rw [ind_mulVec, Finset.smul_sum]
      unfold bOp
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (fun r => bDerivIter j.val (fun t => px t * v r) x) =
          ((x : ℂ) ^ z * z ^ j.val) • v := by
        funext r
        rw [bd z (v r) j.val x hx]
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [this, Matrix.mulVec_smul, mul_smul]
    funext r
    rw [h1, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hxz, one_mul]
  · intro N k A α h hs
    have hdet := (spec N k A α).2 hs
    obtain ⟨R, c, hR, hc, H⟩ := line k A α h
    have hcont : Continuous fun lam : ℝ =>
        S (indicial k A (Complex.I * (lam : ℂ) + (α : ℂ)))⁻¹ := by
      have h1 : Continuous fun lam : ℝ =>
          (indicial k A (Complex.I * (lam : ℂ) + (α : ℂ)))⁻¹ := by
        simp only [Matrix.inv_def, Ring.inverse_eq_inv']
        exact ((cont k A α).matrix_det.inv₀ hdet).smul (cont k A α).matrix_adjugate
      unfold S
      exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (h1.matrix_elem i j).norm
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      hcont.continuousOn
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨by linarith, hR.le⟩)
    have hBR : 0 < (B + 1) * (1 + R) ^ k := by positivity
    have hs0 : 0 ≤ ∑ j, S (A j) := Finset.sum_nonneg fun j _ => S_nonneg _
    refine ⟨min c (1 / ((B + 1) * (1 + R) ^ k)), (∑ j, S (A j)) * (1 + |α|) ^ k + 1,
      lt_min hc (by positivity), by positivity, fun lam v => ⟨?_, ?_⟩⟩
    · rcases le_total R |lam| with hl | hl
      · refine le_trans ?_ ((H lam hl).2 v)
        gcongr
        exact min_le_left _ _
      · have h1 := (le_abs_self _).trans (hB lam (abs_le.1 hl))
        have h2 := inv_bound _ (hdet lam) v
        have h3 : ‖v‖ ≤ (B + 1) *
            ‖(indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).mulVec v‖ :=
          h2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
        calc _ ≤ 1 / ((B + 1) * (1 + R) ^ k) * (1 + R) ^ k * ‖v‖ := by
              gcongr
              exact min_le_right _ _
          _ = ‖v‖ / (B + 1) := by field_simp
          _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith
    · have h1 := upper k A _ ((1 + |α|) * (1 + |lam|))
        (by nlinarith [abs_nonneg lam, abs_nonneg α, mul_nonneg (abs_nonneg lam) (abs_nonneg α)])
        (norm_z lam α).2 v
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
      rw [mul_pow]
      have : 0 ≤ (1 + |lam|) ^ k := by positivity
      nlinarith
