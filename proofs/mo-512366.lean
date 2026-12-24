import OMAStatements.S_mo_512366
import Mathlib

open Complex Matrix OMA.S_mo_512366

private lemma bDerivIter_cpow (j : ℕ) (z : ℂ) {x : ℝ} (hx : 0 < x) :
    bDerivIter j (fun t : ℝ => (t : ℂ) ^ z) x = z ^ j * (x : ℂ) ^ z := by
  induction j generalizing x with
  | zero => simp [bDerivIter]
  | succ j ih =>
    unfold bDerivIter
    have hev : bDerivIter j (fun t : ℝ => (t : ℂ) ^ z) =ᶠ[nhds x]
        fun t : ℝ => z ^ j * (t : ℂ) ^ z := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact ih ht
    have hpow : HasDerivAt (fun t : ℝ => (t : ℂ) ^ z) (z * (x : ℂ) ^ (z - 1)) x := by
      have h1 : (fun t : ℝ => (t : ℂ) ^ z) =ᶠ[nhds x]
          fun t : ℝ => Complex.exp (z * (Real.log t : ℂ)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
            ← Complex.ofReal_log ht.le, mul_comm]
      have hlog : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((x⁻¹ : ℝ) : ℂ) x := by
        have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (Real.hasDerivAt_log hx.ne')
        simpa [Function.comp_def] using h
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp (z * (Real.log t : ℂ)))
          (Complex.exp (z * (Real.log x : ℂ)) * (z * ((x⁻¹ : ℝ) : ℂ))) x :=
        (hlog.const_mul z).cexp
      have hder := h1.hasDerivAt_iff.mpr hexp
      refine hder.congr_deriv ?_
      have hsub : Complex.exp ((Real.log x : ℂ) * (z - 1)) =
          Complex.exp (z * (Real.log x : ℂ)) * ((x⁻¹ : ℝ) : ℂ) := by
        rw [mul_sub, mul_one, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg,
            Complex.ofReal_log hx.le, Complex.exp_log (Complex.ofReal_ne_zero.mpr hx.ne'),
            mul_comm (Complex.log (x : ℂ)) z, Complex.ofReal_inv]
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
          ← Complex.ofReal_log hx.le, hsub]; ring
    have hd := (hev.hasDerivAt_iff.mpr (hpow.const_mul (z ^ j))).deriv
    rw [hd]
    have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hmul : (x : ℂ) * (x : ℂ) ^ (z - 1) = (x : ℂ) ^ z := by
      have h1 := (Complex.cpow_add (1 : ℂ) (z - 1) hxne).symm
      rw [Complex.cpow_one] at h1
      rw [h1]; congr 1; ring
    calc (x : ℂ) * (z ^ j * (z * (x : ℂ) ^ (z - 1)))
        = z ^ (j + 1) * ((x : ℂ) * (x : ℂ) ^ (z - 1)) := by ring
      _ = z ^ (j + 1) * (x : ℂ) ^ z := by rw [hmul]

private lemma matrix_mulVec_bound {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) :
    ‖M.mulVec v‖ ≤ (∑ i : Fin N, ∑ j : Fin N, ‖M i j‖) * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _)
    (norm_nonneg v))).mpr fun i => ?_
  calc ‖(M.mulVec v) i‖ = ‖∑ j : Fin N, M i j * v j‖ := rfl
    _ ≤ ∑ j : Fin N, ‖M i j * v j‖ := norm_sum_le _ _
    _ = ∑ j : Fin N, ‖M i j‖ * ‖v j‖ := Finset.sum_congr rfl fun j _ => norm_mul _ _
    _ ≤ ∑ j : Fin N, ‖M i j‖ * ‖v‖ :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)
    _ = (∑ j : Fin N, ‖M i j‖) * ‖v‖ := by rw [← Finset.sum_mul]
    _ ≤ (∑ i' : Fin N, ∑ j : Fin N, ‖M i' j‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i))
          (norm_nonneg v)

private noncomputable def matNorm {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ‖M i j‖

private lemma matNorm_nonneg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ matNorm M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

private lemma high_freq_elliptic {N k : ℕ} (A : Fin (k + 1) → Matrix (Fin N) (Fin N) ℂ)
    (α : ℝ) (hdet : (A (Fin.last k)).det ≠ 0) :
    ∃ R c : ℝ, 0 < R ∧ 0 < c ∧
      ∀ lam : ℝ, R ≤ |lam| →
        (indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).det ≠ 0 ∧
        ∀ v : Fin N → ℂ,
          c * (1 + |lam|) ^ k * ‖v‖ ≤
            ‖(indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).mulVec v‖ := by
  let Ak := A (Fin.last k)
  let B := Ak⁻¹
  have hBAk : B * Ak = 1 := Matrix.nonsing_inv_mul Ak (isUnit_iff_ne_zero.mpr hdet)
  set c0 : ℝ := 1 / (matNorm B + 1)
  have hc0_pos : 0 < c0 := by dsimp only [c0]; have := matNorm_nonneg B; positivity
  have hAk_low : ∀ v : Fin N → ℂ, c0 * ‖v‖ ≤ ‖Ak.mulVec v‖ := by
    intro v
    have h1 : ‖v‖ = ‖B.mulVec (Ak.mulVec v)‖ := by
      rw [Matrix.mulVec_mulVec, hBAk, Matrix.one_mulVec]
    have h2 : ‖B.mulVec (Ak.mulVec v)‖ ≤ (matNorm B + 1) * ‖Ak.mulVec v‖ := by
      calc ‖B.mulVec (Ak.mulVec v)‖ ≤ matNorm B * ‖Ak.mulVec v‖ := matrix_mulVec_bound B _
        _ ≤ (matNorm B + 1) * ‖Ak.mulVec v‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    rw [h1]
    have hbp : 0 < matNorm B + 1 := by linarith [matNorm_nonneg B]
    dsimp only [c0]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hbp]
    linarith
  set S : ℝ := ∑ j : Fin k, matNorm (A j.castSucc)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ => matNorm_nonneg _
  set R : ℝ := max (max 1 (2 * |α|)) (2 * S / c0 + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  set c : ℝ := (c0 / 2) * ((1 / 2 : ℝ) ^ k)
  have hc_pos : 0 < c := by positivity
  refine ⟨R, c, hR_pos, hc_pos, ?_⟩
  intro lam hlam
  set z : ℂ := Complex.I * (lam : ℂ) + (α : ℂ)
  have hlam1 : 1 ≤ |lam| := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlam
  have hlamα : 2 * |α| ≤ |lam| := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlam
  have hlamS : 2 * S / c0 + 1 ≤ |lam| := le_trans (le_max_right _ _) hlam
  have hz_ge_lam : |lam| ≤ ‖z‖ := by
    have : z.im = lam := by simp [z]
    calc |lam| = |z.im| := by rw [this]
      _ ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hz_ge1 : 1 ≤ ‖z‖ := le_trans hlam1 hz_ge_lam
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos hz_ge1)
  have hz_half : (1 / 2 : ℝ) * (1 + |lam|) ≤ ‖z‖ := by linarith
  have hlow_term : ∀ v : Fin N → ℂ,
      (c0 / 2) * ‖z‖ ^ k * ‖v‖ ≤ ‖(indicial k A z).mulVec v‖ := by
    intro v
    have hsplit : indicial k A z =
        (z ^ k) • Ak + ∑ j : Fin k, (z ^ j.val) • A j.castSucc := by
      unfold indicial
      rw [Fin.sum_univ_castSucc]
      simp [add_comm, Ak]
    have htop : c0 * ‖z‖ ^ k * ‖v‖ ≤ ‖((z ^ k) • Ak).mulVec v‖ := by
      rw [Matrix.smul_mulVec, norm_smul, norm_pow]
      calc c0 * ‖z‖ ^ k * ‖v‖ = ‖z‖ ^ k * (c0 * ‖v‖) := by ring
        _ ≤ ‖z‖ ^ k * ‖Ak.mulVec v‖ := mul_le_mul_of_nonneg_left (hAk_low v) (by positivity)
    have htail : ‖(∑ j : Fin k, (z ^ j.val) • A j.castSucc).mulVec v‖ ≤
        (c0 / 2) * ‖z‖ ^ k * ‖v‖ := by
      rw [Matrix.sum_mulVec]
      calc ‖∑ j : Fin k, ((z ^ j.val) • A j.castSucc).mulVec v‖
          ≤ ∑ j : Fin k, ‖((z ^ j.val) • A j.castSucc).mulVec v‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin k, (‖z‖ ^ k / ‖z‖) * matNorm (A j.castSucc) * ‖v‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [Matrix.smul_mulVec, norm_smul, norm_pow]
            have hpow : ‖z‖ ^ j.val ≤ ‖z‖ ^ k / ‖z‖ := by
              rw [le_div_iff₀ (lt_of_lt_of_le one_pos hz_ge1), ← pow_succ]
              exact pow_le_pow_right₀ hz_ge1 j.isLt
            calc ‖z‖ ^ j.val * ‖(A j.castSucc).mulVec v‖
                ≤ ‖z‖ ^ j.val * (matNorm (A j.castSucc) * ‖v‖) :=
                    mul_le_mul_of_nonneg_left (matrix_mulVec_bound _ _) (by positivity)
              _ ≤ (‖z‖ ^ k / ‖z‖) * (matNorm (A j.castSucc) * ‖v‖) :=
                    mul_le_mul_of_nonneg_right hpow (mul_nonneg (matNorm_nonneg _) (norm_nonneg _))
              _ = (‖z‖ ^ k / ‖z‖) * matNorm (A j.castSucc) * ‖v‖ := by ring
        _ = (S / ‖z‖) * ‖z‖ ^ k * ‖v‖ := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
        _ ≤ (c0 / 2) * ‖z‖ ^ k * ‖v‖ := by
            have hSc : S / ‖z‖ ≤ c0 / 2 := by
              rw [div_le_div_iff₀ (lt_of_lt_of_le one_pos hz_ge1) two_pos]
              have : 2 * S / c0 ≤ |lam| := by linarith
              have := (div_le_iff₀ hc0_pos).mp this
              nlinarith
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hSc (by positivity)) (norm_nonneg v)
    have htri := norm_sub_norm_le (((z ^ k) • Ak).mulVec v)
      (-((∑ j : Fin k, (z ^ j.val) • A j.castSucc).mulVec v))
    rw [sub_neg_eq_add, norm_neg, ← Matrix.add_mulVec, ← hsplit] at htri
    linarith
  have hbound : ∀ v : Fin N → ℂ, c * (1 + |lam|) ^ k * ‖v‖ ≤ ‖(indicial k A z).mulVec v‖ := by
    intro v
    have hpk : ((1 / 2 : ℝ) ^ k) * (1 + |lam|) ^ k ≤ ‖z‖ ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hz_half k
    calc c * (1 + |lam|) ^ k * ‖v‖
        = (c0 / 2) * (((1 / 2 : ℝ) ^ k) * (1 + |lam|) ^ k) * ‖v‖ := by dsimp only [c]; ring
      _ ≤ (c0 / 2) * ‖z‖ ^ k * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpk (by positivity)) (norm_nonneg v)
      _ ≤ ‖(indicial k A z).mulVec v‖ := hlow_term v
  have hdet_ne : (indicial k A z).det ≠ 0 := by
    intro hd0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
    have := hbound v
    rw [hv0, norm_zero] at this
    have hpos : 0 < c * (1 + |lam|) ^ k * ‖v‖ := by
      have : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      positivity
    linarith
  exact ⟨hdet_ne, hbound⟩

theorem OMA.solution : type_of% @OMA.S_mo_512366.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Indicial action on Mellin powers x^z v
    intro N k A z v x hx
    ext r
    unfold bOp indicial
    have hx_cancel : (x : ℂ) ^ (-z) * (x : ℂ) ^ z = 1 := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), neg_add_cancel, Complex.cpow_zero]
    change (x : ℂ) ^ (-z) * (∑ j : Fin (k + 1), (A j).mulVec
      (fun s => bDerivIter j.val (fun t : ℝ => (t : ℂ) ^ z * v s) x)) r = _
    rw [Finset.sum_apply, Finset.mul_sum]
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have hts : bDerivIter j.val (fun t : ℝ => (t : ℂ) ^ z * v s) x =
        z ^ j.val * (x : ℂ) ^ z * v s := by
      have hscale : ∀ (m : ℕ) (f : ℝ → ℂ) (a : ℂ) (y : ℝ),
          bDerivIter m (fun t => f t * a) y = bDerivIter m f y * a := by
        intro m f a
        induction m with
        | zero => intro y; rfl
        | succ m ih =>
          intro y; unfold bDerivIter
          have hfun : bDerivIter m (fun t => f t * a) = fun t => bDerivIter m f t * a := funext ih
          rw [hfun, deriv_mul_const_field]; ring
      rw [hscale, bDerivIter_cpow j.val z hx]
    rw [hts]
    calc (x : ℂ) ^ (-z) * (A j r s * (z ^ j.val * (x : ℂ) ^ z * v s))
        = ((x : ℂ) ^ (-z) * (x : ℂ) ^ z) * (z ^ j.val * A j r s * v s) := by ring
      _ = z ^ j.val * A j r s * v s := by rw [hx_cancel, one_mul]
  · -- (2) Weight shift relation
    intro N k A α
    refine ⟨fun lam => ?_, ?_⟩
    · congr 1
      calc Complex.I * (lam : ℂ) + (α : ℂ)
          = Complex.I * (lam : ℂ) - Complex.I * Complex.I * (α : ℂ) := by
              rw [Complex.I_mul_I]; ring
        _ = Complex.I * ((lam : ℂ) - Complex.I * (α : ℂ)) := by ring
    · constructor
      · intro h μ hμ hα
        have heq : Complex.I * (μ.re : ℂ) + (α : ℂ) = Complex.I * μ := by
          apply Complex.ext <;> simp [hα]
        have := h μ.re
        rw [heq] at this
        exact this hμ
      · intro h lam hd
        let μ : ℂ := (lam : ℂ) - Complex.I * (α : ℂ)
        have heq : Complex.I * μ = Complex.I * (lam : ℂ) + (α : ℂ) := by
          dsimp only [μ]
          calc Complex.I * ((lam : ℂ) - Complex.I * (α : ℂ))
              = Complex.I * (lam : ℂ) - Complex.I * Complex.I * (α : ℂ) := by ring
            _ = Complex.I * (lam : ℂ) + (α : ℂ) := by rw [Complex.I_mul_I]; ring
        have hmem : μ ∈ specB k A := by unfold specB; simpa [heq] using hd
        have him : μ.im = -α := by simp [μ]
        exact h μ hmem (by linarith)
  · -- (3) High-frequency ellipticity and finiteness of line spectrum
    intro N k A α hdet
    obtain ⟨R, c, hR, hc, hbd⟩ := high_freq_elliptic A α hdet
    refine ⟨⟨R, c, hR, hc, hbd⟩, ?_⟩
    let Mpoly : Matrix (Fin N) (Fin N) (Polynomial ℂ) :=
      ∑ j : Fin (k + 1),
        ((Polynomial.C Complex.I * Polynomial.X + Polynomial.C (α : ℂ)) ^ j.val) •
          (A j).map Polynomial.C
    let p : Polynomial ℂ := Mpoly.det
    have heval : ∀ z : ℂ, p.eval z = (indicial k A (Complex.I * z + (α : ℂ))).det := by
      intro z
      dsimp only [p]
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      simp [Mpoly, indicial, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply]
    have hp_ne : p ≠ 0 := by
      intro hp0
      have := (hbd R (by rw [abs_of_pos hR])).1
      rw [← heval (R : ℂ), hp0, Polynomial.eval_zero] at this
      exact this rfl
    have hsub : {lam : ℝ | (indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).det = 0} ⊆
        (fun z : ℂ => z.re) '' (p.roots.toFinset : Set ℂ) := by
      intro lam hlam
      refine ⟨(lam : ℂ), ?_, by simp⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne,
        Polynomial.IsRoot.def, heval]
      exact hlam
    exact ((p.roots.toFinset.finite_toSet).image _).subset hsub
  · -- (4) Uniform two-sided symbol equivalence
    intro N k A α hdet hspec
    have hne : ∀ lam : ℝ, (indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).det ≠ 0 := by
      intro lam hd
      let μ : ℂ := (lam : ℂ) - Complex.I * (α : ℂ)
      have heq : Complex.I * μ = Complex.I * (lam : ℂ) + (α : ℂ) := by
        dsimp only [μ]
        calc Complex.I * ((lam : ℂ) - Complex.I * (α : ℂ))
            = Complex.I * (lam : ℂ) - Complex.I * Complex.I * (α : ℂ) := by ring
          _ = Complex.I * (lam : ℂ) + (α : ℂ) := by rw [Complex.I_mul_I]; ring
      have hmem : μ ∈ specB k A := by unfold specB; simpa [heq] using hd
      exact hspec μ hmem (by simp [μ])
    -- Upper bound (holds for all N, k, lam, v)
    set C : ℝ := (∑ j : Fin (k + 1), matNorm (A j) * (1 + |α|) ^ j.val) + 1
    have hC_pos : 0 < C := by
      have : 0 ≤ ∑ j : Fin (k + 1), matNorm (A j) * (1 + |α|) ^ j.val :=
        Finset.sum_nonneg fun j _ => mul_nonneg (matNorm_nonneg _) (by positivity)
      linarith
    have hup : ∀ (lam : ℝ) (v : Fin N → ℂ),
        ‖(indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).mulVec v‖ ≤
          C * (1 + |lam|) ^ k * ‖v‖ := by
      intro lam v
      set z : ℂ := Complex.I * (lam : ℂ) + (α : ℂ)
      have hz_le : ‖z‖ ≤ (1 + |α|) * (1 + |lam|) := by
        calc ‖Complex.I * (lam : ℂ) + (α : ℂ)‖
            ≤ ‖Complex.I * (lam : ℂ)‖ + ‖(α : ℂ)‖ := norm_add_le _ _
          _ = |lam| + |α| := by simp [Complex.norm_real]
          _ ≤ (1 + |α|) * (1 + |lam|) := by nlinarith [abs_nonneg lam, abs_nonneg α]
      unfold indicial
      rw [Matrix.sum_mulVec]
      calc ‖∑ j : Fin (k + 1), ((z ^ j.val) • A j).mulVec v‖
          ≤ ∑ j : Fin (k + 1), ‖((z ^ j.val) • A j).mulVec v‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin (k + 1), (1 + |α|) ^ j.val * matNorm (A j) * (1 + |lam|) ^ k * ‖v‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [Matrix.smul_mulVec, norm_smul, norm_pow]
            have hzj : ‖z‖ ^ j.val ≤ (1 + |α|) ^ j.val * (1 + |lam|) ^ k := by
              calc ‖z‖ ^ j.val ≤ ((1 + |α|) * (1 + |lam|)) ^ j.val :=
                    pow_le_pow_left₀ (norm_nonneg z) hz_le _
                _ = (1 + |α|) ^ j.val * (1 + |lam|) ^ j.val := mul_pow _ _ _
                _ ≤ (1 + |α|) ^ j.val * (1 + |lam|) ^ k :=
                    mul_le_mul_of_nonneg_left
                      (pow_le_pow_right₀ (by linarith [abs_nonneg lam]) (Nat.lt_succ_iff.mp j.isLt))
                      (by positivity)
            calc ‖z‖ ^ j.val * ‖(A j).mulVec v‖
                ≤ ‖z‖ ^ j.val * (matNorm (A j) * ‖v‖) :=
                    mul_le_mul_of_nonneg_left (matrix_mulVec_bound _ _) (by positivity)
              _ ≤ ((1 + |α|) ^ j.val * (1 + |lam|) ^ k) * (matNorm (A j) * ‖v‖) :=
                    mul_le_mul_of_nonneg_right hzj (mul_nonneg (matNorm_nonneg _) (norm_nonneg _))
              _ = (1 + |α|) ^ j.val * matNorm (A j) * (1 + |lam|) ^ k * ‖v‖ := by ring
        _ = (∑ j : Fin (k + 1), matNorm (A j) * (1 + |α|) ^ j.val) * (1 + |lam|) ^ k * ‖v‖ := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
            congr 2; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ C * (1 + |lam|) ^ k * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (by positivity))
              (norm_nonneg v)
    by_cases hN : N = 0
    · subst hN
      refine ⟨1, C, one_pos, hC_pos, fun lam v => ?_⟩
      have hv : ‖v‖ = 0 := by rw [Subsingleton.elim v 0, norm_zero]
      have hlhs : ‖(indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).mulVec v‖ = 0 := by
        rw [Subsingleton.elim ((indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).mulVec v) 0, norm_zero]
      rw [hv, hlhs]; simp
    · obtain ⟨R, c_hi, hR, hc_hi, hbd_hi⟩ := high_freq_elliptic A α hdet
      let K : Set (ℝ × (Fin N → ℂ)) := Set.Icc (-R) R ×ˢ Metric.sphere (0 : Fin N → ℂ) 1
      have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_sphere 0 1)
      have hK_ne : K.Nonempty := by
        refine ⟨(0, Pi.single ⟨0, Nat.pos_of_ne_zero hN⟩ 1), ⟨⟨by linarith, by linarith⟩, ?_⟩⟩
        rw [Metric.mem_sphere, dist_zero_right]
        rw [Pi.norm_def]
        have hsup : Finset.univ.sup (fun b : Fin N => ‖(Pi.single ⟨0, Nat.pos_of_ne_zero hN⟩ (1 : ℂ) : Fin N → ℂ) b‖₊) = 1 :=
          le_antisymm
            (Finset.sup_le fun b _ => by
              by_cases hb : b = ⟨0, Nat.pos_of_ne_zero hN⟩ <;> simp [hb])
            (le_trans (by simp)
              (Finset.le_sup (f := fun b : Fin N => ‖(Pi.single ⟨0, Nat.pos_of_ne_zero hN⟩ (1 : ℂ) : Fin N → ℂ) b‖₊)
                (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hN⟩)))
        exact_mod_cast hsup
      let g : ℝ × (Fin N → ℂ) → ℝ := fun q =>
        ‖(indicial k A (Complex.I * (q.1 : ℂ) + (α : ℂ))).mulVec q.2‖
      have hg_cont : Continuous g := by
        refine Continuous.norm ?_
        refine continuous_pi fun i => ?_
        have heq : (fun q : ℝ × (Fin N → ℂ) =>
            ((indicial k A (Complex.I * (q.1 : ℂ) + (α : ℂ))).mulVec q.2) i) =
            fun q : ℝ × (Fin N → ℂ) =>
              ∑ j : Fin (k + 1), ((Complex.I * (q.1 : ℂ) + (α : ℂ)) ^ j.val) *
                ∑ s : Fin N, A j i s * q.2 s := by
          ext q
          simp only [indicial, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
            smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          rw [Finset.sum_comm]
        rw [heq]
        exact continuous_finsetSum _ fun j _ =>
          (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add
            continuous_const).pow j.val).mul
            (continuous_finsetSum _ fun s _ =>
              continuous_const.mul ((continuous_apply s).comp continuous_snd))
      obtain ⟨q0, hq0_mem, hq0_min⟩ := hK_comp.exists_isMinOn hK_ne hg_cont.continuousOn
      have hg_pos : 0 < g q0 := by
        refine norm_pos_iff.mpr fun h0 => ?_
        have hdet_q := hne q0.1
        have hq0_ne : q0.2 ≠ 0 := by
          intro hz
          have := hq0_mem.2
          rw [Metric.mem_sphere, dist_zero_right, hz, norm_zero] at this
          norm_num at this
        have : (indicial k A (Complex.I * (q0.1 : ℂ) + (α : ℂ))).det = 0 :=
          Matrix.exists_mulVec_eq_zero_iff.mp ⟨q0.2, hq0_ne, h0⟩
        exact hdet_q this
      set c_lo : ℝ := g q0 / (1 + R) ^ k
      have hc_lo_pos : 0 < c_lo := by positivity
      set c : ℝ := min c_hi c_lo
      refine ⟨c, C, lt_min hc_hi hc_lo_pos, hC_pos, fun lam v => ⟨?_, hup lam v⟩⟩
      by_cases hbig : R ≤ |lam|
      · calc c * (1 + |lam|) ^ k * ‖v‖
            ≤ c_hi * (1 + |lam|) ^ k * ‖v‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (norm_nonneg v)
          _ ≤ _ := (hbd_hi lam hbig).2 v
      · push Not at hbig
        by_cases hv0 : v = 0
        · rw [hv0]; simp
        · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          let u : Fin N → ℂ := ((‖v‖⁻¹ : ℝ) : ℂ) • v
          have hu_mem : (lam, u) ∈ K := by
            refine ⟨abs_le.mp hbig.le, ?_⟩
            rw [Metric.mem_sphere, dist_zero_right]
            dsimp only [u]
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
                inv_mul_cancel₀ hv_pos.ne']
          have hmin : g q0 ≤ g (lam, u) := hq0_min hu_mem
          have hgu : g (lam, u) = ‖v‖⁻¹ * ‖(indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).mulVec v‖ := by
            dsimp only [g, u]
            rw [Matrix.mulVec_smul, norm_smul, Complex.norm_real,
                Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]
          have hmult : g q0 * ‖v‖ ≤ ‖(indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).mulVec v‖ := by
            rw [hgu] at hmin
            have hm := mul_le_mul_of_nonneg_right hmin hv_pos.le
            have hrw : ‖v‖⁻¹ * ‖(indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).mulVec v‖ * ‖v‖ =
                ‖(indicial k A (Complex.I * (lam : ℂ) + (α : ℂ))).mulVec v‖ := by
              field_simp [hv_pos.ne']
            linarith
          have hpk : (1 + |lam|) ^ k ≤ (1 + R) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith) k
          calc c * (1 + |lam|) ^ k * ‖v‖
              ≤ c_lo * (1 + |lam|) ^ k * ‖v‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) (norm_nonneg v)
            _ ≤ c_lo * (1 + R) ^ k * ‖v‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hpk hc_lo_pos.le) (norm_nonneg v)
            _ = g q0 * ‖v‖ := by dsimp only [c_lo]; field_simp [(by positivity : (0 : ℝ) < (1 + R) ^ k).ne']
            _ ≤ _ := by
                exact hmult
