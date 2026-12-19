import OMAStatements.S_mo_298302
import Mathlib
-- Credit: @pankajarm

open scoped ENNReal NNReal InnerProductSpace

noncomputable def OMA.mo298302_S {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) (t : H →L[ℂ] H) : ℝ≥0∞ :=
  ∑' i, ((‖t (b i)‖₊ : ℝ≥0∞)) ^ 2

theorem OMA.mo298302_parseval {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun j => ‖⟪b j, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner x x
  have e : (fun i => ⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ) = fun i => ((‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    funext i
    rw [← inner_conj_symm (b i) x, RCLike.norm_conj, RCLike.mul_conj]
    push_cast; rfl
  rw [e, inner_self_eq_norm_sq_to_K] at h
  have h' : HasSum (fun i => ((‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast at h ⊢; exact h
  exact Complex.hasSum_ofReal.mp h'

theorem OMA.mo298302_parsevalE {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) (x : H) :
    ((‖x‖₊ : ℝ≥0∞)) ^ 2 = ∑' j, ((‖⟪b j, x⟫_ℂ‖₊ : ℝ≥0∞)) ^ 2 := by
  have h := OMA.mo298302_parseval b x
  have h2 : HasSum (fun j => ‖⟪b j, x⟫_ℂ‖₊ ^ 2) (‖x‖₊ ^ 2) := by
    rw [← NNReal.hasSum_coe]; push_cast; exact h
  have h3 := ENNReal.hasSum_coe.mpr h2
  push_cast at h3
  exact h3.tsum_eq.symm

theorem OMA.mo298302_isHS_iff {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) (t : H →L[ℂ] H) :
    OMA.S_mo_298302.IsHS b t ↔ OMA.mo298302_S b t ≠ ⊤ := by
  unfold OMA.S_mo_298302.IsHS OMA.mo298302_S
  have e : (fun i => ((‖t (b i)‖₊ : ℝ≥0∞)) ^ 2) = fun i => (((‖t (b i)‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)) := by
    funext i; push_cast; rfl
  rw [e, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  push_cast; rfl

theorem OMA.mo298302_star {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) (t : H →L[ℂ] H) :
    OMA.mo298302_S b (star t) = OMA.mo298302_S b t := by
  unfold OMA.mo298302_S
  simp_rw [OMA.mo298302_parsevalE b]
  rw [ENNReal.tsum_comm]
  congr 1; funext i; congr 1; funext j
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  congr 2
  exact NNReal.eq (norm_inner_symm _ _)

theorem OMA.mo298302_left {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) (c t : H →L[ℂ] H) :
    OMA.mo298302_S b (c * t) ≤ ((‖c‖₊ : ℝ≥0∞)) ^ 2 * OMA.mo298302_S b t := by
  unfold OMA.mo298302_S
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← mul_pow]
  gcongr
  rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
  exact c.le_opNNNorm (t (b i))

theorem OMA.mo298302_right {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) (c t : H →L[ℂ] H) :
    OMA.mo298302_S b (t * c) ≤ ((‖c‖₊ : ℝ≥0∞)) ^ 2 * OMA.mo298302_S b t := by
  rw [← OMA.mo298302_star b (t * c), star_mul, ← OMA.mo298302_star b t]
  have := OMA.mo298302_left b (star c) (star t)
  rwa [nnnorm_star] at this

theorem OMA.solution : type_of% @OMA.S_mo_298302.main := by
  intro ι H _ _ _ b a
  constructor
  · intro t ht
    rw [OMA.mo298302_isHS_iff] at ht ⊢
    have h1 := OMA.mo298302_left b (a : H →L[ℂ] H) (t * ((a⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H))
    have h2 := OMA.mo298302_right b ((a⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) t
    rw [← mul_assoc] at h1
    refine ne_top_of_le_ne_top ?_ h1
    exact ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) ht) h2)
  · intro hcomm
    -- rank-one operators
    let r : H → H → (H →L[ℂ] H) := fun y z => (innerSL ℂ y).smulRight z
    have hr : ∀ y z, OMA.S_mo_298302.IsHS b (r y z) := by
      intro y z
      unfold OMA.S_mo_298302.IsHS
      have hp := (OMA.mo298302_parseval b y).summable
      have : (fun i => ‖r y z (b i)‖ ^ 2) = fun i => ‖z‖ ^ 2 * ‖⟪b i, y⟫_ℂ‖ ^ 2 := by
        funext i
        simp only [r, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul]
        rw [norm_inner_symm]; ring
      rw [this]; exact hp.mul_left _
    have key : ∀ x y z : H, ⟪y, x⟫_ℂ • (a : H →L[ℂ] H) z = ⟪y, (a : H →L[ℂ] H) x⟫_ℂ • z := by
      intro x y z
      have := congrArg (fun T : H →L[ℂ] H => T x) (hcomm (r y z) (hr y z))
      simpa [r] using this
    by_cases hH : Subsingleton H
    · exact ⟨0, Subsingleton.elim _ _⟩
    · rw [not_subsingleton_iff_nontrivial] at hH
      obtain ⟨z, hz⟩ := exists_ne (0 : H)
      have hzz : (⟪z, z⟫_ℂ) ≠ 0 := inner_self_ne_zero.mpr hz
      set c : ℂ := ⟪z, (a : H →L[ℂ] H) z⟫_ℂ / ⟪z, z⟫_ℂ with hc
      have haz : (a : H →L[ℂ] H) z = c • z := by
        have := key z z z
        rw [hc, div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hzz, one_smul]
      refine ⟨c, ?_⟩
      ext x
      change (a : H →L[ℂ] H) x = c • x
      have hall : ∀ y, ⟪y, (a : H →L[ℂ] H) x - c • x⟫_ℂ = 0 := by
        intro y
        have := key x y z
        rw [haz, smul_smul] at this
        have h2 : (⟪y, x⟫_ℂ * c - ⟪y, (a : H →L[ℂ] H) x⟫_ℂ) • z = 0 := by
          rw [sub_smul, this, sub_self]
        rcases smul_eq_zero.mp h2 with h | h
        · rw [inner_sub_right, inner_smul_right]
          linear_combination -h
        · exact absurd h hz
      exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall _))
