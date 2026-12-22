import OMAStatements.S_mo_278166
import Mathlib

-- Credit: @dynamicwebpaige

open scoped ContDiff Classical
open OMA.S_mo_278166

namespace Mo278166Disproof

/-! ### Section 1: Coordinates and 2x2 linear algebra on Plane -/

private noncomputable def e0 : Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0
private noncomputable def e1 : Plane := EuclideanSpace.basisFun (Fin 2) ℝ 1

private noncomputable def mkP (x y : ℝ) : Plane := x • e0 + y • e1

private noncomputable def proj0 : Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private noncomputable def proj1 : Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (1 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

@[simp] private lemma proj0_apply (p : Plane) : proj0 p = p 0 := rfl
@[simp] private lemma proj1_apply (p : Plane) : proj1 p = p 1 := rfl

@[simp] private lemma e0_zero : e0 0 = 1 := by
  simp [e0, EuclideanSpace.basisFun_apply]

@[simp] private lemma e0_one : e0 1 = 0 := by
  simp [e0, EuclideanSpace.basisFun_apply]

@[simp] private lemma e1_zero : e1 0 = 0 := by
  simp [e1, EuclideanSpace.basisFun_apply]

@[simp] private lemma e1_one : e1 1 = 1 := by
  simp [e1, EuclideanSpace.basisFun_apply]

@[simp] private lemma mkP_zero (x y : ℝ) : mkP x y 0 = x := by
  simp [mkP]

@[simp] private lemma mkP_one (x y : ℝ) : mkP x y 1 = y := by
  simp [mkP]

private lemma plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma eq_mkP (p : Plane) : p = mkP (p 0) (p 1) :=
  plane_ext (by simp) (by simp)

private lemma inner_eq (v w : Plane) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_eq (v : Plane) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  ring

private lemma apply_eq_basis (M : Plane →L[ℝ] Plane) (v : Plane) :
    M v = v 0 • M e0 + v 1 • M e1 := by
  conv_lhs => rw [eq_mkP v]
  simp [mkP, map_add, map_smul]

private noncomputable def det2 (M : Plane →L[ℝ] Plane) : ℝ :=
  M e0 0 * M e1 1 - M e1 0 * M e0 1

private lemma det2_id : det2 (ContinuousLinearMap.id ℝ Plane) = 1 := by
  simp [det2]

private lemma det2_comp (M N : Plane →L[ℝ] Plane) : det2 (M.comp N) = det2 M * det2 N := by
  have h0 : (M.comp N) e0 = N e0 0 • M e0 + N e0 1 • M e1 := by
    change M (N e0) = _
    exact apply_eq_basis M (N e0)
  have h1 : (M.comp N) e1 = N e1 0 • M e0 + N e1 1 • M e1 := by
    change M (N e1) = _
    exact apply_eq_basis M (N e1)
  unfold det2
  rw [h0, h1]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private noncomputable def adj2 (M : Plane →L[ℝ] Plane) : Plane →L[ℝ] Plane :=
  (M e1 1 • proj0 - M e1 0 • proj1).smulRight e0 +
    ((-M e0 1) • proj0 + M e0 0 • proj1).smulRight e1

private lemma adj2_apply_zero (M : Plane →L[ℝ] Plane) (v : Plane) :
    adj2 M v 0 = M e1 1 * v 0 - M e1 0 * v 1 := by
  simp [adj2]

private lemma adj2_apply_one (M : Plane →L[ℝ] Plane) (v : Plane) :
    adj2 M v 1 = -M e0 1 * v 0 + M e0 0 * v 1 := by
  simp [adj2]

private lemma comp_adj2 (M : Plane →L[ℝ] Plane) :
    M.comp (adj2 M) = det2 M • ContinuousLinearMap.id ℝ Plane := by
  ext v i
  have hv : M (adj2 M v) = adj2 M v 0 • M e0 + adj2 M v 1 • M e1 := apply_eq_basis M (adj2 M v)
  change M (adj2 M v) i = _
  rw [hv]
  fin_cases i
  · simp [adj2_apply_zero, adj2_apply_one, det2]; ring
  · simp [adj2_apply_zero, adj2_apply_one, det2]; ring

private lemma adj2_comp (M : Plane →L[ℝ] Plane) :
    (adj2 M).comp M = det2 M • ContinuousLinearMap.id ℝ Plane := by
  ext v i
  have hv : M v = v 0 • M e0 + v 1 • M e1 := apply_eq_basis M v
  change adj2 M (M v) i = _
  fin_cases i
  · change adj2 M (M v) 0 = _
    rw [adj2_apply_zero, hv]
    simp [det2]; ring
  · change adj2 M (M v) 1 = _
    rw [adj2_apply_one, hv]
    simp [det2]; ring

private noncomputable def inv2 (M : Plane →L[ℝ] Plane) : Plane →L[ℝ] Plane :=
  (det2 M)⁻¹ • adj2 M

private lemma comp_inv2 {M : Plane →L[ℝ] Plane} (hM : det2 M ≠ 0) :
    M.comp (inv2 M) = ContinuousLinearMap.id ℝ Plane := by
  rw [inv2, ContinuousLinearMap.comp_smul, comp_adj2, smul_smul, inv_mul_cancel₀ hM, one_smul]

private lemma inv2_comp {M : Plane →L[ℝ] Plane} (hM : det2 M ≠ 0) :
    (inv2 M).comp M = ContinuousLinearMap.id ℝ Plane := by
  rw [inv2, ContinuousLinearMap.smul_comp, adj2_comp, smul_smul, inv_mul_cancel₀ hM, one_smul]

private lemma det2_ne_zero_of_pos {M : Plane →L[ℝ] Plane}
    (hpos : ∀ v : Plane, v ≠ 0 → 0 < inner ℝ (M v) (M v)) : det2 M ≠ 0 := by
  intro hdet
  have h1 : M (mkP (-M e1 0) (M e0 0)) = 0 := by
    rw [apply_eq_basis]
    apply plane_ext
    · simp; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one,
        PiLp.zero_apply]
      unfold det2 at hdet
      linarith
  have h2 : M (mkP (M e1 1) (-M e0 1)) = 0 := by
    rw [apply_eq_basis]
    apply plane_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one,
        PiLp.zero_apply]
      unfold det2 at hdet
      linarith
    · simp; ring
  have hv1 : mkP (-M e1 0) (M e0 0) = 0 := by
    by_contra hne
    have hp := hpos _ hne
    rw [h1, inner_zero_left] at hp
    exact lt_irrefl 0 hp
  have hv2 : mkP (M e1 1) (-M e0 1) = 0 := by
    by_contra hne
    have hp := hpos _ hne
    rw [h2, inner_zero_left] at hp
    exact lt_irrefl 0 hp
  have h00 : M e0 0 = 0 := by
    have := congrArg (fun p : Plane => p 1) hv1
    simpa using this
  have h01 : M e0 1 = 0 := by
    have := congrArg (fun p : Plane => p 1) hv2
    simpa using this
  have he0_ne : e0 ≠ 0 := by
    intro h
    have := congrArg (fun p : Plane => p 0) h
    simp at this
  have hp := hpos e0 he0_ne
  rw [inner_eq, h00, h01] at hp
  norm_num at hp

private lemma det2_sq_eq_one_of_orth {A : Plane →L[ℝ] Plane}
    (hA : ∀ v w : Plane, inner ℝ (A v) (A w) = inner ℝ v w) : det2 A ^ 2 = 1 := by
  have h00 : A e0 0 ^ 2 + A e0 1 ^ 2 = 1 := by
    have := hA e0 e0
    rw [inner_eq, inner_eq] at this
    simp at this
    nlinarith
  have h11 : A e1 0 ^ 2 + A e1 1 ^ 2 = 1 := by
    have := hA e1 e1
    rw [inner_eq, inner_eq] at this
    simp at this
    nlinarith
  have h01 : A e0 0 * A e1 0 + A e0 1 * A e1 1 = 0 := by
    have := hA e0 e1
    rw [inner_eq, inner_eq] at this
    simp at this
    exact this
  unfold det2
  nlinarith

private lemma orth_rotation_entries {A : Plane →L[ℝ] Plane}
    (hA : ∀ v w : Plane, inner ℝ (A v) (A w) = inner ℝ v w) (hdet : det2 A = 1) :
    A e1 1 = A e0 0 ∧ A e1 0 = -A e0 1 ∧ A e0 0 ^ 2 + A e0 1 ^ 2 = 1 := by
  have h00 : A e0 0 ^ 2 + A e0 1 ^ 2 = 1 := by
    have := hA e0 e0
    rw [inner_eq, inner_eq] at this
    simp at this
    nlinarith
  have h11 : A e1 0 ^ 2 + A e1 1 ^ 2 = 1 := by
    have := hA e1 e1
    rw [inner_eq, inner_eq] at this
    simp at this
    nlinarith
  unfold det2 at hdet
  have hsum : (A e1 1 - A e0 0) ^ 2 + (A e1 0 + A e0 1) ^ 2 = 0 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, h00⟩

private lemma continuous_det2 : Continuous det2 := by
  unfold det2
  have h00 : Continuous fun M : Plane →L[ℝ] Plane => M e0 0 :=
    proj0.continuous.comp (ContinuousLinearMap.apply ℝ Plane e0).continuous
  have h11 : Continuous fun M : Plane →L[ℝ] Plane => M e1 1 :=
    proj1.continuous.comp (ContinuousLinearMap.apply ℝ Plane e1).continuous
  have h10 : Continuous fun M : Plane →L[ℝ] Plane => M e1 0 :=
    proj0.continuous.comp (ContinuousLinearMap.apply ℝ Plane e1).continuous
  have h01 : Continuous fun M : Plane →L[ℝ] Plane => M e0 1 :=
    proj1.continuous.comp (ContinuousLinearMap.apply ℝ Plane e0).continuous
  exact (h00.mul h11).sub (h10.mul h01)

private lemma differentiableAt_det2_comp {M : Plane → Plane →L[ℝ] Plane} {z : Plane}
    (hM : DifferentiableAt ℝ M z) : DifferentiableAt ℝ (fun q => det2 (M q)) z := by
  unfold det2
  have h00 : DifferentiableAt ℝ (fun q => M q e0 0) z :=
    (proj0.comp (ContinuousLinearMap.apply ℝ Plane e0)).differentiableAt.comp z hM
  have h11 : DifferentiableAt ℝ (fun q => M q e1 1) z :=
    (proj1.comp (ContinuousLinearMap.apply ℝ Plane e1)).differentiableAt.comp z hM
  have h10 : DifferentiableAt ℝ (fun q => M q e1 0) z :=
    (proj0.comp (ContinuousLinearMap.apply ℝ Plane e1)).differentiableAt.comp z hM
  have h01 : DifferentiableAt ℝ (fun q => M q e0 1) z :=
    (proj1.comp (ContinuousLinearMap.apply ℝ Plane e0)).differentiableAt.comp z hM
  exact (h00.mul h11).sub (h10.mul h01)

private lemma differentiableAt_adj2_comp {M : Plane → Plane →L[ℝ] Plane} {z : Plane}
    (hM : DifferentiableAt ℝ M z) : DifferentiableAt ℝ (fun q => adj2 (M q)) z := by
  have h00 : DifferentiableAt ℝ (fun q => M q e0 0) z :=
    (proj0.comp (ContinuousLinearMap.apply ℝ Plane e0)).differentiableAt.comp z hM
  have h11 : DifferentiableAt ℝ (fun q => M q e1 1) z :=
    (proj1.comp (ContinuousLinearMap.apply ℝ Plane e1)).differentiableAt.comp z hM
  have h10 : DifferentiableAt ℝ (fun q => M q e1 0) z :=
    (proj0.comp (ContinuousLinearMap.apply ℝ Plane e1)).differentiableAt.comp z hM
  have h01 : DifferentiableAt ℝ (fun q => M q e0 1) z :=
    (proj1.comp (ContinuousLinearMap.apply ℝ Plane e0)).differentiableAt.comp z hM
  have heq : (fun q => adj2 (M q)) = fun q =>
      M q e1 1 • (proj0.smulRight e0) - M q e1 0 • (proj1.smulRight e0) +
      ((-M q e0 1) • (proj0.smulRight e1) + M q e0 0 • (proj1.smulRight e1)) := by
    funext q
    ext v i
    fin_cases i <;> simp [adj2]
  rw [heq]
  exact ((h11.smul_const _).sub (h10.smul_const _)).add
    (((h01.neg).smul_const _).add (h00.smul_const _))

private lemma differentiableAt_inv2_comp {M : Plane → Plane →L[ℝ] Plane} {z : Plane}
    (hM : DifferentiableAt ℝ M z) (hdet : det2 (M z) ≠ 0) :
    DifferentiableAt ℝ (fun q => inv2 (M q)) z :=
  ((differentiableAt_det2_comp hM).inv hdet).smul (differentiableAt_adj2_comp hM)

private lemma hasFDerivAt_inner_plane {f g : Plane → Plane} {f' g' : Plane →L[ℝ] Plane} {x : Plane}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun t => inner ℝ (f t) (g t))
      ((f x 0 • (proj0.comp g') + g x 0 • (proj0.comp f')) +
        (f x 1 • (proj1.comp g') + g x 1 • (proj1.comp f'))) x := by
  have hfun : (fun t => inner ℝ (f t) (g t)) = fun t => f t 0 * g t 0 + f t 1 * g t 1 := by
    funext t
    exact inner_eq (f t) (g t)
  rw [hfun]
  have hf0 : HasFDerivAt (fun t => f t 0) (proj0.comp f') x := proj0.hasFDerivAt.comp x hf
  have hg0 : HasFDerivAt (fun t => g t 0) (proj0.comp g') x := proj0.hasFDerivAt.comp x hg
  have hf1 : HasFDerivAt (fun t => f t 1) (proj1.comp f') x := proj1.hasFDerivAt.comp x hf
  have hg1 : HasFDerivAt (fun t => g t 1) (proj1.comp g') x := proj1.hasFDerivAt.comp x hg
  exact (hf0.mul hg0).add (hf1.mul hg1)

private lemma two_le_infty : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
  simp only [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)

/-! ### Section 2: Local Rigidity Lemma -/

private lemma local_rigidity
    {W : Set Plane} (hWopen : IsOpen W) (hWconv : Convex ℝ W)
    {f₁ f₂ : Plane → Plane}
    (hf₁ : ContDiffOn ℝ ∞ f₁ W) (hf₂ : ContDiffOn ℝ ∞ f₂ W)
    (hinj : ∀ z ∈ W, ∀ v : Plane, v ≠ 0 → 0 < inner ℝ (fderiv ℝ f₁ z v) (fderiv ℝ f₁ z v))
    (heq : ∀ z ∈ W, ∀ v w : Plane,
      inner ℝ (fderiv ℝ f₁ z v) (fderiv ℝ f₁ z w) =
      inner ℝ (fderiv ℝ f₂ z v) (fderiv ℝ f₂ z w)) :
    ∃ (A : Plane →L[ℝ] Plane) (b : Plane),
      (∀ v w : Plane, inner ℝ (A v) (A w) = inner ℝ v w) ∧
      ∀ z ∈ W, f₂ z = A (f₁ z) + b := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨ContinuousLinearMap.id ℝ Plane, 0, fun _ _ => rfl, fun _ h => False.elim h⟩
  let Amap : Plane → Plane →L[ℝ] Plane := fun z => (fderiv ℝ f₂ z).comp (inv2 (fderiv ℝ f₁ z))
  have hdet : ∀ z ∈ W, det2 (fderiv ℝ f₁ z) ≠ 0 := fun z hz => det2_ne_zero_of_pos (hinj z hz)
  have hcomp : ∀ z ∈ W, (Amap z).comp (fderiv ℝ f₁ z) = fderiv ℝ f₂ z := fun z hz => by
    simp only [Amap, ContinuousLinearMap.comp_assoc, inv2_comp (hdet z hz),
      ContinuousLinearMap.comp_id]
  have hAorth : ∀ z ∈ W, ∀ u w : Plane, inner ℝ (Amap z u) (Amap z w) = inner ℝ u w := by
    intro z hz u w
    have hu : fderiv ℝ f₁ z (inv2 (fderiv ℝ f₁ z) u) = u := by
      have := congrArg (fun L => L u) (comp_inv2 (hdet z hz))
      simpa using this
    have hw : fderiv ℝ f₁ z (inv2 (fderiv ℝ f₁ z) w) = w := by
      have := congrArg (fun L => L w) (comp_inv2 (hdet z hz))
      simpa using this
    have h1 := heq z hz (inv2 (fderiv ℝ f₁ z) u) (inv2 (fderiv ℝ f₁ z) w)
    rw [hu, hw] at h1
    exact h1.symm
  have hf₁_c : ∀ z ∈ W, ContDiffAt ℝ ∞ f₁ z := fun z hz => hf₁.contDiffAt (hWopen.mem_nhds hz)
  have hf₂_c : ∀ z ∈ W, ContDiffAt ℝ ∞ f₂ z := fun z hz => hf₂.contDiffAt (hWopen.mem_nhds hz)
  have hf₁_1 : ∀ z ∈ W, ContDiffAt ℝ ∞ (fderiv ℝ f₁) z := fun z hz =>
    (hf₁_c z hz).fderiv_right (by simp)
  have hf₂_1 : ∀ z ∈ W, ContDiffAt ℝ ∞ (fderiv ℝ f₂) z := fun z hz =>
    (hf₂_c z hz).fderiv_right (by simp)
  have hd1 : ∀ z ∈ W, DifferentiableAt ℝ (fderiv ℝ f₁) z := fun z hz =>
    (hf₁_1 z hz).differentiableAt (by simp)
  have hd2 : ∀ z ∈ W, DifferentiableAt ℝ (fderiv ℝ f₂) z := fun z hz =>
    (hf₂_1 z hz).differentiableAt (by simp)
  have hdA : ∀ z ∈ W, DifferentiableAt ℝ Amap z := fun z hz => by
    have hinv := differentiableAt_inv2_comp (hd1 z hz) (hdet z hz)
    have hcompL : DifferentiableAt ℝ
        (fun q => (ContinuousLinearMap.compL ℝ Plane Plane Plane (fderiv ℝ f₂ q))
          (inv2 (fderiv ℝ f₁ q))) z :=
      ((ContinuousLinearMap.compL ℝ Plane Plane Plane).differentiableAt.comp z (hd2 z hz)).clm_apply
        hinv
    exact hcompL
  have hDA_zero : ∀ z ∈ W, fderiv ℝ Amap z = 0 := by
    intro z hz
    let D1 := fderiv ℝ f₁ z
    let DA := fderiv ℝ Amap z
    have hsymm : ∀ v w : Plane, (DA w) (D1 v) = (DA v) (D1 w) := by
      have heval : ∀ w0 v0 : Plane,
          fderiv ℝ (fderiv ℝ f₂) z w0 v0 =
            Amap z (fderiv ℝ (fderiv ℝ f₁) z w0 v0) + (DA w0) (D1 v0) := by
        intro w0 v0
        have hLHS : HasFDerivAt (fun q => fderiv ℝ f₂ q v0)
            ((fderiv ℝ (fderiv ℝ f₂) z).flip v0) z := by
          have h := (hd2 z hz).hasFDerivAt.clm_apply (hasFDerivAt_const v0 z)
          simpa using h
        have hRHS1 : HasFDerivAt (fun q => fderiv ℝ f₁ q v0)
            ((fderiv ℝ (fderiv ℝ f₁) z).flip v0) z := by
          have h := (hd1 z hz).hasFDerivAt.clm_apply (hasFDerivAt_const v0 z)
          simpa using h
        have hRHS : HasFDerivAt (fun q => Amap q (fderiv ℝ f₁ q v0))
            ((Amap z).comp ((fderiv ℝ (fderiv ℝ f₁) z).flip v0) + DA.flip (D1 v0)) z :=
          (hdA z hz).hasFDerivAt.clm_apply hRHS1
        have heq_nhds : (fun q => fderiv ℝ f₂ q v0) =ᶠ[nhds z]
            fun q => Amap q (fderiv ℝ f₁ q v0) := by
          filter_upwards [hWopen.mem_nhds hz] with q hq
          exact (congrArg (fun L => L v0) (hcomp q hq)).symm
        have huniq := hLHS.unique (hRHS.congr_of_eventuallyEq heq_nhds)
        have hval := congrArg (fun L => L w0) huniq
        simpa [ContinuousLinearMap.flip_apply] using hval
      intro v w
      have hvw := heval w v
      have hwv := heval v w
      have hsym2 : fderiv ℝ (fderiv ℝ f₂) z w v = fderiv ℝ (fderiv ℝ f₂) z v w :=
        ((hf₂_c z hz).isSymmSndFDerivAt two_le_infty).eq w v
      have hsym1 : fderiv ℝ (fderiv ℝ f₁) z w v = fderiv ℝ (fderiv ℝ f₁) z v w :=
        ((hf₁_c z hz).isSymmSndFDerivAt two_le_infty).eq w v
      rw [hsym2, hsym1] at hvw
      have hcancel := hvw.symm.trans hwv
      exact add_left_cancel hcancel
    have hanti : ∀ w u₁ u₂ : Plane,
        inner ℝ ((DA w) u₁) (Amap z u₂) = -inner ℝ ((DA w) u₂) (Amap z u₁) := by
      intro w u₁ u₂
      have hu1 : HasFDerivAt (fun q => Amap q u₁) (DA.flip u₁) z := by
        simpa using (hdA z hz).hasFDerivAt.clm_apply (hasFDerivAt_const u₁ z)
      have hu2 : HasFDerivAt (fun q => Amap q u₂) (DA.flip u₂) z := by
        simpa using (hdA z hz).hasFDerivAt.clm_apply (hasFDerivAt_const u₂ z)
      have hinn := hasFDerivAt_inner_plane hu1 hu2
      have hconst : HasFDerivAt (fun _ : Plane => inner ℝ u₁ u₂) (0 : Plane →L[ℝ] ℝ) z :=
        hasFDerivAt_const _ z
      have heq_nhds : (fun q => inner ℝ (Amap q u₁) (Amap q u₂)) =ᶠ[nhds z]
          fun _ => inner ℝ u₁ u₂ := by
        filter_upwards [hWopen.mem_nhds hz] with q hq
        exact hAorth q hq u₁ u₂
      have huniq := (hinn.congr_of_eventuallyEq heq_nhds.symm).unique hconst
      have hval := congrArg (fun L => L w) huniq
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, proj0_apply, proj1_apply, ContinuousLinearMap.flip_apply,
        zero_apply, smul_eq_mul] at hval
      rw [inner_eq, inner_eq]
      linarith
    let T : Plane → Plane → Plane → ℝ := fun a b c =>
      inner ℝ ((DA (inv2 D1 c)) a) (Amap z b)
    have hTsym : ∀ a b c : Plane, T a b c = T c b a := by
      intro a b c
      dsimp only [T]
      have ha : D1 (inv2 D1 a) = a := by
        simpa using congrArg (fun L => L a) (comp_inv2 (hdet z hz))
      have hc : D1 (inv2 D1 c) = c := by
        simpa using congrArg (fun L => L c) (comp_inv2 (hdet z hz))
      have h := hsymm (inv2 D1 a) (inv2 D1 c)
      rw [ha, hc] at h
      rw [h]
    have hTanti : ∀ a b c : Plane, T a b c = -T b a c := fun a b c =>
      hanti (inv2 D1 c) a b
    have hTzero : ∀ a b c : Plane, T a b c = 0 := by
      intro a b c
      have h1 := hTanti a b c
      have h2 := hTsym b a c
      have h3 := hTanti c a b
      have h4 := hTsym a c b
      have h5 := hTanti b c a
      have h6 := hTsym c b a
      linarith
    have hApos : ∀ v : Plane, v ≠ 0 → 0 < inner ℝ (Amap z v) (Amap z v) := by
      intro v hv
      rw [hAorth z hz v v, real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hAdet : det2 (Amap z) ≠ 0 := det2_ne_zero_of_pos hApos
    ext w a i
    have hzero : (DA w) a = 0 := by
      let b := inv2 (Amap z) ((DA w) a)
      have hb : Amap z b = (DA w) a := by
        simpa [b] using congrArg (fun L => L ((DA w) a)) (comp_inv2 hAdet)
      have hw : inv2 D1 (D1 w) = w := by
        simpa using congrArg (fun L => L w) (inv2_comp (hdet z hz))
      have h0 := hTzero a b (D1 w)
      dsimp only [T] at h0
      rw [hw, hb, real_inner_self_eq_norm_sq] at h0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    simp [DA, hzero]
  have hAconst : ∀ z ∈ W, Amap z = Amap z₀ := by
    intro z hz
    exact hWconv.is_const_of_fderivWithin_eq_zero
      (fun q hq => (hdA q hq).differentiableWithinAt)
      (fun q hq => by rw [fderivWithin_of_isOpen hWopen hq]; exact hDA_zero q hq)
      hz hz₀
  let A := Amap z₀
  let diff : Plane → Plane := fun z => f₂ z - A (f₁ z)
  have hdiff_d : ∀ z ∈ W, HasFDerivAt diff (0 : Plane →L[ℝ] Plane) z := by
    intro z hz
    have h1 := ((hf₁_c z hz).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((hf₂_c z hz).differentiableAt (by simp)).hasFDerivAt
    have hsub := h2.sub (A.hasFDerivAt.comp z h1)
    have hzero : fderiv ℝ f₂ z - A.comp (fderiv ℝ f₁ z) = 0 := by
      change fderiv ℝ f₂ z - (Amap z₀).comp (fderiv ℝ f₁ z) = 0
      rw [← hAconst z hz, hcomp z hz, sub_self]
    rw [hzero] at hsub
    exact hsub
  have hdiff_const : ∀ z ∈ W, diff z = diff z₀ := fun z hz =>
    hWconv.is_const_of_fderivWithin_eq_zero
      (fun q hq => (hdiff_d q hq).differentiableAt.differentiableWithinAt)
      (fun q hq => by rw [fderivWithin_of_isOpen hWopen hq, (hdiff_d q hq).fderiv])
      hz hz₀
  refine ⟨A, diff z₀, hAorth z₀ hz₀, fun z hz => ?_⟩
  have h := hdiff_const z hz
  dsimp only [diff] at h
  exact eq_add_of_sub_eq' h

private lemma isometry_eq_of_eqOn_open
    {U V : Set Plane} (hUopen : IsOpen U) (hUsub : U ⊆ V) (hUne : U.Nonempty)
    {f₁ f₂ : Plane → Plane} {A : Plane →L[ℝ] Plane} {b : Plane}
    (hf₁ : DifferentiableOn ℝ f₁ U)
    (hinj : ∀ z ∈ U, ∀ v : Plane, v ≠ 0 → 0 < inner ℝ (fderiv ℝ f₁ z v) (fderiv ℝ f₁ z v))
    (hiso : ∀ z ∈ V, f₂ z = A (f₁ z) + b)
    (hagree : ∀ z ∈ U, f₂ z = f₁ z) :
    ∀ z ∈ V, f₂ z = f₁ z := by
  rcases hUne with ⟨p, hp⟩
  have hU_nhds : U ∈ nhds p := hUopen.mem_nhds hp
  have hd1 : HasFDerivAt f₁ (fderiv ℝ f₁ p) p := (hf₁.differentiableAt hU_nhds).hasFDerivAt
  have hd2_a : HasFDerivAt f₂ (fderiv ℝ f₁ p) p := by
    refine hd1.congr_of_eventuallyEq ?_
    filter_upwards [hU_nhds] with q hq
    exact hagree q hq
  have hd2_b : HasFDerivAt f₂ (A.comp (fderiv ℝ f₁ p)) p := by
    have haff : HasFDerivAt (fun q => A (f₁ q) + b) (A.comp (fderiv ℝ f₁ p)) p :=
      (A.hasFDerivAt.comp p hd1).add_const b
    refine haff.congr_of_eventuallyEq ?_
    filter_upwards [hU_nhds] with q hq
    exact hiso q (hUsub hq)
  have hAcomp : A.comp (fderiv ℝ f₁ p) = fderiv ℝ f₁ p := hd2_b.unique hd2_a
  have hdet : det2 (fderiv ℝ f₁ p) ≠ 0 := det2_ne_zero_of_pos (hinj p hp)
  have hAid : A = ContinuousLinearMap.id ℝ Plane := by
    have h := congrArg (fun L => L.comp (inv2 (fderiv ℝ f₁ p))) hAcomp
    simp only [ContinuousLinearMap.comp_assoc, comp_inv2 hdet, ContinuousLinearMap.comp_id] at h
    exact h
  have hb0 : b = 0 := by
    have h1 := hiso p (hUsub hp)
    have h2 := hagree p hp
    rw [hAid, ContinuousLinearMap.id_apply] at h1
    have h3 : f₁ p = f₁ p + b := h2.symm.trans h1
    have h4 := congrArg (fun x => x - f₁ p) h3
    simpa using h4.symm
  intro z hz
  rw [hiso z hz, hAid, hb0, ContinuousLinearMap.id_apply, add_zero]

/-! ### Section 3: Counterexample, universal cover, and global developing map -/

private def Uset : Set Plane := {p : Plane | p ≠ 0}

private lemma isOpen_Uset : IsOpen Uset := isOpen_ne

private noncomputable def rot90 : Plane →L[ℝ] Plane :=
  (-proj1).smulRight e0 + proj0.smulRight e1

@[simp] private lemma rot90_zero (p : Plane) : rot90 p 0 = -p 1 := by simp [rot90]
@[simp] private lemma rot90_one (p : Plane) : rot90 p 1 = p 0 := by simp [rot90]

private noncomputable def r2 (p : Plane) : ℝ := p 0 * p 0 + p 1 * p 1

private lemma r2_pos_of_mem {p : Plane} (hp : p ∈ Uset) : 0 < r2 p := by
  have hne : p ≠ 0 := hp
  have h : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [norm_sq_eq] at h
  unfold r2
  linarith

private noncomputable def Xfield (p : Plane) : Plane :=
  (r2 p + (r2 p)⁻¹) • rot90 p

private lemma contDiffOn_Xfield : ContDiffOn ℝ ∞ Xfield Uset := by
  have hr2 : ContDiff ℝ ∞ r2 :=
    (proj0.contDiff.mul proj0.contDiff).add (proj1.contDiff.mul proj1.contDiff)
  have hinv : ContDiffOn ℝ ∞ (fun p => (r2 p)⁻¹) Uset :=
    hr2.contDiffOn.inv fun p hp => (r2_pos_of_mem hp).ne'
  exact (hr2.contDiffOn.add hinv).smul rot90.contDiff.contDiffOn

private lemma Xfield_ne_zero {p : Plane} (hp : p ∈ Uset) : Xfield p ≠ 0 := by
  have hr : 0 < r2 p := r2_pos_of_mem hp
  have hcoeff : r2 p + (r2 p)⁻¹ ≠ 0 := by positivity
  have hrot : rot90 p ≠ 0 := by
    intro h0
    have h00 : p 0 = 0 := by
      have := congrArg (fun q : Plane => q 1) h0
      simpa using this
    have h01 : p 1 = 0 := by
      have := congrArg (fun q : Plane => q 0) h0
      simpa using this
    exact hp (plane_ext h00 h01)
  exact smul_ne_zero hcoeff hrot

private noncomputable def covMap (z : Plane) : Plane :=
  mkP (Real.exp (z 0) * Real.cos (z 1)) (Real.exp (z 0) * Real.sin (z 1))

private lemma covMap_mem_Uset (z : Plane) : covMap z ∈ Uset := by
  intro h0
  have hc : Real.exp (z 0) * Real.cos (z 1) = 0 := by
    have := congrArg (fun q : Plane => q 0) h0
    simpa [covMap] using this
  have hs : Real.exp (z 0) * Real.sin (z 1) = 0 := by
    have := congrArg (fun q : Plane => q 1) h0
    simpa [covMap] using this
  have hexp : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero (z 0)
  have hcos : Real.cos (z 1) = 0 := (mul_eq_zero.mp hc).resolve_left hexp
  have hsin : Real.sin (z 1) = 0 := (mul_eq_zero.mp hs).resolve_left hexp
  have h1 := Real.sin_sq_add_cos_sq (z 1)
  rw [hsin, hcos] at h1
  norm_num at h1

private lemma covMap_periodic (z : Plane) : covMap (z + mkP 0 (2 * Real.pi)) = covMap z := by
  apply plane_ext
  · simp [covMap, Real.cos_add_two_pi]
  · simp [covMap, Real.sin_add_two_pi]

private lemma contDiff_covMap : ContDiff ℝ ∞ covMap := by
  unfold covMap mkP
  have h0 : ContDiff ℝ ∞ (fun z : Plane => Real.exp (z 0) * Real.cos (z 1)) :=
    (Real.contDiff_exp.comp proj0.contDiff).mul (Real.contDiff_cos.comp proj1.contDiff)
  have h1 : ContDiff ℝ ∞ (fun z : Plane => Real.exp (z 0) * Real.sin (z 1)) :=
    (Real.contDiff_exp.comp proj0.contDiff).mul (Real.contDiff_sin.comp proj1.contDiff)
  exact (h0.smul contDiff_const).add (h1.smul contDiff_const)

private noncomputable def dCovMap (z : Plane) : Plane →L[ℝ] Plane :=
  proj0.smulRight (covMap z) + proj1.smulRight (rot90 (covMap z))

private lemma hasFDerivAt_covMap (z : Plane) : HasFDerivAt covMap (dCovMap z) z := by
  have hexp := (Real.hasDerivAt_exp (z 0)).comp_hasFDerivAt z proj0.hasFDerivAt
  have hcos := (Real.hasDerivAt_cos (z 1)).comp_hasFDerivAt z proj1.hasFDerivAt
  have hsin := (Real.hasDerivAt_sin (z 1)).comp_hasFDerivAt z proj1.hasFDerivAt
  have hsum := ((hexp.mul hcos).smul_const e0).add ((hexp.mul hsin).smul_const e1)
  have hder : (Real.exp (z 0) • (-Real.sin (z 1)) • proj1 +
      Real.cos (z 1) • Real.exp (z 0) • proj0).smulRight e0 +
      (Real.exp (z 0) • Real.cos (z 1) • proj1 +
      Real.sin (z 1) • Real.exp (z 0) • proj0).smulRight e1 = dCovMap z := by
    ext v i
    fin_cases i <;> simp [dCovMap, covMap, rot90] <;> ring
  rw [← hder]
  exact hsum

private lemma dCovMap_ne_zero {z v : Plane} (hv : v ≠ 0) : dCovMap z v ≠ 0 := by
  intro h0
  have h1 := congrArg (fun q : Plane => q 0) h0
  have h2 := congrArg (fun q : Plane => q 1) h0
  simp only [dCovMap, covMap, rot90, add_apply, neg_apply,
    ContinuousLinearMap.smulRight_apply, proj0_apply, proj1_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one, e0_zero, e0_one, e1_zero, e1_one,
    mul_one, mul_zero, add_zero, zero_add, PiLp.zero_apply] at h1 h2
  have hsq : (v 0 ^ 2 + v 1 ^ 2) * (Real.exp (z 0)) ^ 2 = 0 := by
    have hsc := Real.sin_sq_add_cos_sq (z 1)
    linear_combination
      (v 0 * (Real.exp (z 0) * Real.cos (z 1)) + v 1 * -(Real.exp (z 0) * Real.sin (z 1))) * h1 +
      (v 0 * (Real.exp (z 0) * Real.sin (z 1)) + v 1 * (Real.exp (z 0) * Real.cos (z 1))) * h2 -
      (v 0 ^ 2 + v 1 ^ 2) * Real.exp (z 0) ^ 2 * hsc
  have hexp : Real.exp (z 0) ^ 2 > 0 := sq_pos_of_pos (Real.exp_pos (z 0))
  have hvsq : v 0 ^ 2 + v 1 ^ 2 = 0 := by nlinarith
  have hv0 : v 0 = 0 := by nlinarith
  have hv1 : v 1 = 0 := by nlinarith
  exact hv (plane_ext hv0 hv1)

private lemma r2_covMap (z : Plane) : r2 (covMap z) = Real.exp (z 0) ^ 2 := by
  unfold r2 covMap
  simp only [mkP_zero, mkP_one]
  have hsc := Real.sin_sq_add_cos_sq (z 1)
  nlinarith

private lemma dCovMap_e1 (z : Plane) :
    dCovMap z e1 = (Real.exp (z 0) ^ 2 + (Real.exp (z 0) ^ 2)⁻¹)⁻¹ • Xfield (covMap z) := by
  have hd : dCovMap z e1 = rot90 (covMap z) := by
    apply plane_ext <;> simp [dCovMap]
  rw [hd, Xfield, r2_covMap, smul_smul]
  have hpos : 0 < Real.exp (z 0) ^ 2 + (Real.exp (z 0) ^ 2)⁻¹ := by positivity
  rw [inv_mul_cancel₀ hpos.ne', one_smul]

private def IsPullback (g : MetricField) (W : Set Plane) (f : Plane → Plane) : Prop :=
  ContDiffOn ℝ ∞ f W ∧
    ∀ z ∈ W, ∀ v w : Plane,
      g (covMap z) (dCovMap z v) (dCovMap z w) =
        inner ℝ (fderiv ℝ f z v) (fderiv ℝ f z w)

private lemma isPullback_mono {g : MetricField} {W₁ W₂ : Set Plane} {f : Plane → Plane}
    (hf : IsPullback g W₂ f) (hsub : W₁ ⊆ W₂) : IsPullback g W₁ f :=
  ⟨hf.1.mono hsub, fun z hz => hf.2 z (hsub hz)⟩

private lemma isPullback_postcomp {g : MetricField} {W : Set Plane} (hWopen : IsOpen W)
    {f : Plane → Plane} (hf : IsPullback g W f)
    {A : Plane →L[ℝ] Plane} (hA : ∀ v w : Plane, inner ℝ (A v) (A w) = inner ℝ v w) (b : Plane) :
    IsPullback g W (fun z => A (f z) + b) := by
  refine ⟨(A.contDiff.comp_contDiffOn hf.1).add contDiffOn_const, fun z hz v w => ?_⟩
  have hfd : HasFDerivAt (fun q => A (f q) + b) (A.comp (fderiv ℝ f z)) z := by
    have hf1 : HasFDerivAt f (fderiv ℝ f z) z :=
      ((hf.1.contDiffAt (hWopen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    exact (A.hasFDerivAt.comp z hf1).add_const b
  rw [hfd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hA, hf.2 z hz v w]

private lemma isPullback_pos {g : MetricField} (hg : IsRiemannianMetricOn Uset g)
    {W : Set Plane} {f : Plane → Plane} (hf : IsPullback g W f) :
    ∀ z ∈ W, ∀ v : Plane, v ≠ 0 → 0 < inner ℝ (fderiv ℝ f z v) (fderiv ℝ f z v) := by
  intro z hz v hv
  rw [← hf.2 z hz v v]
  exact (hg.2 (covMap z) (covMap_mem_Uset z)).2 (dCovMap z v) (dCovMap_ne_zero hv)

private lemma local_pullback_exists {g : MetricField} (hflat : IsFlatOn Uset g) (z : Plane) :
    ∃ W : Set Plane, IsOpen W ∧ z ∈ W ∧ ∃ f : Plane → Plane, IsPullback g W f := by
  rcases hflat (covMap z) (covMap_mem_Uset z) with
    ⟨e, hmem, _, hce, _, hge⟩
  let W := covMap ⁻¹' e.source
  have hWopen : IsOpen W := e.open_source.preimage contDiff_covMap.continuous
  refine ⟨W, hWopen, hmem, e ∘ covMap, ?_, ?_⟩
  · exact hce.comp contDiff_covMap.contDiffOn (fun _ hq => hq)
  · intro q hq v w
    have hde : HasFDerivAt e (fderiv ℝ e (covMap q)) (covMap q) :=
      ((hce.contDiffAt (e.open_source.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := hde.comp q (hasFDerivAt_covMap q)
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← hge (covMap q) hq]

private noncomputable def alignPullback (U : Set Plane)
    (f₁ f₂ : Plane → Plane) : Plane → Plane :=
  if h : ∃ (A : Plane →L[ℝ] Plane) (b : Plane),
      (∀ v w : Plane, inner ℝ (A v) (A w) = inner ℝ v w) ∧
      ∀ z ∈ U, f₁ z = A (f₂ z) + b then
    let A := Classical.choose h
    let b := Classical.choose (Classical.choose_spec h)
    fun z => A (f₂ z) + b
  else f₂

private lemma alignPullback_spec {g : MetricField} (hg : IsRiemannianMetricOn Uset g)
    {W₁ W₂ : Set Plane} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (hconv : Convex ℝ (W₁ ∩ W₂))
    {f₁ f₂ : Plane → Plane} (hf₁ : IsPullback g W₁ f₁) (hf₂ : IsPullback g W₂ f₂) :
    IsPullback g W₂ (alignPullback (W₁ ∩ W₂) f₁ f₂) ∧
      ∀ z ∈ W₁ ∩ W₂, alignPullback (W₁ ∩ W₂) f₁ f₂ z = f₁ z := by
  have hex : ∃ (A : Plane →L[ℝ] Plane) (b : Plane),
      (∀ v w : Plane, inner ℝ (A v) (A w) = inner ℝ v w) ∧
      ∀ z ∈ W₁ ∩ W₂, f₁ z = A (f₂ z) + b :=
    local_rigidity (hW₁.inter hW₂) hconv
      (hf₂.1.mono Set.inter_subset_right) (hf₁.1.mono Set.inter_subset_left)
      (isPullback_pos hg (isPullback_mono hf₂ Set.inter_subset_right))
      (fun z hz v w => by rw [← hf₂.2 z hz.2 v w, ← hf₁.2 z hz.1 v w])
  unfold alignPullback
  rw [dif_pos hex]
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  exact ⟨isPullback_postcomp hW₂ hf₂ hspec.1 _, fun z hz => (hspec.2 z hz).symm⟩

private def openBox (N : ℕ) : Set Plane :=
  {z : Plane | |(z 0)| < (N : ℝ) ∧ |(z 1)| < (N : ℝ)}

private lemma isOpen_openBox (N : ℕ) : IsOpen (openBox N) := by
  have h0 : IsOpen {z : Plane | |z 0| < (N : ℝ)} :=
    isOpen_lt (continuous_abs.comp proj0.continuous) continuous_const
  have h1 : IsOpen {z : Plane | |z 1| < (N : ℝ)} :=
    isOpen_lt (continuous_abs.comp proj1.continuous) continuous_const
  exact h0.inter h1

private lemma convex_openBox (N : ℕ) : Convex ℝ (openBox N) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · change |a * x 0 + b * y 0| < (N : ℝ)
    calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * (N : ℝ) + b * (N : ℝ) := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · simp at hab; subst hab; simpa using hy.1
          · rcases eq_or_lt_of_le hb with rfl | hb'
            · simp at hab; subst hab; simpa using hx.1
            · exact add_lt_add (mul_lt_mul_of_pos_left hx.1 ha') (mul_lt_mul_of_pos_left hy.1 hb')
      _ = (N : ℝ) := by rw [← add_mul, hab, one_mul]
  · change |a * x 1 + b * y 1| < (N : ℝ)
    calc |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
      _ = a * |x 1| + b * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * (N : ℝ) + b * (N : ℝ) := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · simp at hab; subst hab; simpa using hy.2
          · rcases eq_or_lt_of_le hb with rfl | hb'
            · simp at hab; subst hab; simpa using hx.2
            · exact add_lt_add (mul_lt_mul_of_pos_left hx.2 ha') (mul_lt_mul_of_pos_left hy.2 hb')
      _ = (N : ℝ) := by rw [← add_mul, hab, one_mul]

private def openRect (a b c d : ℝ) : Set Plane :=
  {z : Plane | (a < z 0 ∧ z 0 < b) ∧ (c < z 1 ∧ z 1 < d)}

private lemma isOpen_openRect (a b c d : ℝ) : IsOpen (openRect a b c d) := by
  refine ((isOpen_lt continuous_const proj0.continuous).inter
    (isOpen_lt proj0.continuous continuous_const)).inter
    ((isOpen_lt continuous_const proj1.continuous).inter
    (isOpen_lt proj1.continuous continuous_const))

private lemma convex_openRect (a b c d : ℝ) : Convex ℝ (openRect a b c d) := by
  intro x hx y hy t s ht hs hts
  have hlin : ∀ {u v l r : ℝ}, l < u → u < r → l < v → v < r → l < t * u + s * v ∧ t * u + s * v < r := by
    intro u v l r hlu hur hlv hvr
    rcases eq_or_lt_of_le ht with rfl | ht'
    · simp at hts; subst hts; simpa using ⟨hlv, hvr⟩
    · rcases eq_or_lt_of_le hs with rfl | hs'
      · simp at hts; subst hts; simpa using ⟨hlu, hur⟩
      · have hl : t * l + s * l = l := by rw [← add_mul, hts, one_mul]
        have hr : t * r + s * r = r := by rw [← add_mul, hts, one_mul]
        exact ⟨by linarith [mul_lt_mul_of_pos_left hlu ht', mul_lt_mul_of_pos_left hlv hs'],
               by linarith [mul_lt_mul_of_pos_left hur ht', mul_lt_mul_of_pos_left hvr hs']⟩
  exact ⟨hlin hx.1.1 hx.1.2 hy.1.1 hy.1.2, hlin hx.2.1 hx.2.2 hy.2.1 hy.2.2⟩

private lemma openRect_inter (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    openRect a₁ b₁ c₁ d₁ ∩ openRect a₂ b₂ c₂ d₂ =
      openRect (max a₁ a₂) (min b₁ b₂) (max c₁ c₂) (min d₁ d₂) := by
  ext z
  simp only [Set.mem_inter_iff, openRect, Set.mem_ofPred_eq, max_lt_iff, lt_min_iff]
  tauto

private lemma box_pullback_exists {g : MetricField}
    (hg : IsRiemannianMetricOn Uset g) (hflat : IsFlatOn Uset g) (N : ℕ) (hN : 1 ≤ N) :
    ∃ F : Plane → Plane, IsPullback g (openBox N) F := by
  let Kset : Set Plane := {z : Plane | |z 0| ≤ (N : ℝ) ∧ |z 1| ≤ (N : ℝ)}
  have hKclosed : IsClosed Kset :=
    (isClosed_le (continuous_abs.comp proj0.continuous) continuous_const).inter
      (isClosed_le (continuous_abs.comp proj1.continuous) continuous_const)
  have hKsub : Kset ⊆ Metric.closedBall 0 (2 * (N : ℝ)) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0 : z 0 ^ 2 ≤ (N : ℝ) ^ 2 := by
      nlinarith [sq_abs (z 0), abs_nonneg (z 0), hz.1]
    have h1 : z 1 ^ 2 ≤ (N : ℝ) ^ 2 := by
      nlinarith [sq_abs (z 1), abs_nonneg (z 1), hz.2]
    have hsq : ‖z‖ ^ 2 ≤ (2 * (N : ℝ)) ^ 2 := by rw [norm_sq_eq]; nlinarith
    have hN0 : (0 : ℝ) ≤ 2 * (N : ℝ) := by positivity
    nlinarith [norm_nonneg z]
  have hKcomp : IsCompact Kset := (isCompact_closedBall (0 : Plane) (2 * (N : ℝ))).of_isClosed_subset hKclosed hKsub
  have hcov : ∀ z : Plane, ∃ W : Set Plane, IsOpen W ∧ z ∈ W ∧ ∃ f : Plane → Plane, IsPullback g W f :=
    fun z => local_pullback_exists hflat z
  let covW : Plane → Set Plane := fun z => Classical.choose (hcov z)
  have hcov_open : ∀ z, IsOpen (covW z) := fun z => (Classical.choose_spec (hcov z)).1
  have hcov_mem : ∀ z, z ∈ covW z := fun z => (Classical.choose_spec (hcov z)).2.1
  have hcov_sub : Kset ⊆ ⋃ z, covW z := fun z _ => Set.mem_iUnion.mpr ⟨z, hcov_mem z⟩
  rcases lebesgue_number_lemma_of_metric hKcomp hcov_open hcov_sub with ⟨δ, hδpos, hδ⟩
  rcases exists_nat_gt (4 * (N : ℝ) / δ) with ⟨K0, hK0⟩
  let K := max K0 1
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    have : 1 ≤ K := le_max_right K0 1
    exact_mod_cast (show 0 < K by omega)
  have hKgt : 4 * (N : ℝ) / δ < (K : ℝ) := lt_of_lt_of_le hK0 (by exact_mod_cast le_max_left K0 1)
  let h : ℝ := 2 * (N : ℝ) / (K : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hhpos : 0 < h := div_pos (by linarith) hKpos
  have h2h : 2 * h < δ := by
    dsimp only [h]
    rw [div_lt_iff₀ hδpos] at hKgt
    have : 2 * (2 * (N : ℝ) / (K : ℝ)) < δ := by
      rw [show 2 * (2 * (N : ℝ) / (K : ℝ)) = 4 * (N : ℝ) / (K : ℝ) by ring, div_lt_iff₀ hKpos]
      linarith
    exact this
  let Q : ℕ → ℕ → Set Plane := fun i j =>
    openRect (-(N : ℝ) + i * h - h / 4) (-(N : ℝ) + (i + 1) * h + h / 4)
             (-(N : ℝ) + j * h - h / 4) (-(N : ℝ) + (j + 1) * h + h / 4)
  have hQopen : ∀ i j, IsOpen (Q i j) := fun i j => isOpen_openRect _ _ _ _
  have hQconv : ∀ i j, Convex ℝ (Q i j) := fun i j => convex_openRect _ _ _ _
  have hQinter_conv : ∀ i j i' j', Convex ℝ (Q i j ∩ Q i' j') := fun i j i' j' => by
    rw [openRect_inter]
    exact convex_openRect _ _ _ _
  have hraw_ex : ∀ i j, i < K → j < K → ∃ f : Plane → Plane, IsPullback g (Q i j) f := by
    intro i j hi hj
    let c := mkP (-(N : ℝ) + ((i : ℝ) + 1 / 2) * h) (-(N : ℝ) + ((j : ℝ) + 1 / 2) * h)
    have hKh : (K : ℝ) * h = 2 * (N : ℝ) := by
      dsimp only [h]
      exact mul_div_cancel₀ _ hKpos.ne'
    have hi' : (i : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hi
    have hj' : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hj
    have hcK : c ∈ Kset := by
      refine ⟨?_, ?_⟩
      · simp only [c, mkP_zero, abs_le]
        constructor <;> nlinarith
      · simp only [c, mkP_one, abs_le]
        constructor <;> nlinarith
    rcases hδ c hcK with ⟨w, hw⟩
    rcases (Classical.choose_spec (hcov w)).2.2 with ⟨f, hf⟩
    refine ⟨f, isPullback_mono hf (Set.Subset.trans ?_ hw)⟩
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm]
    have hx : |z 0 - c 0| < 3 / 4 * h := by
      simp only [c, mkP_zero, abs_lt]
      exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have hy : |z 1 - c 1| < 3 / 4 * h := by
      simp only [c, mkP_one, abs_lt]
      exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have hsq : ‖z - c‖ ^ 2 < δ ^ 2 := by
      rw [norm_sq_eq]
      change (z 0 - c 0) ^ 2 + (z 1 - c 1) ^ 2 < δ ^ 2
      have hx2 : (z 0 - c 0) ^ 2 < (3 / 4 * h) ^ 2 := by nlinarith [abs_lt.mp hx]
      have hy2 : (z 1 - c 1) ^ 2 < (3 / 4 * h) ^ 2 := by nlinarith [abs_lt.mp hy]
      nlinarith
    nlinarith [norm_nonneg (z - c)]
  let raw : ℕ → ℕ → Plane → Plane := fun i j =>
    if h : i < K ∧ j < K then Classical.choose (hraw_ex i j h.1 h.2) else fun _ => 0
  have hraw : ∀ i j, i < K → j < K → IsPullback g (Q i j) (raw i j) := by
    intro i j hi hj
    simp only [raw, dif_pos (And.intro hi hj)]
    exact Classical.choose_spec (hraw_ex i j hi hj)
  let row0 : ℕ → Plane → Plane :=
    Nat.rec (raw 0 0) (fun i prev => alignPullback (Q i 0 ∩ Q (i + 1) 0) prev (raw (i + 1) 0))
  have hrow0 : ∀ i, i < K → IsPullback g (Q i 0) (row0 i) := by
    intro i
    induction i with
    | zero => intro hi; exact hraw 0 0 hi (by exact_mod_cast hKpos)
    | succ i ih =>
      intro hi
      have h0 : 0 < K := by exact_mod_cast hKpos
      exact (alignPullback_spec hg (hQopen i 0) (hQopen (i + 1) 0) (hQinter_conv i 0 (i + 1) 0)
        (ih (Nat.lt_of_succ_lt hi)) (hraw (i + 1) 0 hi h0)).1
  have hrow0_agree : ∀ i, i + 1 < K → ∀ z ∈ Q i 0 ∩ Q (i + 1) 0, row0 (i + 1) z = row0 i z := by
    intro i hi
    have h0 : 0 < K := by exact_mod_cast hKpos
    exact (alignPullback_spec hg (hQopen i 0) (hQopen (i + 1) 0) (hQinter_conv i 0 (i + 1) 0)
      (hrow0 i (Nat.lt_of_succ_lt hi)) (hraw (i + 1) 0 hi h0)).2
  let glued : ℕ → ℕ → Plane → Plane := fun i =>
    Nat.rec (row0 i) (fun j prev => alignPullback (Q i j ∩ Q i (j + 1)) prev (raw i (j + 1)))
  have hglued : ∀ i j, i < K → j < K → IsPullback g (Q i j) (glued i j) := by
    intro i j hi
    induction j with
    | zero => intro _; exact hrow0 i hi
    | succ j ih =>
      intro hj
      exact (alignPullback_spec hg (hQopen i j) (hQopen i (j + 1)) (hQinter_conv i j i (j + 1))
        (ih (Nat.lt_of_succ_lt hj)) (hraw i (j + 1) hi hj)).1
  have hglued_vert : ∀ i j, i < K → j + 1 < K →
      ∀ z ∈ Q i j ∩ Q i (j + 1), glued i (j + 1) z = glued i j z := by
    intro i j hi hj
    exact (alignPullback_spec hg (hQopen i j) (hQopen i (j + 1)) (hQinter_conv i j i (j + 1))
      (hglued i j hi (Nat.lt_of_succ_lt hj)) (hraw i (j + 1) hi hj)).2
  have hglued_horiz : ∀ j i, i + 1 < K → j < K →
      ∀ z ∈ Q i j ∩ Q (i + 1) j, glued (i + 1) j z = glued i j z := by
    intro j
    induction j with
    | zero => intro i hi _; exact hrow0_agree i hi
    | succ j ih =>
      intro i hi hj
      let V := Q i (j + 1) ∩ Q (i + 1) (j + 1)
      let U4 := (Q i j ∩ Q (i + 1) j) ∩ V
      have hVopen : IsOpen V := (hQopen i (j + 1)).inter (hQopen (i + 1) (j + 1))
      have hVconv : Convex ℝ V := hQinter_conv i (j + 1) (i + 1) (j + 1)
      have hU4open : IsOpen U4 := ((hQopen i j).inter (hQopen (i + 1) j)).inter hVopen
      have hU4ne : U4.Nonempty := by
        refine ⟨mkP (-(N : ℝ) + ((i : ℝ) + 1) * h) (-(N : ℝ) + ((j : ℝ) + 1) * h), ?_⟩
        refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩,
                ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩⟩ <;>
          simp only [mkP_zero, mkP_one, Nat.cast_add, Nat.cast_one] <;> linarith
      have hf1 : IsPullback g V (glued i (j + 1)) :=
        isPullback_mono (hglued i (j + 1) (Nat.lt_of_succ_lt hi) hj) Set.inter_subset_left
      have hf2 : IsPullback g V (glued (i + 1) (j + 1)) :=
        isPullback_mono (hglued (i + 1) (j + 1) hi hj) Set.inter_subset_right
      rcases local_rigidity hVopen hVconv hf1.1 hf2.1 (isPullback_pos hg hf1)
        (fun z hz v w => by rw [← hf1.2 z hz v w, ← hf2.2 z hz v w]) with ⟨A, b, _, hiso⟩
      refine isometry_eq_of_eqOn_open hU4open Set.inter_subset_right hU4ne
        (hf1.1.differentiableOn (by simp) |>.mono Set.inter_subset_right)
        (fun z hz => isPullback_pos hg hf1 z hz.2)
        hiso ?_
      intro z hz
      have h1 : glued (i + 1) (j + 1) z = glued (i + 1) j z :=
        hglued_vert (i + 1) j hi hj z ⟨hz.1.2, hz.2.2⟩
      have h2 : glued (i + 1) j z = glued i j z :=
        ih i hi (Nat.lt_of_succ_lt hj) z hz.1
      have h3 : glued i (j + 1) z = glued i j z :=
        hglued_vert i j (Nat.lt_of_succ_lt hi) hj z ⟨hz.1.1, hz.2.1⟩
      rw [h1, h2, h3]
  have hglued_agree : ∀ i j i' j', i < K → j < K → i' < K → j' < K →
      ∀ z ∈ Q i j ∩ Q i' j', glued i j z = glued i' j' z := by
    intro i j i' j' hi hj hi' hj' z hz
    have hdiff_nat : ∀ a b : ℕ, ∀ x : ℝ,
        (-(N : ℝ) + a * h - h / 4 < x ∧ x < -(N : ℝ) + (a + 1) * h + h / 4) →
        (-(N : ℝ) + b * h - h / 4 < x ∧ x < -(N : ℝ) + (b + 1) * h + h / 4) →
        a = b ∨ b = a + 1 ∨ a = b + 1 := by
      intro a b x ha hb
      have h1 : (a : ℝ) < (b : ℝ) + 3 / 2 := by nlinarith
      have h2 : (b : ℝ) < (a : ℝ) + 3 / 2 := by nlinarith
      have h1' : a ≤ b + 1 := by
        by_contra hlt
        push Not at hlt
        have : (b : ℝ) + 2 ≤ (a : ℝ) := by exact_mod_cast hlt
        linarith
      have h2' : b ≤ a + 1 := by
        by_contra hlt
        push Not at hlt
        have : (a : ℝ) + 2 ≤ (b : ℝ) := by exact_mod_cast hlt
        linarith
      omega
    have hi_rel := hdiff_nat i i' (z 0) hz.1.1 hz.2.1
    have hj_rel := hdiff_nat j j' (z 1) hz.1.2 hz.2.2
    rcases hi_rel with rfl | rfl | rfl <;> rcases hj_rel with rfl | rfl | rfl
    · rfl
    · exact (hglued_vert i j hi hj' z hz).symm
    · exact hglued_vert i j' hi hj z ⟨hz.2, hz.1⟩
    · exact (hglued_horiz j i hi' hj z hz).symm
    · have hmid : z ∈ Q (i + 1) j := ⟨hz.2.1, hz.1.2⟩
      exact (hglued_horiz j i hi' hj z ⟨hz.1, hmid⟩).symm.trans
        (hglued_vert (i + 1) j hi' hj' z ⟨hmid, hz.2⟩).symm
    · have hmid : z ∈ Q i j' := ⟨hz.1.1, hz.2.2⟩
      exact (hglued_vert i j' hi hj z ⟨hmid, hz.1⟩).trans
        (hglued_horiz j' i hi' hj' z ⟨hmid, hz.2⟩).symm
    · exact hglued_horiz j i' hi hj z ⟨hz.2, hz.1⟩
    · have hmid : z ∈ Q i' j := ⟨hz.2.1, hz.1.2⟩
      exact (hglued_horiz j i' hi hj z ⟨hmid, hz.1⟩).trans
        (hglued_vert i' j hi' hj' z ⟨hmid, hz.2⟩).symm
    · have hmid : z ∈ Q (i' + 1) j' := ⟨hz.1.1, hz.2.2⟩
      exact (hglued_vert (i' + 1) j' hi hj z ⟨hmid, hz.1⟩).trans
        (hglued_horiz j' i' hi hj' z ⟨hz.2, hmid⟩)
  have hbox_cov : ∀ z ∈ openBox N, ∃ p : ℕ × ℕ, p.1 < K ∧ p.2 < K ∧ z ∈ Q p.1 p.2 := by
    intro z hz
    have hKh : (K : ℝ) * h = 2 * (N : ℝ) := by
      dsimp only [h]
      exact mul_div_cancel₀ _ hKpos.ne'
    have hcoord : ∀ x : ℝ, |x| < (N : ℝ) →
        ∃ i : ℕ, i < K ∧ -(N : ℝ) + i * h - h / 4 < x ∧ x < -(N : ℝ) + (i + 1) * h + h / 4 := by
      intro x hx
      have hx' := abs_lt.mp hx
      let t := (x + (N : ℝ)) / h
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hhpos.le
      have htK : t < (K : ℝ) := by
        dsimp only [t]
        rw [div_lt_iff₀ hhpos]
        linarith
      let i := Nat.floor t
      have hiK : i < K := by
        have hle : (i : ℝ) ≤ t := Nat.floor_le ht0
        exact_mod_cast (lt_of_le_of_lt hle htK)
      have hi1 : (i : ℝ) ≤ t := Nat.floor_le ht0
      have hi2 : t < (i : ℝ) + 1 := Nat.lt_floor_add_one t
      dsimp only [t] at hi1 hi2
      rw [le_div_iff₀ hhpos] at hi1
      rw [div_lt_iff₀ hhpos] at hi2
      exact ⟨i, hiK, by linarith, by linarith⟩
    rcases hcoord (z 0) hz.1 with ⟨i, hi, hix⟩
    rcases hcoord (z 1) hz.2 with ⟨j, hj, hjy⟩
    exact ⟨(i, j), hi, hj, hix, hjy⟩
  let F : Plane → Plane := fun z =>
    if hz : z ∈ openBox N then
      let p := Classical.choose (hbox_cov z hz)
      glued p.1 p.2 z
    else 0
  have hF_eq : ∀ i j, i < K → j < K → ∀ z ∈ Q i j ∩ openBox N, F z = glued i j z := by
    intro i j hi hj z hz
    simp only [F, dif_pos hz.2]
    let p := Classical.choose (hbox_cov z hz.2)
    have hp := Classical.choose_spec (hbox_cov z hz.2)
    exact hglued_agree p.1 p.2 i j hp.1 hp.2.1 hi hj z ⟨hp.2.2, hz.1⟩
  refine ⟨F, ?_, ?_⟩
  · intro z hz
    rcases hbox_cov z hz with ⟨⟨i, j⟩, hi, hj, hzQ⟩
    have hVopen : IsOpen (Q i j ∩ openBox N) := (hQopen i j).inter (isOpen_openBox N)
    have hcont : ContDiffAt ℝ ∞ (glued i j) z :=
      (hglued i j hi hj).1.contDiffAt ((hQopen i j).mem_nhds hzQ)
    have hcongr : F =ᶠ[nhds z] glued i j := by
      filter_upwards [hVopen.mem_nhds ⟨hzQ, hz⟩] with q hq
      exact hF_eq i j hi hj q hq
    exact (hcont.congr_of_eventuallyEq hcongr).contDiffWithinAt
  · intro z hz v w
    rcases hbox_cov z hz with ⟨⟨i, j⟩, hi, hj, hzQ⟩
    have hVopen : IsOpen (Q i j ∩ openBox N) := (hQopen i j).inter (isOpen_openBox N)
    have hcongr : F =ᶠ[nhds z] glued i j := by
      filter_upwards [hVopen.mem_nhds ⟨hzQ, hz⟩] with q hq
      exact hF_eq i j hi hj q hq
    rw [hcongr.fderiv_eq]
    exact (hglued i j hi hj).2 z hzQ v w

private lemma global_developing_map {g : MetricField}
    (hg : IsRiemannianMetricOn Uset g) (hflat : IsFlatOn Uset g) :
    ∃ F : Plane → Plane, ContDiff ℝ ∞ F ∧
      ∀ z v w : Plane, g (covMap z) (dCovMap z v) (dCovMap z w) =
        inner ℝ (fderiv ℝ F z v) (fderiv ℝ F z w) := by
  have hbox : ∀ N : ℕ, 1 ≤ N → ∃ F : Plane → Plane, IsPullback g (openBox N) F :=
    fun N hN => box_pullback_exists hg hflat N hN
  let Fraw : ℕ → Plane → Plane := fun N =>
    if h : 1 ≤ N then Classical.choose (hbox N h) else fun _ => 0
  have hFraw : ∀ N, 1 ≤ N → IsPullback g (openBox N) (Fraw N) := by
    intro N hN
    simp only [Fraw, dif_pos hN]
    exact Classical.choose_spec (hbox N hN)
  let F1 := Fraw 1
  have hF1 : IsPullback g (openBox 1) F1 := hFraw 1 le_rfl
  let Falign : ℕ → Plane → Plane := fun N =>
    alignPullback (openBox 1 ∩ openBox N) F1 (Fraw N)
  have hbox_sub : ∀ {M N : ℕ}, M ≤ N → openBox M ⊆ openBox N := by
    intro M N hMN z hz
    have hMN' : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
    exact ⟨lt_of_lt_of_le hz.1 hMN', lt_of_lt_of_le hz.2 hMN'⟩
  have hFalign : ∀ N, 1 ≤ N →
      IsPullback g (openBox N) (Falign N) ∧ ∀ z ∈ openBox 1, Falign N z = F1 z := by
    intro N hN
    have hinter : openBox 1 ∩ openBox N = openBox 1 := Set.inter_eq_left.mpr (hbox_sub hN)
    have hspec := alignPullback_spec hg (isOpen_openBox 1) (isOpen_openBox N)
      (by rw [hinter]; exact convex_openBox 1) hF1 (hFraw N hN)
    exact ⟨hspec.1, fun z hz => hspec.2 z ⟨hz, hbox_sub hN hz⟩⟩
  have hFalign_agree : ∀ M N, 1 ≤ M → M ≤ N → ∀ z ∈ openBox M, Falign N z = Falign M z := by
    intro M N hM hMN
    have hN : 1 ≤ N := le_trans hM hMN
    have hfM := (hFalign M hM).1
    have hfN := isPullback_mono (hFalign N hN).1 (hbox_sub hMN)
    rcases local_rigidity (isOpen_openBox M) (convex_openBox M) hfM.1 hfN.1
      (isPullback_pos hg hfM) (fun z hz v w => by rw [← hfM.2 z hz v w, ← hfN.2 z hz v w]) with
      ⟨A, b, _, hiso⟩
    refine isometry_eq_of_eqOn_open (isOpen_openBox 1) (hbox_sub hM)
      ⟨0, by simp [openBox]⟩
      (hfM.1.differentiableOn (by simp) |>.mono (hbox_sub hM))
      (fun z hz => isPullback_pos hg hfM z (hbox_sub hM hz))
      hiso ?_
    intro z hz
    rw [(hFalign N hN).2 z hz, (hFalign M hM).2 z hz]
  let idx : Plane → ℕ := fun z => Nat.floor (max |z 0| |z 1|) + 1
  have hidx_mem : ∀ z : Plane, z ∈ openBox (idx z) := by
    intro z
    have hlt := Nat.lt_floor_add_one (max |z 0| |z 1|)
    refine ⟨?_, ?_⟩
    · exact lt_of_le_of_lt (le_max_left _ _) (by exact_mod_cast hlt)
    · exact lt_of_le_of_lt (le_max_right _ _) (by exact_mod_cast hlt)
  let F : Plane → Plane := fun z => Falign (idx z) z
  have hF_eq : ∀ N, 1 ≤ N → ∀ z ∈ openBox N, F z = Falign N z := by
    intro N hN z hz
    dsimp only [F]
    by_cases hle : idx z ≤ N
    · exact (hFalign_agree (idx z) N (Nat.succ_le_succ (Nat.zero_le _)) hle z (hidx_mem z)).symm
    · have hge : N ≤ idx z := le_of_not_ge hle
      exact hFalign_agree N (idx z) hN hge z hz
  refine ⟨F, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    let N := idx z
    have hN : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
    have hcont : ContDiffAt ℝ ∞ (Falign N) z :=
      (hFalign N hN).1.1.contDiffAt ((isOpen_openBox N).mem_nhds (hidx_mem z))
    have hcongr : F =ᶠ[nhds z] Falign N := by
      filter_upwards [(isOpen_openBox N).mem_nhds (hidx_mem z)] with q hq
      exact hF_eq N hN q hq
    exact hcont.congr_of_eventuallyEq hcongr
  · intro z v w
    let N := idx z
    have hN : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
    have hcongr : F =ᶠ[nhds z] Falign N := by
      filter_upwards [(isOpen_openBox N).mem_nhds (hidx_mem z)] with q hq
      exact hF_eq N hN q hq
    rw [hcongr.fderiv_eq]
    exact (hFalign N hN).1.2 z (hidx_mem z) v w

/-! ### Section 4: Green's theorem on a rectangle and area-length contradiction -/

private lemma intervalIntegral_swap {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    ∫ s in a..b, ∫ t in c..d, f s t = ∫ t in c..d, ∫ s in a..b, f s t := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : MeasureTheory.Integrable (Function.uncurry f)
      ((MeasureTheory.volume.restrict (Set.Ioc a b)).prod
        (MeasureTheory.volume.restrict (Set.Ioc c d))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma hasDerivAt_mkP_left (s t : ℝ) : HasDerivAt (fun x => mkP x t) e0 s := by
  have h : HasDerivAt (fun x : ℝ => x • e0 + t • e1) ((1 : ℝ) • e0) s :=
    ((hasDerivAt_id s).smul_const e0).add_const (t • e1)
  rw [one_smul] at h
  exact h

private lemma hasDerivAt_mkP_right (s t : ℝ) : HasDerivAt (fun y => mkP s y) e1 t := by
  have h : HasDerivAt (fun y : ℝ => s • e0 + y • e1) ((1 : ℝ) • e1) t :=
    ((hasDerivAt_id t).smul_const e1).const_add (s • e0)
  rw [one_smul] at h
  exact h

private lemma abs_det2_vec_le (v w : Plane) : |v 0 * w 1 - v 1 * w 0| ≤ ‖v‖ * ‖w‖ := by
  have hsq : (v 0 * w 1 - v 1 * w 0) ^ 2 ≤ (‖v‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq, norm_sq_eq]
    nlinarith [sq_nonneg (v 0 * w 0 + v 1 * w 1)]
  have hnn : 0 ≤ ‖v‖ * ‖w‖ := by positivity
  nlinarith [sq_abs (v 0 * w 1 - v 1 * w 0)]

private lemma rotation_sub_norm_sq {A : Plane →L[ℝ] Plane} {c0 s0 : ℝ}
    (h0 : ∀ w : Plane, A w 0 = c0 * w 0 - s0 * w 1)
    (h1 : ∀ w : Plane, A w 1 = s0 * w 0 + c0 * w 1)
    (hcs : c0 ^ 2 + s0 ^ 2 = 1) (w : Plane) :
    ‖A w - w‖ ^ 2 = 2 * (1 - c0) * ‖w‖ ^ 2 := by
  rw [norm_sq_eq, norm_sq_eq]
  change (A w 0 - w 0) ^ 2 + (A w 1 - w 1) ^ 2 = _
  rw [h0 w, h1 w]
  linear_combination (w 0 ^ 2 + w 1 ^ 2) * hcs

private lemma area_integral_identity {F : Plane → Plane} (hF : ContDiff ℝ ∞ F)
    {A : Plane →L[ℝ] Plane}
    (hAorth : ∀ v w : Plane, inner ℝ (A v) (A w) = inner ℝ v w)
    (hAdet : det2 A = 1)
    (hper : ∀ z : Plane, F (z + mkP 0 (2 * Real.pi)) = A (F z))
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
        (F (mkP s₂ t) 0 * fderiv ℝ F (mkP s₂ t) e1 1 -
          F (mkP s₂ t) 1 * fderiv ℝ F (mkP s₂ t) e1 0)) -
    (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
        (F (mkP s₁ t) 0 * fderiv ℝ F (mkP s₁ t) e1 1 -
          F (mkP s₁ t) 1 * fderiv ℝ F (mkP s₁ t) e1 0)) =
      ∫ s in s₁..s₂, ∫ t in (0 : ℝ)..(2 * Real.pi), det2 (fderiv ℝ F (mkP s t)) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let u : Plane → ℝ := fun z => F z 0
  let v : Plane → ℝ := fun z => F z 1
  let us : Plane → ℝ := fun z => fderiv ℝ F z e0 0
  let vs : Plane → ℝ := fun z => fderiv ℝ F z e0 1
  let ut : Plane → ℝ := fun z => fderiv ℝ F z e1 0
  let vt : Plane → ℝ := fun z => fderiv ℝ F z e1 1
  let ust : Plane → ℝ := fun z => fderiv ℝ (fderiv ℝ F) z e0 e1 0
  let vst : Plane → ℝ := fun z => fderiv ℝ (fderiv ℝ F) z e0 e1 1
  let uts : Plane → ℝ := fun z => fderiv ℝ (fderiv ℝ F) z e1 e0 0
  let vts : Plane → ℝ := fun z => fderiv ℝ (fderiv ℝ F) z e1 e0 1
  have hF1 : ContDiff ℝ ∞ (fderiv ℝ F) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (hF.contDiffAt).fderiv_right (by simp)
  have hF2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ F)) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (hF1.contDiffAt).fderiv_right (by simp)
  have hsym_u : ∀ z, ust z = uts z := fun z => by
    have h := ((hF.contDiffAt (x := z)).isSymmSndFDerivAt two_le_infty).eq e0 e1
    exact congrArg (fun p : Plane => p 0) h
  have hsym_v : ∀ z, vst z = vts z := fun z => by
    have h := ((hF.contDiffAt (x := z)).isSymmSndFDerivAt two_le_infty).eq e0 e1
    exact congrArg (fun p : Plane => p 1) h
  let P : Plane → ℝ := fun z => u z * vt z - v z * ut z
  let Q : Plane → ℝ := fun z => u z * vs z - v z * us z
  let Ps : Plane → ℝ := fun z => us z * vt z + u z * vst z - (vs z * ut z + v z * ust z)
  let Qt : Plane → ℝ := fun z => ut z * vs z + u z * vts z - (vt z * us z + v z * uts z)
  have hPs_deriv : ∀ s t, HasDerivAt (fun x => P (mkP x t)) (Ps (mkP s t)) s := by
    intro s t
    let z := mkP s t
    have hz : HasDerivAt (fun x => mkP x t) e0 s := hasDerivAt_mkP_left s t
    have hF_d : HasDerivAt (fun x => F (mkP x t)) (fderiv ℝ F z e0) s :=
      (hF.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt s hz
    have hDF_d : HasDerivAt (fun x => fderiv ℝ F (mkP x t)) (fderiv ℝ (fderiv ℝ F) z e0) s :=
      (hF1.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt s hz
    have hu_d : HasDerivAt (fun x => u (mkP x t)) (us z) s := proj0.hasFDerivAt.comp_hasDerivAt s hF_d
    have hv_d : HasDerivAt (fun x => v (mkP x t)) (vs z) s := proj1.hasFDerivAt.comp_hasDerivAt s hF_d
    have hut_d : HasDerivAt (fun x => ut (mkP x t)) (ust z) s :=
      (proj0.comp (ContinuousLinearMap.apply ℝ Plane e1)).hasFDerivAt.comp_hasDerivAt s hDF_d
    have hvt_d : HasDerivAt (fun x => vt (mkP x t)) (vst z) s :=
      (proj1.comp (ContinuousLinearMap.apply ℝ Plane e1)).hasFDerivAt.comp_hasDerivAt s hDF_d
    exact (hu_d.mul hvt_d).sub (hv_d.mul hut_d)
  have hQt_deriv : ∀ s t, HasDerivAt (fun y => Q (mkP s y)) (Qt (mkP s t)) t := by
    intro s t
    let z := mkP s t
    have hz : HasDerivAt (fun y => mkP s y) e1 t := hasDerivAt_mkP_right s t
    have hF_d : HasDerivAt (fun y => F (mkP s y)) (fderiv ℝ F z e1) t :=
      (hF.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt t hz
    have hDF_d : HasDerivAt (fun y => fderiv ℝ F (mkP s y)) (fderiv ℝ (fderiv ℝ F) z e1) t :=
      (hF1.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt t hz
    have hu_d : HasDerivAt (fun y => u (mkP s y)) (ut z) t := proj0.hasFDerivAt.comp_hasDerivAt t hF_d
    have hv_d : HasDerivAt (fun y => v (mkP s y)) (vt z) t := proj1.hasFDerivAt.comp_hasDerivAt t hF_d
    have hus_d : HasDerivAt (fun y => us (mkP s y)) (uts z) t :=
      (proj0.comp (ContinuousLinearMap.apply ℝ Plane e0)).hasFDerivAt.comp_hasDerivAt t hDF_d
    have hvs_d : HasDerivAt (fun y => vs (mkP s y)) (vts z) t :=
      (proj1.comp (ContinuousLinearMap.apply ℝ Plane e0)).hasFDerivAt.comp_hasDerivAt t hDF_d
    exact (hu_d.mul hvs_d).sub (hv_d.mul hus_d)
  have hmkP_cont : Continuous (fun p : ℝ × ℝ => mkP p.1 p.2) :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hPs_cont : Continuous Ps := by
    have h1 : Continuous u := proj0.continuous.comp hF.continuous
    have h2 : Continuous v := proj1.continuous.comp hF.continuous
    have h3 : Continuous us :=
      (proj0.comp (ContinuousLinearMap.apply ℝ Plane e0)).continuous.comp hF1.continuous
    have h4 : Continuous vs :=
      (proj1.comp (ContinuousLinearMap.apply ℝ Plane e0)).continuous.comp hF1.continuous
    have h5 : Continuous ut :=
      (proj0.comp (ContinuousLinearMap.apply ℝ Plane e1)).continuous.comp hF1.continuous
    have h6 : Continuous vt :=
      (proj1.comp (ContinuousLinearMap.apply ℝ Plane e1)).continuous.comp hF1.continuous
    have h7 : Continuous ust :=
      (proj0.comp ((ContinuousLinearMap.apply ℝ Plane e1).comp
        (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] Plane) e0))).continuous.comp hF2.continuous
    have h8 : Continuous vst :=
      (proj1.comp ((ContinuousLinearMap.apply ℝ Plane e1).comp
        (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] Plane) e0))).continuous.comp hF2.continuous
    exact ((h3.mul h6).add (h1.mul h8)).sub ((h4.mul h5).add (h2.mul h7))
  have hQt_cont : Continuous Qt := by
    have h1 : Continuous u := proj0.continuous.comp hF.continuous
    have h2 : Continuous v := proj1.continuous.comp hF.continuous
    have h3 : Continuous us :=
      (proj0.comp (ContinuousLinearMap.apply ℝ Plane e0)).continuous.comp hF1.continuous
    have h4 : Continuous vs :=
      (proj1.comp (ContinuousLinearMap.apply ℝ Plane e0)).continuous.comp hF1.continuous
    have h5 : Continuous ut :=
      (proj0.comp (ContinuousLinearMap.apply ℝ Plane e1)).continuous.comp hF1.continuous
    have h6 : Continuous vt :=
      (proj1.comp (ContinuousLinearMap.apply ℝ Plane e1)).continuous.comp hF1.continuous
    have h7 : Continuous uts :=
      (proj0.comp ((ContinuousLinearMap.apply ℝ Plane e0).comp
        (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] Plane) e1))).continuous.comp hF2.continuous
    have h8 : Continuous vts :=
      (proj1.comp ((ContinuousLinearMap.apply ℝ Plane e0).comp
        (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] Plane) e1))).continuous.comp hF2.continuous
    exact ((h5.mul h4).add (h1.mul h8)).sub ((h6.mul h3).add (h2.mul h7))
  have hP_cont : Continuous P := by
    have h1 : Continuous u := proj0.continuous.comp hF.continuous
    have h2 : Continuous v := proj1.continuous.comp hF.continuous
    have h5 : Continuous ut :=
      (proj0.comp (ContinuousLinearMap.apply ℝ Plane e1)).continuous.comp hF1.continuous
    have h6 : Continuous vt :=
      (proj1.comp (ContinuousLinearMap.apply ℝ Plane e1)).continuous.comp hF1.continuous
    exact (h1.mul h6).sub (h2.mul h5)
  have hQ_per : ∀ s : ℝ, Q (mkP s (2 * Real.pi)) = Q (mkP s 0) := by
    intro s
    have hadd : mkP s (2 * Real.pi) = mkP s 0 + mkP 0 (2 * Real.pi) := by
      apply plane_ext <;> simp
    have hF_per : F (mkP s (2 * Real.pi)) = A (F (mkP s 0)) := by
      rw [hadd, hper]
    have hDF_per : fderiv ℝ F (mkP s (2 * Real.pi)) e0 = A (fderiv ℝ F (mkP s 0) e0) := by
      have hshift : HasFDerivAt (fun z => F (z + mkP 0 (2 * Real.pi)))
          (fderiv ℝ F (mkP s (2 * Real.pi))) (mkP s 0) := by
        have h1 : HasFDerivAt (fun z => z + mkP 0 (2 * Real.pi))
            (ContinuousLinearMap.id ℝ Plane) (mkP s 0) :=
          (hasFDerivAt_id (mkP s 0)).add_const (mkP 0 (2 * Real.pi))
        have h2 := (hF.differentiable (by simp) (mkP s 0 + mkP 0 (2 * Real.pi))).hasFDerivAt.comp (mkP s 0) h1
        rw [← hadd, ContinuousLinearMap.comp_id] at h2
        exact h2
      have hA_d : HasFDerivAt (fun z => A (F z)) (A.comp (fderiv ℝ F (mkP s 0))) (mkP s 0) :=
        A.hasFDerivAt.comp (mkP s 0) (hF.differentiable (by simp) (mkP s 0)).hasFDerivAt
      have heq_fn : (fun z => F (z + mkP 0 (2 * Real.pi))) = fun z => A (F z) := funext hper
      rw [heq_fn] at hshift
      exact congrArg (fun L => L e0) (hshift.unique hA_d)
    rcases orth_rotation_entries hAorth hAdet with ⟨h11, h10, hsq⟩
    have hA_apply : ∀ w : Plane,
        A w 0 = A e0 0 * w 0 - A e0 1 * w 1 ∧ A w 1 = A e0 1 * w 0 + A e0 0 * w 1 := by
      intro w
      have hw := apply_eq_basis A w
      constructor
      · rw [hw]; simp [h10]; ring
      · rw [hw]; simp [h11]; ring
    dsimp only [Q, u, v, us, vs]
    rw [hF_per, hDF_per, (hA_apply (F (mkP s 0))).1, (hA_apply (F (mkP s 0))).2,
      (hA_apply (fderiv ℝ F (mkP s 0) e0)).1, (hA_apply (fderiv ℝ F (mkP s 0) e0)).2]
    linear_combination
      (F (mkP s 0) 0 * fderiv ℝ F (mkP s 0) e0 1 - F (mkP s 0) 1 * fderiv ℝ F (mkP s 0) e0 0) * hsq
  have hident : ∀ z : Plane, 2 * det2 (fderiv ℝ F z) = Ps z - Qt z := by
    intro z
    dsimp only [Ps, Qt, det2, u, v, us, vs, ut, vt]
    rw [hsym_u z, hsym_v z]
    ring
  have hInt1 : ∫ s in s₁..s₂, ∫ t in (0 : ℝ)..(2 * Real.pi), Ps (mkP s t) =
      (∫ t in (0 : ℝ)..(2 * Real.pi), P (mkP s₂ t)) -
      (∫ t in (0 : ℝ)..(2 * Real.pi), P (mkP s₁ t)) := by
    rw [intervalIntegral_swap (f := fun s t => Ps (mkP s t)) hs h2pi (hPs_cont.comp hmkP_cont)]
    have hinner : ∀ t : ℝ, ∫ s in s₁..s₂, Ps (mkP s t) = P (mkP s₂ t) - P (mkP s₁ t) := by
      intro t
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hPs_deriv s t)
        ((hPs_cont.comp (hmkP_cont.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)
    simp_rw [hinner]
    exact intervalIntegral.integral_sub
      ((hP_cont.comp (hmkP_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
      ((hP_cont.comp (hmkP_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
  have hInt2 : ∫ s in s₁..s₂, ∫ t in (0 : ℝ)..(2 * Real.pi), Qt (mkP s t) = 0 := by
    have hinner : ∀ s : ℝ, ∫ t in (0 : ℝ)..(2 * Real.pi), Qt (mkP s t) = 0 := by
      intro s
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hQt_deriv s t)
        ((hQt_cont.comp (hmkP_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _),
        hQ_per s, sub_self]
    simp_rw [hinner]
    simp
  have hInt_sum :
      ∫ s in s₁..s₂, ∫ t in (0 : ℝ)..(2 * Real.pi), 2 * det2 (fderiv ℝ F (mkP s t)) =
      (∫ s in s₁..s₂, ∫ t in (0 : ℝ)..(2 * Real.pi), Ps (mkP s t)) -
      (∫ s in s₁..s₂, ∫ t in (0 : ℝ)..(2 * Real.pi), Qt (mkP s t)) := by
    have hinner : ∀ s : ℝ,
        ∫ t in (0 : ℝ)..(2 * Real.pi), 2 * det2 (fderiv ℝ F (mkP s t)) =
        (∫ t in (0 : ℝ)..(2 * Real.pi), Ps (mkP s t)) -
        (∫ t in (0 : ℝ)..(2 * Real.pi), Qt (mkP s t)) := by
      intro s
      simp_rw [hident]
      exact intervalIntegral.integral_sub
        ((hPs_cont.comp (hmkP_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
        ((hQt_cont.comp (hmkP_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    simp_rw [hinner]
    have hcont_Ps_int : Continuous (fun s => ∫ t in (0 : ℝ)..(2 * Real.pi), Ps (mkP s t)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s t => Ps (mkP s t)) (hPs_cont.comp hmkP_cont) 0 (2 * Real.pi)
    have hcont_Qt_int : Continuous (fun s => ∫ t in (0 : ℝ)..(2 * Real.pi), Qt (mkP s t)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s t => Qt (mkP s t)) (hQt_cont.comp hmkP_cont) 0 (2 * Real.pi)
    exact intervalIntegral.integral_sub (hcont_Ps_int.intervalIntegrable _ _)
      (hcont_Qt_int.intervalIntegrable _ _)
  have hfactor :
      ∫ s in s₁..s₂, ∫ t in (0 : ℝ)..(2 * Real.pi), 2 * det2 (fderiv ℝ F (mkP s t)) =
      2 * ∫ s in s₁..s₂, ∫ t in (0 : ℝ)..(2 * Real.pi), det2 (fderiv ℝ F (mkP s t)) := by
    simp_rw [intervalIntegral.integral_const_mul]
  rw [hInt1, hInt2, sub_zero, hfactor] at hInt_sum
  change (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(2 * Real.pi), P (mkP s₂ t)) -
    (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(2 * Real.pi), P (mkP s₁ t)) = _
  linarith

private lemma area_contradiction {F : Plane → Plane} (hF : ContDiff ℝ ∞ F)
    {A : Plane →L[ℝ] Plane}
    (hAorth : ∀ v w : Plane, inner ℝ (A v) (A w) = inner ℝ v w)
    (hAdet : det2 A = 1)
    (hper : ∀ z : Plane, F (z + mkP 0 (2 * Real.pi)) = A (F z))
    (hJpos : ∀ z : Plane, 0 < det2 (fderiv ℝ F z))
    {C : ℝ} (hC : 0 ≤ C)
    (hIbound : ∀ s : ℝ,
      |(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (F (mkP s t) 0 * fderiv ℝ F (mkP s t) e1 1 -
          F (mkP s t) 1 * fderiv ℝ F (mkP s t) e1 0)| ≤
        C * (2 * Real.pi / (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)) ^ 2) :
    False := by
  have hF1 : ContDiff ℝ ∞ (fderiv ℝ F) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (hF.contDiffAt).fderiv_right (by simp)
  have hmkP_cont : Continuous (fun p : ℝ × ℝ => mkP p.1 p.2) :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hJcont : Continuous (fun p : ℝ × ℝ => det2 (fderiv ℝ F (mkP p.1 p.2))) :=
    continuous_det2.comp (hF1.continuous.comp hmkP_cont)
  let Krect : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 (2 * Real.pi)
  have hKne : Krect.Nonempty := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by positivity⟩⟩
  have hKcomp : IsCompact Krect := isCompact_Icc.prod isCompact_Icc
  rcases hKcomp.exists_isMinOn hKne hJcont.continuousOn with ⟨p0, hp0, hmin⟩
  let m := det2 (fderiv ℝ F (mkP p0.1 p0.2))
  have hmpos : 0 < m := hJpos (mkP p0.1 p0.2)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let Jint : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..(2 * Real.pi), det2 (fderiv ℝ F (mkP s t))
  have hJint_cont : Continuous Jint :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJcont 0 (2 * Real.pi)
  have hJint_nonneg : ∀ s : ℝ, 0 ≤ Jint s := fun s =>
    intervalIntegral.integral_nonneg h2pi.le fun t _ => (hJpos (mkP s t)).le
  have hJint_ge : ∀ s ∈ Set.Icc (0 : ℝ) 1, 2 * Real.pi * m ≤ Jint s := by
    intro s hs
    have hmono := intervalIntegral.integral_mono_on h2pi.le
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      ((hJcont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      (fun t ht => hmin ⟨hs, ht⟩)
    simpa [Jint, mul_comm] using hmono
  have h01 : 2 * Real.pi * m ≤ ∫ s in (0 : ℝ)..1, Jint s := by
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (hJint_cont.intervalIntegrable _ _)
      hJint_ge
    simpa using hmono
  have hlower : ∀ s : ℝ, 1 ≤ s → 2 * Real.pi * m ≤ ∫ r in (-s)..s, Jint r := by
    intro s hs1
    have h1 : ∫ r in (-s)..s, Jint r =
        (∫ r in (-s)..(0 : ℝ), Jint r) + (∫ r in (0 : ℝ)..s, Jint r) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hJint_cont.intervalIntegrable _ _) (hJint_cont.intervalIntegrable _ _)).symm
    have h2 : ∫ r in (0 : ℝ)..s, Jint r =
        (∫ r in (0 : ℝ)..1, Jint r) + (∫ r in (1 : ℝ)..s, Jint r) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hJint_cont.intervalIntegrable _ _) (hJint_cont.intervalIntegrable _ _)).symm
    have ha : 0 ≤ ∫ r in (-s)..(0 : ℝ), Jint r :=
      intervalIntegral.integral_nonneg (by linarith) fun r _ => hJint_nonneg r
    have hb : 0 ≤ ∫ r in (1 : ℝ)..s, Jint r :=
      intervalIntegral.integral_nonneg hs1 fun r _ => hJint_nonneg r
    linarith
  let M : ℝ := max 1 (Real.sqrt (2 * (C + 1) * (2 * Real.pi) / m) + 1)
  have hMge1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hMge1
  let s : ℝ := max 1 (Real.log M)
  have hs1 : 1 ≤ s := le_max_left _ _
  have hsexp : M ≤ Real.exp s := by
    calc M = Real.exp (Real.log M) := (Real.exp_log hMpos).symm
      _ ≤ Real.exp s := Real.exp_le_exp.mpr (le_max_right _ _)
  have hid := area_integral_identity hF hAorth hAdet hper (show -s ≤ s by linarith)
  have hlow := hlower s hs1
  have hbd_pos := hIbound s
  have hbd_neg := hIbound (-s)
  have heven : Real.exp (-s) ^ 2 + (Real.exp (-s) ^ 2)⁻¹ =
      Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹ := by
    rw [Real.exp_neg, inv_pow, inv_inv, add_comm]
  rw [heven] at hbd_neg
  have hupper : ∫ r in (-s)..s, Jint r ≤
      2 * C * (2 * Real.pi / (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)) ^ 2 := by
    have h1 := abs_le.mp hbd_pos
    have h2 := abs_le.mp hbd_neg
    linarith
  have hdenom : M ^ 2 < Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹ := by
    have h1 : M ^ 2 ≤ Real.exp s ^ 2 := by nlinarith
    have h2 : 0 < (Real.exp s ^ 2)⁻¹ := by positivity
    linarith
  have hfrac : 2 * Real.pi / (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹) < 2 * Real.pi / M ^ 2 :=
    div_lt_div_of_pos_left h2pi (by positivity) hdenom
  have hMsq : 2 * (C + 1) * (2 * Real.pi) / m < M ^ 2 := by
    have hsq1 : Real.sqrt (2 * (C + 1) * (2 * Real.pi) / m) + 1 ≤ M := le_max_right _ _
    have hnonneg : 0 ≤ 2 * (C + 1) * (2 * Real.pi) / m := by positivity
    have hrt : 0 ≤ Real.sqrt (2 * (C + 1) * (2 * Real.pi) / m) := Real.sqrt_nonneg _
    have hsq2 : 2 * (C + 1) * (2 * Real.pi) / m <
        (Real.sqrt (2 * (C + 1) * (2 * Real.pi) / m) + 1) ^ 2 := by
      nlinarith [Real.sq_sqrt hnonneg]
    nlinarith
  have hM4 : 2 * C * (2 * Real.pi / M ^ 2) ^ 2 < 2 * Real.pi * m := by
    have h1 : 2 * (C + 1) * (2 * Real.pi) < M ^ 2 * m := by
      rwa [div_lt_iff₀ hmpos] at hMsq
    have hM2ge1 : 1 ≤ M ^ 2 := by nlinarith
    have hM2le4 : M ^ 2 ≤ M ^ 4 := by
      have : M ^ 4 = M ^ 2 * M ^ 2 := by ring
      rw [this]
      nlinarith
    have h1' : 2 * C * (2 * Real.pi) < M ^ 4 * m := by
      have hC1 : 2 * C * (2 * Real.pi) < 2 * (C + 1) * (2 * Real.pi) := by linarith
      have hMle : M ^ 2 * m ≤ M ^ 4 * m := mul_le_mul_of_nonneg_right hM2le4 hmpos.le
      linarith
    have hM4_pos : 0 < M ^ 4 := by positivity
    have hrew : 2 * C * (2 * Real.pi / M ^ 2) ^ 2 = 2 * C * (2 * Real.pi) ^ 2 / M ^ 4 := by
      field_simp
    rw [hrew, div_lt_iff₀ hM4_pos]
    have hmul := mul_lt_mul_of_pos_left h1' h2pi
    linarith
  have hsq_le : (2 * Real.pi / (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)) ^ 2 ≤
      (2 * Real.pi / M ^ 2) ^ 2 := by
    have h0 : 0 ≤ 2 * Real.pi / (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹) := by positivity
    exact pow_le_pow_left₀ h0 hfrac.le 2
  have hfinal : 2 * C * (2 * Real.pi / (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)) ^ 2 ≤
      2 * C * (2 * Real.pi / M ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq_le (by linarith)
  linarith

private lemma disproof_core (g : MetricField)
    (hg : IsRiemannianMetricOn Uset g) (hflat : IsFlatOn Uset g)
    (hunit : ∀ p ∈ Uset, g p (Xfield p) (Xfield p) = 1) : False := by
  rcases global_developing_map hg hflat with ⟨F0, hF0, hF0_pb⟩
  have hF0_1 : ContDiff ℝ ∞ (fderiv ℝ F0) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (hF0.contDiffAt).fderiv_right (by simp)
  have hF0_det_ne : ∀ z : Plane, det2 (fderiv ℝ F0 z) ≠ 0 := by
    intro z
    refine det2_ne_zero_of_pos fun v hv => ?_
    rw [← hF0_pb z v v]
    exact (hg.2 (covMap z) (covMap_mem_Uset z)).2 (dCovMap z v) (dCovMap_ne_zero hv)
  have hF0_sign : (∀ z : Plane, 0 < det2 (fderiv ℝ F0 z)) ∨
      (∀ z : Plane, det2 (fderiv ℝ F0 z) < 0) := by
    by_cases h0 : 0 < det2 (fderiv ℝ F0 0)
    · left
      intro z
      by_contra hle
      push Not at hle
      have hlt : det2 (fderiv ℝ F0 z) < 0 := lt_of_le_of_ne hle (hF0_det_ne z)
      have hcont : Continuous (fun q => det2 (fderiv ℝ F0 q)) :=
        continuous_det2.comp hF0_1.continuous
      have h0mem : (0 : ℝ) ∈ Set.Icc (det2 (fderiv ℝ F0 z)) (det2 (fderiv ℝ F0 0)) :=
        ⟨hlt.le, h0.le⟩
      rcases isPreconnected_univ.intermediate_value (Set.mem_univ z) (Set.mem_univ 0)
        hcont.continuousOn h0mem with ⟨w, _, hw⟩
      exact hF0_det_ne w hw
    · right
      have h0lt : det2 (fderiv ℝ F0 0) < 0 := lt_of_le_of_ne (not_lt.mp h0) (hF0_det_ne 0)
      intro z
      by_contra hge
      push Not at hge
      have hgt : 0 < det2 (fderiv ℝ F0 z) := lt_of_le_of_ne hge (hF0_det_ne z).symm
      have hcont : Continuous (fun q => det2 (fderiv ℝ F0 q)) :=
        continuous_det2.comp hF0_1.continuous
      have h0mem : (0 : ℝ) ∈ Set.Icc (det2 (fderiv ℝ F0 0)) (det2 (fderiv ℝ F0 z)) :=
        ⟨h0lt.le, hgt.le⟩
      rcases isPreconnected_univ.intermediate_value (Set.mem_univ 0) (Set.mem_univ z)
        hcont.continuousOn h0mem with ⟨w, _, hw⟩
      exact hF0_det_ne w hw
  have hex_pos : ∃ F : Plane → Plane, ContDiff ℝ ∞ F ∧
      (∀ z v w : Plane, g (covMap z) (dCovMap z v) (dCovMap z w) =
        inner ℝ (fderiv ℝ F z v) (fderiv ℝ F z w)) ∧
      (∀ z : Plane, 0 < det2 (fderiv ℝ F z)) := by
    rcases hF0_sign with hpos | hneg
    · exact ⟨F0, hF0, hF0_pb, hpos⟩
    · let R : Plane →L[ℝ] Plane := proj0.smulRight e0 - proj1.smulRight e1
      have hRorth : ∀ v w : Plane, inner ℝ (R v) (R w) = inner ℝ v w := by
        intro v w
        rw [inner_eq, inner_eq]
        simp [R]
      have hRdet : det2 R = -1 := by simp [det2, R]
      refine ⟨fun z => R (F0 z), R.contDiff.comp hF0, ?_, ?_⟩
      · intro z v w
        have hfd : HasFDerivAt (fun q => R (F0 q)) (R.comp (fderiv ℝ F0 z)) z :=
          R.hasFDerivAt.comp z (hF0.differentiable (by simp) z).hasFDerivAt
        rw [hfd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          hRorth, hF0_pb]
      · intro z
        have hfd : HasFDerivAt (fun q => R (F0 q)) (R.comp (fderiv ℝ F0 z)) z :=
          R.hasFDerivAt.comp z (hF0.differentiable (by simp) z).hasFDerivAt
        rw [hfd.fderiv, det2_comp, hRdet]
        linarith [hneg z]
  rcases hex_pos with ⟨F, hF, hF_pb, hJpos⟩
  let shift : Plane → Plane := fun z => z + mkP 0 (2 * Real.pi)
  have hshift_fd : ∀ z : Plane, HasFDerivAt shift (ContinuousLinearMap.id ℝ Plane) z := fun z =>
    (hasFDerivAt_id z).add_const (mkP 0 (2 * Real.pi))
  have hFs_pb : ∀ z v w : Plane,
      inner ℝ (fderiv ℝ F z v) (fderiv ℝ F z w) =
        inner ℝ (fderiv ℝ (F ∘ shift) z v) (fderiv ℝ (F ∘ shift) z w) := by
    intro z v w
    have hcomp := (hF.differentiable (by simp) (shift z)).hasFDerivAt.comp z (hshift_fd z)
    rw [ContinuousLinearMap.comp_id] at hcomp
    rw [hcomp.fderiv, ← hF_pb z v w, ← hF_pb (shift z) v w]
    have hcov : covMap (shift z) = covMap z := covMap_periodic z
    have hdcov : dCovMap (shift z) = dCovMap z := by
      ext u i
      simp [dCovMap, hcov]
    rw [hcov, hdcov]
  have hFs_cd : ContDiff ℝ ∞ (F ∘ shift) :=
    hF.comp (contDiff_id.add contDiff_const)
  rcases local_rigidity isOpen_univ convex_univ hF.contDiffOn hFs_cd.contDiffOn
    (fun z _ v hv => by
      rw [← hF_pb z v v]
      exact (hg.2 (covMap z) (covMap_mem_Uset z)).2 (dCovMap z v) (dCovMap_ne_zero hv))
    (fun z _ v w => hFs_pb z v w) with ⟨A, b, hAorth, hhol⟩
  have hhol' : ∀ z : Plane, F (z + mkP 0 (2 * Real.pi)) = A (F z) + b :=
    fun z => hhol z (Set.mem_univ z)
  have hAdet : det2 A = 1 := by
    have h1 : HasFDerivAt (F ∘ shift) (fderiv ℝ F (shift 0)) 0 := by
      simpa using (hF.differentiable (by simp) (shift 0)).hasFDerivAt.comp 0 (hshift_fd 0)
    have h2 : HasFDerivAt (fun z => A (F z) + b) (A.comp (fderiv ℝ F 0)) 0 :=
      (A.hasFDerivAt.comp 0 (hF.differentiable (by simp) 0).hasFDerivAt).add_const b
    have heq_fn : F ∘ shift = fun z => A (F z) + b := funext hhol'
    rw [heq_fn] at h1
    have hfd_eq := h1.unique h2
    have hd := congrArg det2 hfd_eq
    rw [det2_comp] at hd
    have hposA : 0 < det2 A := by
      have h0 := hJpos 0
      have hs0 := hJpos (shift 0)
      nlinarith
    have hsq := det2_sq_eq_one_of_orth hAorth
    nlinarith
  have hspeed : ∀ s t : ℝ,
      ‖fderiv ℝ F (mkP s t) e1‖ = (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)⁻¹ := by
    intro s t
    have hsq : ‖fderiv ℝ F (mkP s t) e1‖ ^ 2 = ((Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)⁻¹) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← hF_pb (mkP s t) e1 e1, dCovMap_e1 (mkP s t)]
      simp only [mkP_zero, map_smul, smul_apply, smul_eq_mul,
        hunit (covMap (mkP s t)) (covMap_mem_Uset _)]
      ring
    have hnn1 : 0 ≤ ‖fderiv ℝ F (mkP s t) e1‖ := norm_nonneg _
    have hnn2 : 0 ≤ (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)⁻¹ := by positivity
    nlinarith
  have hchord : ∀ s t : ℝ, t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) →
      ‖F (mkP s t) - F (mkP s 0)‖ ≤ 2 * Real.pi / (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹) := by
    intro s t ht
    have hd : ∀ y : ℝ, HasDerivAt (fun r => F (mkP s r)) (fderiv ℝ F (mkP s y) e1) y := fun y =>
      (hF.differentiable (by simp) (mkP s y)).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_mkP_right s y)
    have hlip := (convex_Icc (0 : ℝ) (2 * Real.pi)).norm_image_sub_le_of_norm_deriv_le
      (fun y _ => (hd y).differentiableAt)
      (fun y _ => by rw [(hd y).deriv, hspeed s y])
      (⟨le_rfl, by positivity⟩ : (0 : ℝ) ∈ Set.Icc 0 (2 * Real.pi)) ht
    have hsub : ‖t - 0‖ ≤ 2 * Real.pi := by
      rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2
    have hsp_nn : 0 ≤ (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)⁻¹ := by positivity
    calc ‖F (mkP s t) - F (mkP s 0)‖
        ≤ (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)⁻¹ * ‖t - 0‖ := hlip
      _ ≤ (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)⁻¹ * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_left hsub hsp_nn
      _ = 2 * Real.pi / (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹) := by ring
  rcases orth_rotation_entries hAorth hAdet with ⟨hA11, hA10, hAsq⟩
  by_cases hc1 : A e0 0 = 1
  · have hs0 : A e0 1 = 0 := by nlinarith
    have hAid : A = ContinuousLinearMap.id ℝ Plane := by
      ext v i
      rw [apply_eq_basis A v]
      fin_cases i <;> simp [hA11, hA10, hc1, hs0]
    by_cases hb0 : b = 0
    · have hper : ∀ z : Plane, F (z + mkP 0 (2 * Real.pi)) = A (F z) := by
        intro z
        rw [hhol' z, hb0, add_zero]
      refine area_contradiction hF hAorth hAdet hper hJpos (C := 1) zero_le_one ?_
      intro s
      have hF_loop : F (mkP s (2 * Real.pi)) = F (mkP s 0) := by
        have hadd : mkP s (2 * Real.pi) = mkP s 0 + mkP 0 (2 * Real.pi) := by
          apply plane_ext <;> simp
        rw [hadd, hper, hAid, ContinuousLinearMap.id_apply]
      have hderiv_u : ∀ t, HasDerivAt (fun r => F (mkP s r) 0) (fderiv ℝ F (mkP s t) e1 0) t :=
        fun t => proj0.hasFDerivAt.comp_hasDerivAt t
          ((hF.differentiable (by simp) (mkP s t)).hasFDerivAt.comp_hasDerivAt t
            (hasDerivAt_mkP_right s t))
      have hderiv_v : ∀ t, HasDerivAt (fun r => F (mkP s r) 1) (fderiv ℝ F (mkP s t) e1 1) t :=
        fun t => proj1.hasFDerivAt.comp_hasDerivAt t
          ((hF.differentiable (by simp) (mkP s t)).hasFDerivAt.comp_hasDerivAt t
            (hasDerivAt_mkP_right s t))
      have hF1 : ContDiff ℝ ∞ (fderiv ℝ F) := by
        rw [contDiff_iff_contDiffAt]
        intro z
        exact (hF.contDiffAt).fderiv_right (by simp)
      have hmkP_r : Continuous (fun t => mkP s t) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hut_c : Continuous (fun t => fderiv ℝ F (mkP s t) e1 0) :=
        (proj0.comp (ContinuousLinearMap.apply ℝ Plane e1)).continuous.comp (hF1.continuous.comp hmkP_r)
      have hvt_c : Continuous (fun t => fderiv ℝ F (mkP s t) e1 1) :=
        (proj1.comp (ContinuousLinearMap.apply ℝ Plane e1)).continuous.comp (hF1.continuous.comp hmkP_r)
      have hint_ut : ∫ t in (0 : ℝ)..(2 * Real.pi), fderiv ℝ F (mkP s t) e1 0 = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv_u t)
          (hut_c.intervalIntegrable _ _), hF_loop, sub_self]
      have hint_vt : ∫ t in (0 : ℝ)..(2 * Real.pi), fderiv ℝ F (mkP s t) e1 1 = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv_v t)
          (hvt_c.intervalIntegrable _ _), hF_loop, sub_self]
      have hshift_int :
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            (F (mkP s t) 0 * fderiv ℝ F (mkP s t) e1 1 -
              F (mkP s t) 1 * fderiv ℝ F (mkP s t) e1 0) =
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            ((F (mkP s t) 0 - F (mkP s 0) 0) * fderiv ℝ F (mkP s t) e1 1 -
              (F (mkP s t) 1 - F (mkP s 0) 1) * fderiv ℝ F (mkP s t) e1 0) := by
        have hrew : (fun t =>
            (F (mkP s t) 0 - F (mkP s 0) 0) * fderiv ℝ F (mkP s t) e1 1 -
              (F (mkP s t) 1 - F (mkP s 0) 1) * fderiv ℝ F (mkP s t) e1 0) =
            fun t => (F (mkP s t) 0 * fderiv ℝ F (mkP s t) e1 1 -
              F (mkP s t) 1 * fderiv ℝ F (mkP s t) e1 0) -
              (F (mkP s 0) 0 * fderiv ℝ F (mkP s t) e1 1 -
                F (mkP s 0) 1 * fderiv ℝ F (mkP s t) e1 0) := by
          funext t; ring
        symm
        rw [hrew, intervalIntegral.integral_sub]
        · rw [intervalIntegral.integral_sub (hvt_c.const_mul _ |>.intervalIntegrable _ _)
            (hut_c.const_mul _ |>.intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            hint_vt, hint_ut]
          ring
        · exact (((proj0.continuous.comp (hF.continuous.comp hmkP_r)).mul hvt_c).sub
            ((proj1.continuous.comp (hF.continuous.comp hmkP_r)).mul hut_c)).intervalIntegrable _ _
        · exact ((hvt_c.const_mul _).sub (hut_c.const_mul _)).intervalIntegrable _ _
      rw [hshift_int]
      have hbound_pt : ∀ t ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
          ‖(F (mkP s t) 0 - F (mkP s 0) 0) * fderiv ℝ F (mkP s t) e1 1 -
            (F (mkP s t) 1 - F (mkP s 0) 1) * fderiv ℝ F (mkP s t) e1 0‖ ≤
          (2 * Real.pi / (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)) *
            (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)⁻¹ := by
        intro t ht
        have ht' : t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          rw [Set.uIoc_of_le (by positivity)] at ht
          exact ⟨ht.1.le, ht.2⟩
        rw [Real.norm_eq_abs]
        have hcs : |(F (mkP s t) 0 - F (mkP s 0) 0) * fderiv ℝ F (mkP s t) e1 1 -
            (F (mkP s t) 1 - F (mkP s 0) 1) * fderiv ℝ F (mkP s t) e1 0| ≤
            ‖F (mkP s t) - F (mkP s 0)‖ * ‖fderiv ℝ F (mkP s t) e1‖ :=
          abs_det2_vec_le (F (mkP s t) - F (mkP s 0)) (fderiv ℝ F (mkP s t) e1)
        rw [hspeed s t] at hcs
        have hch := hchord s t ht'
        have hsp_nn : 0 ≤ (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)⁻¹ := by positivity
        exact le_trans hcs (mul_le_mul_of_nonneg_right hch hsp_nn)
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound_pt
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hint_le
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hsq_nn : 0 ≤ (2 * Real.pi / (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)) ^ 2 := sq_nonneg _
      have hring : (2 * Real.pi / (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)) *
          (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)⁻¹ * (2 * Real.pi) =
          (2 * Real.pi / (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)) ^ 2 := by ring
      linarith
    · have hbnorm : 0 < ‖b‖ := norm_pos_iff.mpr hb0
      let M := 2 * Real.pi / ‖b‖ + 1
      have hMpos : 0 < M := by positivity
      let s := Real.log M
      have hexp : Real.exp s = M := Real.exp_log hMpos
      have hadd : mkP s (2 * Real.pi) = mkP s 0 + mkP 0 (2 * Real.pi) := by
        apply plane_ext <;> simp
      have hdiff : F (mkP s (2 * Real.pi)) - F (mkP s 0) = b := by
        rw [hadd, hhol', hAid, ContinuousLinearMap.id_apply, add_sub_cancel_left]
      have hch := hchord s (2 * Real.pi) ⟨by positivity, le_rfl⟩
      rw [hdiff, hexp] at hch
      have hMgt : 2 * Real.pi / ‖b‖ < M ^ 2 + (M ^ 2)⁻¹ := by
        have h1 : 1 < M := by dsimp only [M]; linarith [div_pos (by positivity : (0 : ℝ) < 2 * Real.pi) hbnorm]
        have h2 : M < M ^ 2 := by nlinarith
        have h3 : 0 < (M ^ 2)⁻¹ := by positivity
        dsimp only [M] at h2 ⊢
        linarith
      have hlt : 2 * Real.pi / (M ^ 2 + (M ^ 2)⁻¹) < ‖b‖ := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hbnorm] at hMgt
        linarith
      linarith
  · have hc_lt : A e0 0 < 1 := lt_of_le_of_ne (by nlinarith) hc1
    have h1mc : 0 < 1 - A e0 0 := by linarith
    let c0 : ℝ := A e0 0
    let s0 : ℝ := A e0 1
    have hcs : c0 ^ 2 + s0 ^ 2 = 1 := hAsq
    have hA0 : ∀ w : Plane, A w 0 = c0 * w 0 - s0 * w 1 := by
      intro w; rw [apply_eq_basis A w]; simp [hA10, c0, s0]; ring
    have hA1 : ∀ w : Plane, A w 1 = s0 * w 0 + c0 * w 1 := by
      intro w; rw [apply_eq_basis A w]; simp [hA11, c0, s0]; ring
    let z0 : Plane := (2 * (1 - c0))⁻¹ •
      mkP ((1 - c0) * b 0 - s0 * b 1) (s0 * b 0 + (1 - c0) * b 1)
    have hfix : A z0 + b = z0 := by
      have hden : 2 * (1 - c0) ≠ 0 := by
        change 2 * (1 - A e0 0) ≠ 0
        linarith
      apply plane_ext
      · change A z0 0 + b 0 = z0 0
        rw [hA0 z0]
        apply mul_left_cancel₀ hden
        simp only [z0, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
        have hinv : (2 * (1 - c0)) * (2 * (1 - c0))⁻¹ = 1 := mul_inv_cancel₀ hden
        calc (2 * (1 - c0)) * (c0 * ((2 * (1 - c0))⁻¹ * ((1 - c0) * b 0 - s0 * b 1)) -
              s0 * ((2 * (1 - c0))⁻¹ * (s0 * b 0 + (1 - c0) * b 1)) + b 0)
            = c0 * (((2 * (1 - c0)) * (2 * (1 - c0))⁻¹) * ((1 - c0) * b 0 - s0 * b 1)) -
              s0 * (((2 * (1 - c0)) * (2 * (1 - c0))⁻¹) * (s0 * b 0 + (1 - c0) * b 1)) +
              2 * (1 - c0) * b 0 := by ring
          _ = c0 * ((1 - c0) * b 0 - s0 * b 1) - s0 * (s0 * b 0 + (1 - c0) * b 1) +
              2 * (1 - c0) * b 0 := by rw [hinv, one_mul, one_mul]
          _ = (1 - c0) * b 0 - s0 * b 1 := by linear_combination -b 0 * hcs
          _ = ((2 * (1 - c0)) * (2 * (1 - c0))⁻¹) * ((1 - c0) * b 0 - s0 * b 1) := by
              rw [hinv, one_mul]
          _ = (2 * (1 - c0)) * ((2 * (1 - c0))⁻¹ * ((1 - c0) * b 0 - s0 * b 1)) := by ring
      · change A z0 1 + b 1 = z0 1
        rw [hA1 z0]
        apply mul_left_cancel₀ hden
        simp only [z0, PiLp.smul_apply, smul_eq_mul, mkP_zero, mkP_one]
        have hinv : (2 * (1 - c0)) * (2 * (1 - c0))⁻¹ = 1 := mul_inv_cancel₀ hden
        calc (2 * (1 - c0)) * (s0 * ((2 * (1 - c0))⁻¹ * ((1 - c0) * b 0 - s0 * b 1)) +
              c0 * ((2 * (1 - c0))⁻¹ * (s0 * b 0 + (1 - c0) * b 1)) + b 1)
            = s0 * (((2 * (1 - c0)) * (2 * (1 - c0))⁻¹) * ((1 - c0) * b 0 - s0 * b 1)) +
              c0 * (((2 * (1 - c0)) * (2 * (1 - c0))⁻¹) * (s0 * b 0 + (1 - c0) * b 1)) +
              2 * (1 - c0) * b 1 := by ring
          _ = s0 * ((1 - c0) * b 0 - s0 * b 1) + c0 * (s0 * b 0 + (1 - c0) * b 1) +
              2 * (1 - c0) * b 1 := by rw [hinv, one_mul, one_mul]
          _ = s0 * b 0 + (1 - c0) * b 1 := by linear_combination -b 1 * hcs
          _ = ((2 * (1 - c0)) * (2 * (1 - c0))⁻¹) * (s0 * b 0 + (1 - c0) * b 1) := by
              rw [hinv, one_mul]
          _ = (2 * (1 - c0)) * ((2 * (1 - c0))⁻¹ * (s0 * b 0 + (1 - c0) * b 1)) := by ring
    let F2 : Plane → Plane := fun z => F z - z0
    have hF2 : ContDiff ℝ ∞ F2 := hF.sub contDiff_const
    have hF2_fd : ∀ z : Plane, fderiv ℝ F2 z = fderiv ℝ F z := fun z =>
      ((hF.differentiable (by simp) z).hasFDerivAt.sub_const z0).fderiv
    have hF2_per : ∀ z : Plane, F2 (z + mkP 0 (2 * Real.pi)) = A (F2 z) := by
      intro z
      dsimp only [F2]
      rw [hhol' z, map_sub]
      calc A (F z) + b - z0 = A (F z) + b - (A z0 + b) := by rw [hfix]
        _ = A (F z) - A z0 := by abel
    have hF2_Jpos : ∀ z : Plane, 0 < det2 (fderiv ℝ F2 z) := fun z => by
      rw [hF2_fd z]; exact hJpos z
    let C0 : ℝ := 1 / Real.sqrt (2 * (1 - c0)) + 1
    have hC0_nn : 0 ≤ C0 := by positivity
    refine area_contradiction hF2 hAorth hAdet hF2_per hF2_Jpos (C := C0) hC0_nn ?_
    intro s
    have hF2_0 : ‖F2 (mkP s 0)‖ ≤
        (1 / Real.sqrt (2 * (1 - c0))) * (2 * Real.pi / (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)) := by
      have hadd : mkP s (2 * Real.pi) = mkP s 0 + mkP 0 (2 * Real.pi) := by
        apply plane_ext <;> simp
      have h1 : F2 (mkP s (2 * Real.pi)) - F2 (mkP s 0) = A (F2 (mkP s 0)) - F2 (mkP s 0) := by
        rw [hadd, hF2_per]
      have h2 : F2 (mkP s (2 * Real.pi)) - F2 (mkP s 0) = F (mkP s (2 * Real.pi)) - F (mkP s 0) := by
        dsimp only [F2]; abel
      have hch := hchord s (2 * Real.pi) ⟨by positivity, le_rfl⟩
      rw [← h2, h1] at hch
      have hrt : Real.sqrt (2 * (1 - c0)) * ‖F2 (mkP s 0)‖ = ‖A (F2 (mkP s 0)) - F2 (mkP s 0)‖ := by
        have hsq := rotation_sub_norm_sq hA0 hA1 hcs (F2 (mkP s 0))
        have hpos2 : 0 ≤ 2 * (1 - c0) := by linarith [h1mc]
        have hsq' : (Real.sqrt (2 * (1 - c0)) * ‖F2 (mkP s 0)‖) ^ 2 =
            ‖A (F2 (mkP s 0)) - F2 (mkP s 0)‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hpos2, hsq]
        have hnn1 : 0 ≤ Real.sqrt (2 * (1 - c0)) * ‖F2 (mkP s 0)‖ := by positivity
        have hnn2 : 0 ≤ ‖A (F2 (mkP s 0)) - F2 (mkP s 0)‖ := norm_nonneg _
        nlinarith
      rw [← hrt] at hch
      have hrt_pos : 0 < Real.sqrt (2 * (1 - c0)) := Real.sqrt_pos.mpr (by linarith [h1mc])
      rw [one_div, inv_mul_eq_div, le_div_iff₀' hrt_pos]
      exact hch
    have hbound_pt : ∀ t ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
        ‖F2 (mkP s t) 0 * fderiv ℝ F2 (mkP s t) e1 1 -
          F2 (mkP s t) 1 * fderiv ℝ F2 (mkP s t) e1 0‖ ≤
        (C0 * (2 * Real.pi / (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹))) *
          (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)⁻¹ := by
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        rw [Set.uIoc_of_le (by positivity)] at ht
        exact ⟨ht.1.le, ht.2⟩
      rw [Real.norm_eq_abs, hF2_fd]
      have hcs_pt : |F2 (mkP s t) 0 * fderiv ℝ F (mkP s t) e1 1 -
          F2 (mkP s t) 1 * fderiv ℝ F (mkP s t) e1 0| ≤
          ‖F2 (mkP s t)‖ * ‖fderiv ℝ F (mkP s t) e1‖ :=
        abs_det2_vec_le (F2 (mkP s t)) (fderiv ℝ F (mkP s t) e1)
      have hF2_t : ‖F2 (mkP s t)‖ ≤
          C0 * (2 * Real.pi / (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)) := by
        have htri : ‖F2 (mkP s t)‖ ≤ ‖F2 (mkP s 0)‖ + ‖F2 (mkP s t) - F2 (mkP s 0)‖ := by
          calc ‖F2 (mkP s t)‖ = ‖F2 (mkP s 0) + (F2 (mkP s t) - F2 (mkP s 0))‖ := by abel_nf
            _ ≤ ‖F2 (mkP s 0)‖ + ‖F2 (mkP s t) - F2 (mkP s 0)‖ := norm_add_le _ _
        have hsub : F2 (mkP s t) - F2 (mkP s 0) = F (mkP s t) - F (mkP s 0) := by
          dsimp only [F2]; abel
        rw [hsub] at htri
        have hch := hchord s t ht'
        dsimp only [C0]
        linarith
      rw [hspeed s t] at hcs_pt
      have hsp_nn : 0 ≤ (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)⁻¹ := by positivity
      exact le_trans hcs_pt (mul_le_mul_of_nonneg_right hF2_t hsp_nn)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound_pt
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hint_le
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsq_nn : 0 ≤ C0 * (2 * Real.pi / (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)) ^ 2 := by
      positivity
    have hring : (C0 * (2 * Real.pi / (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹))) *
        (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)⁻¹ * (2 * Real.pi) =
        C0 * (2 * Real.pi / (Real.exp s ^ 2 + (Real.exp s ^ 2)⁻¹)) ^ 2 := by ring
    linarith

end Mo278166Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278166.main) := by
  intro h
  rcases h Mo278166Disproof.Uset Mo278166Disproof.isOpen_Uset Mo278166Disproof.Xfield
    ⟨Mo278166Disproof.contDiffOn_Xfield, fun _ hp => Mo278166Disproof.Xfield_ne_zero hp⟩ with
    ⟨_, _, _, g, hg, hflat, hframe⟩
  exact Mo278166Disproof.disproof_core g hg hflat fun p hp => (hframe p hp).1
