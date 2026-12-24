import OMAReductions.R_mo_245543_R1
import Mathlib

/-!
Step H1 of reduction mo-245543.R1: the degree-one curve case.

Write `sig i z = F i (z, 1)`. By gluing, homogeneity and the invariance of `Qmat` under nonzero scalars,
the projection satisfies `P ((A i).symm z) = Qmat (sig i z)` on the whole target of chart `i`.
The form is `f i z = kap Q_i z 1 I • area`, where `Q_i` is `P` read in chart `i`,
`kap Q z u v = (I / (2 * pi)) * tr (Q z * (D_u Q * D_v Q - D_v Q * D_u Q) * Q z)`
and `area` is the standard area form of `E 1`.
Linearity of `fderiv` gives `kap Q z u v = area (u, v) * kap Q z 1 I`, so the form agrees with `chernForm`
and transforms by the chain rule. Differentiating `Q e = e` and `s Q = s` (with `e` the conjugate of `s`)
gives `kap Q z 1 I = |xi|^2 / (pi * |s|^2)`, where `xi = p - p Q` and `p` is the derivative of `s`.
This is positive: by the immersion hypothesis `p` is not a multiple of `s`, so `xi` is not zero.
-/

namespace OMA.Sol245543

open OMA.S_mo_245543
open scoped ContDiff

/-- squared norm as a complex number -/
noncomputable def nsq {d : ℕ} (w : E d) : ℂ := ∑ k, star (w k) * w k

/-- the orthogonal projection onto the line spanned by the conjugate of `w` -/
noncomputable def Qmat {d : ℕ} (w : E d) : Mat d :=
  Matrix.of fun a b => (star (w a) * w b) / nsq w

lemma Qmat_apply {d : ℕ} (w : E d) (a b : Fin d) : Qmat w a b = star (w a) * w b / nsq w := rfl

lemma nsq_eq {d : ℕ} (w : E d) : nsq w = ((∑ k, Complex.normSq (w k) : ℝ) : ℂ) := by
  simp only [nsq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

lemma normSq_sum_pos {d : ℕ} {w : E d} (hw : w ≠ 0) : 0 < ∑ k, Complex.normSq (w k) := by
  have : ∃ k, w k ≠ 0 := by
    by_contra h
    exact hw (funext fun k => not_not.1 fun hk => h ⟨k, hk⟩)
  obtain ⟨k, hk⟩ := this
  exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
    ⟨k, Finset.mem_univ k, Complex.normSq_pos.2 hk⟩

lemma nsq_ne_zero {d : ℕ} {w : E d} (hw : w ≠ 0) : nsq w ≠ 0 := by
  rw [nsq_eq]
  exact_mod_cast (normSq_sum_pos hw).ne'

lemma star_nsq {d : ℕ} (w : E d) : star (nsq w) = nsq w := by
  rw [nsq_eq, Complex.star_def, Complex.conj_ofReal]

lemma dot_star_self {d : ℕ} (w : E d) : w ⬝ᵥ star w = nsq w := by
  simp only [dotProduct, nsq, Pi.star_apply]
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

lemma nsq_smul {d : ℕ} (w : E d) (c : ℂ) : nsq (c • w) = (star c * c) * nsq w := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => by ring)

lemma Qmat_smul {d : ℕ} (w : E d) {c : ℂ} (hc : c ≠ 0) : Qmat (c • w) = Qmat w := by
  ext a b
  have hc' : star c ≠ 0 := star_ne_zero.2 hc
  simp only [Qmat_apply, nsq_smul, Pi.smul_apply, smul_eq_mul, star_mul']
  by_cases h0 : nsq w = 0
  · simp [h0]
  · field_simp

lemma Qmat_isHermitian {d : ℕ} (w : E d) : (Qmat w).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, Qmat_apply, star_div₀, star_mul', star_star, star_nsq]
  rw [mul_comm]

lemma vecMul_Qmat {d : ℕ} (p w : E d) :
    Matrix.vecMul p (Qmat w) = ((p ⬝ᵥ star w) / nsq w) • w := by
  ext b
  simp only [Matrix.vecMul, dotProduct, Qmat_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
    Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => by ring)

lemma Qmat_mulVec {d : ℕ} (w p : E d) :
    Matrix.mulVec (Qmat w) p = ((w ⬝ᵥ p) / nsq w) • star w := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Qmat_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
    Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun b _ => by ring)

lemma vecMul_Qmat_self {d : ℕ} (w : E d) : Matrix.vecMul w (Qmat w) = w := by
  by_cases hw : w = 0
  · subst hw
    simp
  · rw [vecMul_Qmat, dot_star_self, div_self (nsq_ne_zero hw), one_smul]

lemma Qmat_mulVec_star_self {d : ℕ} (w : E d) : Matrix.mulVec (Qmat w) (star w) = star w := by
  by_cases hw : w = 0
  · subst hw
    simp
  · rw [Qmat_mulVec, dot_star_self, div_self (nsq_ne_zero hw), one_smul]

lemma Qmat_eq {d : ℕ} (w : E d) : Qmat w = (nsq w)⁻¹ • Matrix.vecMulVec (star w) w := by
  ext a b
  simp [Qmat_apply, Matrix.vecMulVec_apply, div_eq_inv_mul]

lemma Qmat_idem {d : ℕ} (w : E d) : Qmat w * Qmat w = Qmat w := by
  rw [Qmat_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, dot_star_self,
    Matrix.vecMulVec_smul, smul_smul, smul_smul]
  by_cases h0 : nsq w = 0
  · simp [h0]
  · congr 1
    field_simp

lemma trace_Qmat_mul {d : ℕ} (w : E d) (M : Mat d) :
    Matrix.trace (Qmat w * M) = (Matrix.vecMul w M ⬝ᵥ star w) / nsq w := by
  rw [Qmat_eq, Matrix.smul_mul, Matrix.trace_smul, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec,
    dotProduct_comm, smul_eq_mul, div_eq_inv_mul]

lemma trace_QMQ {d : ℕ} (w : E d) (Au Av : Mat d) :
    Matrix.trace (Qmat w * (Au * Av) * Qmat w) =
      (Matrix.vecMul w Au ⬝ᵥ Matrix.mulVec Av (star w)) / nsq w := by
  rw [Matrix.trace_mul_cycle, Qmat_idem, trace_Qmat_mul, ← Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec]

/-- entrywise real derivative of a matrix valued map -/
noncomputable def Dm {d : ℕ} (Qf : E 1 → Mat d) (z w : E 1) : Mat d :=
  Matrix.of fun a b => fderiv ℝ (fun y => Qf y a b) z w

/-- trace of the curvature of a projection valued map -/
noncomputable def kap {d : ℕ} (Qf : E 1 → Mat d) (z u v : E 1) : ℂ :=
  (Complex.I / (2 * Real.pi : ℂ)) *
    Matrix.trace (Qf z * (Dm Qf z u * Dm Qf z v - Dm Qf z v * Dm Qf z u) * Qf z)

lemma comm_lin {R : Type*} [Ring R] [Algebra ℂ R] (X Y : R) (a b c e : ℂ) :
    (a • X + b • Y) * (c • X + e • Y) - (c • X + e • Y) * (a • X + b • Y) =
      (a * e - b * c) • (X * Y - Y * X) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

lemma Dm_decomp {d : ℕ} (Qf : E 1 → Mat d) (z u : E 1) :
    Dm Qf z u = ((u 0).re : ℂ) • Dm Qf z (fun _ => 1) +
      ((u 0).im : ℂ) • Dm Qf z (fun _ => Complex.I) := by
  have hu : u = (u 0).re • (fun _ => (1 : ℂ) : E 1) + (u 0).im • (fun _ => Complex.I : E 1) := by
    ext i
    fin_cases i
    simp
  ext a b
  simp only [Dm, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  conv_lhs => rw [hu]
  rw [map_add, map_smul, map_smul]
  simp

/-- a real alternating 2-form on `E 1` is a multiple of the area form -/
lemma kap_area {d : ℕ} (Qf : E 1 → Mat d) (z u v : E 1) :
    kap Qf z u v = (((u 0).re * (v 0).im - (u 0).im * (v 0).re : ℝ) : ℂ) *
      kap Qf z (fun _ => 1) (fun _ => Complex.I) := by
  unfold kap
  rw [Dm_decomp Qf z u, Dm_decomp Qf z v, comm_lin]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  push_cast
  ring

/-- chain rule for the curvature trace -/
lemma kap_comp {d : ℕ} (Qi Qj : E 1 → Mat d) (T : E 1 → E 1) (z : E 1)
    (hT : DifferentiableAt ℝ T z) (hQ : ∀ a b, DifferentiableAt ℝ (fun y => Qj y a b) (T z))
    (heq : ∀ᶠ y in nhds z, Qi y = Qj (T y)) (u v : E 1) :
    kap Qi z u v = kap Qj (T z) (fderiv ℝ T z u) (fderiv ℝ T z v) := by
  have hD : ∀ w, Dm Qi z w = Dm Qj (T z) (fderiv ℝ T z w) := by
    intro w
    ext a b
    simp only [Dm, Matrix.of_apply]
    have h1 : (fun y => Qi y a b) =ᶠ[nhds z] (fun y => Qj (T y) a b) := by
      filter_upwards [heq] with y hy
      rw [hy]
    rw [h1.fderiv_eq]
    have h2 : HasFDerivAt (fun y => Qj (T y) a b)
        ((fderiv ℝ (fun y => Qj y a b) (T z)).comp (fderiv ℝ T z)) z :=
      (hQ a b).hasFDerivAt.comp z hT.hasFDerivAt
    rw [h2.fderiv]
    rfl
  unfold kap
  rw [hD u, hD v, heq.self_of_nhds]

lemma kap_contDiffOn {d : ℕ} (Qf : E 1 → Mat d) (s : Set (E 1)) (hs : IsOpen s)
    (hQ : ∀ a b, ContDiffOn ℝ ∞ (fun y => Qf y a b) s) (u v : E 1) :
    ContDiffOn ℝ ∞ (fun z => kap Qf z u v) s := by
  have hD : ∀ (w : E 1) (a b : Fin d), ContDiffOn ℝ ∞ (fun z => Dm Qf z w a b) s := by
    intro w a b
    simp only [Dm, Matrix.of_apply]
    exact ((hQ a b).fderiv_of_isOpen hs (by simp)).clm_apply contDiffOn_const
  have hmul : ∀ (M N : E 1 → Mat d), (∀ a b, ContDiffOn ℝ ∞ (fun z => M z a b) s) →
      (∀ a b, ContDiffOn ℝ ∞ (fun z => N z a b) s) →
      ∀ a b, ContDiffOn ℝ ∞ (fun z => (M z * N z) a b) s := by
    intro M N hM hN a b
    simp only [Matrix.mul_apply]
    exact ContDiffOn.sum (fun k _ => (hM a k).mul (hN k b))
  have hsub : ∀ (M N : E 1 → Mat d), (∀ a b, ContDiffOn ℝ ∞ (fun z => M z a b) s) →
      (∀ a b, ContDiffOn ℝ ∞ (fun z => N z a b) s) →
      ∀ a b, ContDiffOn ℝ ∞ (fun z => (M z - N z) a b) s := by
    intro M N hM hN a b
    simp only [Matrix.sub_apply]
    exact (hM a b).sub (hN a b)
  unfold kap
  refine contDiffOn_const.mul ?_
  simp only [Matrix.trace, Matrix.diag_apply]
  refine ContDiffOn.sum (fun a _ => ?_)
  exact hmul _ _ (hmul _ _ hQ (hsub _ _ (hmul _ _ (hD u) (hD v)) (hmul _ _ (hD v) (hD u)))) hQ a a

lemma chernPolynomial_one {N : ℕ} (B : Mat N) : chernPolynomial 1 B = Matrix.trace B := by
  have hK : (1 + Matrix.of (fun i j => PowerSeries.C (B i j) * PowerSeries.X) :
      Matrix (Fin N) (Fin N) (PowerSeries ℂ)) =
      (Polynomial.coeToPowerSeries.ringHom (R := ℂ)).mapMatrix
        (1 + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.add_apply, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_C, Matrix.one_apply]
    split_ifs
    · rw [Polynomial.coe_one, mul_comm]
    · rw [Polynomial.coe_zero, mul_comm]
  show PowerSeries.coeff 1
    (1 + Matrix.of (fun i j => PowerSeries.C (B i j) * PowerSeries.X) :
      Matrix (Fin N) (Fin N) (PowerSeries ℂ)).det = _
  rw [hK, ← RingHom.map_det, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
    Matrix.coeff_det_one_add_X_smul_one]

lemma perm_fin_two : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  decide

lemma finset_fin_one : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
  decide

lemma evenSlot_zero : (evenSlot (0 : Fin 1) : Fin 2) = 0 := rfl

lemma oddSlot_zero : (oddSlot (0 : Fin 1) : Fin 2) = 1 := rfl

/-- the Chern form of degree one is the antisymmetrized trace of the curvature -/
lemma chernForm_one {X : Type} [TopologicalSpace X] {N : ℕ} (A : Atlas 1 X) (P : X → Mat N)
    (x : X) (v : Fin 2 → E 1) :
    chernForm A P 1 x v = (Matrix.trace (curvature A P x (v 0) (v 1)) -
      Matrix.trace (curvature A P x (v 1) (v 0))) / 2 := by
  show (∑ σ : Equiv.Perm (Fin 2), ((Equiv.Perm.sign σ).val : ℂ) *
    ∑ S : Finset (Fin 1), (-1 : ℂ) ^ (1 - S.card) *
      chernPolynomial 1 (∑ i ∈ S, curvature A P x (v (σ (evenSlot i))) (v (σ (oddSlot i))))) /
    (2 ^ 1 * (Nat.factorial 1 : ℂ)) = _
  rw [perm_fin_two, Finset.sum_pair (by decide), finset_fin_one]
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  simp only [Finset.sum_empty, Finset.sum_singleton, chernPolynomial_one, evenSlot_zero,
    oddSlot_zero, Matrix.trace_zero]
  simp
  ring

/-- there are no nonzero 3-forms on the real plane `E 1` -/
lemma three_form_zero (om : E 1 [⋀^Fin (2 + 1)]→L[ℝ] ℂ) : om = 0 := by
  ext v
  have h : ¬ LinearIndependent ℝ v := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    have h2 : Module.finrank ℝ (E 1) = 2 := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Complex.finrank_real_complex]
      rfl
    rw [h2] at h1
    simp at h1
  exact om.toAlternatingMap.map_linearDependent v h

/-- the real coordinate functionals on `E 1`, complex valued -/
noncomputable def reL : E 1 →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp Complex.reCLM).comp
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).restrictScalars ℝ)

noncomputable def imL : E 1 →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp Complex.imCLM).comp
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).restrictScalars ℝ)

lemma reL_apply (u : E 1) : reL u = ((u 0).re : ℂ) := by
  simp [reL]

lemma imL_apply (u : E 1) : imL u = ((u 0).im : ℂ) := by
  simp [imL]

/-- the standard area form on `E 1` -/
noncomputable def area : E 1 [⋀^Fin 2]→L[ℝ] ℂ :=
  ContinuousMultilinearMap.alternatization
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℂ).compContinuousLinearMap
      (fun i : Fin 2 => if i = 0 then reL else imL))

lemma area_apply (v : Fin 2 → E 1) :
    area v = (((v 0 0).re * (v 1 0).im - (v 0 0).im * (v 1 0).re : ℝ) : ℂ) := by
  rw [area, ContinuousMultilinearMap.alternatization_apply_apply, perm_fin_two]
  rw [Finset.sum_pair (by decide)]
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, Fin.prod_univ_two, reL_apply,
    imL_apply]
  ring

/-- the Fubini-Study computation: for a holomorphic nonvanishing `σ` whose derivative is not a
multiple of `σ`, the curvature trace of `Qmat ∘ σ` on the pair `(1, I)` is a positive real number -/
lemma kap_fs {d : ℕ} (σ : E 1 → E d) (z : E 1) (hσ : DifferentiableAt ℂ σ z) (hne : σ z ≠ 0)
    (Qf : E 1 → Mat d) (hQd : ∀ a b, DifferentiableAt ℝ (fun y => Qf y a b) z)
    (hQ : ∀ᶠ y in nhds z, Qf y = Qmat (σ y))
    (himm : ∀ a : ℂ, fderiv ℂ σ z (fun _ => 1) ≠ a • σ z) :
    ∃ r : ℝ, 0 < r ∧ kap Qf z (fun _ => 1) (fun _ => Complex.I) = (r : ℂ) := by
  have hQz : Qf z = Qmat (σ z) := hQ.self_of_nhds
  have hσb : ∀ b, HasFDerivAt (fun y => σ y b)
      (((ContinuousLinearMap.proj b).comp (fderiv ℂ σ z)).restrictScalars ℝ) z :=
    fun b => (hasFDerivAt_pi'.1 hσ.hasFDerivAt b).restrictScalars ℝ
  obtain ⟨p, hp⟩ : ∃ p : E d, p = fderiv ℂ σ z (fun _ => 1) := ⟨_, rfl⟩
  rw [← hp] at himm
  have hLu : ∀ (u : E 1) (b : Fin d), fderiv ℂ σ z u b = u 0 * p b := by
    intro u b
    have hu : u = (u 0) • (fun _ => (1 : ℂ) : E 1) := by
      ext i
      fin_cases i
      simp
    conv_lhs => rw [hu]
    rw [map_smul, ← hp]
    rfl
  have hR : ∀ u : E 1, Matrix.vecMul (σ z) (Dm Qf z u) =
      (u 0) • (p - Matrix.vecMul p (Qmat (σ z))) := by
    intro u
    funext b
    have h1 := HasFDerivAt.fun_sum (u := Finset.univ)
      (fun a _ => (hσb a).fun_mul (hQd a b).hasFDerivAt)
    have h2 : HasFDerivAt (fun y => ∑ a, σ y a * Qf y a b)
        (((ContinuousLinearMap.proj b).comp (fderiv ℂ σ z)).restrictScalars ℝ) z := by
      refine (hσb b).congr_of_eventuallyEq ?_
      filter_upwards [hQ] with y hy
      rw [hy]
      exact congrFun (vecMul_Qmat_self (σ y)) b
    have h3 := DFunLike.congr_fun (h1.unique h2) u
    simp only [sum_apply, add_apply,
      smul_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hLu, hQz] at h3
    simp only [Matrix.vecMul, dotProduct, Dm, Matrix.of_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    rw [Finset.sum_add_distrib] at h3
    have h4 : ∑ x, Qmat (σ z) x b * (u 0 * p x) = u 0 * ∑ x, p x * Qmat (σ z) x b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [h4] at h3
    linear_combination h3
  have hC : ∀ u : E 1, Matrix.mulVec (Dm Qf z u) (star (σ z)) =
      star (u 0) • (star p - Matrix.mulVec (Qmat (σ z)) (star p)) := by
    intro u
    funext a
    have h1 := HasFDerivAt.fun_sum (u := Finset.univ)
      (fun b _ => (hQd a b).hasFDerivAt.fun_mul (hσb b).star)
    have h2 := (hσb a).star.congr_of_eventuallyEq
      (f₁ := fun y => ∑ b, Qf y a b * star (σ y b)) (by
        filter_upwards [hQ] with y hy
        rw [hy]
        exact congrFun (Qmat_mulVec_star_self (σ y)) a)
    have h3 := DFunLike.congr_fun (h1.unique h2) u
    simp only [sum_apply, add_apply,
      smul_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hLu, hQz,
      ContinuousLinearEquiv.coe_coe, starL'_apply, star_mul'] at h3
    simp only [Matrix.mulVec, dotProduct, Dm, Matrix.of_apply, Pi.smul_apply, Pi.sub_apply,
      Pi.star_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib] at h3
    have h4 : ∑ x, Qmat (σ z) a x * (star (u 0) * star (p x)) =
        star (u 0) * ∑ x, Qmat (σ z) a x * star (p x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [h4] at h3
    have h5 : ∑ x, fderiv ℝ (fun y => Qf y a x) z u * star (σ z x) =
        ∑ x, star (σ z x) * fderiv ℝ (fun y => Qf y a x) z u :=
      Finset.sum_congr rfl (fun x _ => mul_comm _ _)
    rw [h5]
    linear_combination h3
  obtain ⟨ξ, hξ⟩ : ∃ ξ : E d, ξ = p - Matrix.vecMul p (Qmat (σ z)) := ⟨_, rfl⟩
  have hCξ : star p - Matrix.mulVec (Qmat (σ z)) (star p) = star ξ := by
    rw [hξ, star_sub, Matrix.star_vecMul, (Qmat_isHermitian (σ z)).eq]
  have hξne : ξ ≠ 0 := by
    intro h0
    rw [hξ, vecMul_Qmat, sub_eq_zero] at h0
    exact himm _ h0
  have htr : ∀ u v : E 1, Matrix.trace (Qf z * (Dm Qf z u * Dm Qf z v) * Qf z) =
      u 0 * star (v 0) * (nsq ξ / nsq (σ z)) := by
    intro u v
    rw [hQz, trace_QMQ, hR u, hC v, hCξ, ← hξ, smul_dotProduct, dotProduct_smul, dot_star_self]
    simp only [smul_eq_mul]
    ring
  refine ⟨(∑ k, Complex.normSq (ξ k)) / (Real.pi * ∑ k, Complex.normSq (σ z k)), ?_, ?_⟩
  · exact div_pos (normSq_sum_pos hξne) (mul_pos Real.pi_pos (normSq_sum_pos hne))
  · unfold kap
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, htr, htr, nsq_eq, nsq_eq]
    have hn0 : ((∑ k, Complex.normSq (σ z k) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (normSq_sum_pos hne).ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [Complex.star_def, Complex.conj_I, map_one]
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring

lemma trace_curvature {X : Type} [TopologicalSpace X] {N : ℕ} (A : Atlas 1 X) (P : X → Mat N)
    (x : X) (hx : x ∈ (A x).source) (u v : E 1) :
    Matrix.trace (curvature A P x u v) = kap (fun y => P ((A x).symm y)) (A x x) u v := by
  unfold curvature kap Dm
  simp only [Matrix.trace_smul, smul_eq_mul, (A x).left_inv hx]

/-- the section in chart `i` -/
def sig {X : Type} {d : ℕ} (F : X → E 1 × E 1 → E d) (i : X) (z : E 1) : E d :=
  F i (z, fun _ => 1)

/-- the projection valued map on `X` -/
noncomputable def Pm {X : Type} [TopologicalSpace X] {d : ℕ} (A : Atlas 1 X)
    (F : X → E 1 × E 1 → E d) (x : X) : Mat d :=
  Qmat (sig F x (A x x))

/-- the frame of the line bundle in chart `i` -/
noncomputable def Lfr {X : Type} {d : ℕ} (F : X → E 1 × E 1 → E d) (i : X) (z : E 1) :
    Matrix (Fin d) (Fin 1) ℂ :=
  Matrix.of fun a _ => star (sig F i z a) / nsq (sig F i z)

/-- the curvature form, chart by chart -/
noncomputable def cform {X : Type} [TopologicalSpace X] {d : ℕ} (A : Atlas 1 X)
    (F : X → E 1 × E 1 → E d) : Form 1 2 X :=
  fun i z => kap (fun y => Pm A F ((A i).symm y)) z (fun _ => 1) (fun _ => Complex.I) • area

/-- the hypotheses of the statement that are used -/
structure Setup {X : Type} [TopologicalSpace X] (A : Atlas 1 X) (G : Frames 1 X) {d : ℕ}
    (F : X → E 1 × E 1 → E d) : Prop where
  hA : ComplexAtlas A
  hG : BundleData A G
  hF : ∀ i z, z ∈ (A i).target → ∀ u : E 1,
      DifferentiableAt ℂ (F i) (z, u) ∧ ∀ t : ℂ, F i (z, t • u) = t • F i (z, u)
  hglue : ∀ i j x, x ∈ (A i).source → x ∈ (A j).source → ∀ u : E 1,
      F j (A j x, u) = F i (A i x, Matrix.vecMul u (G i j x))
  himm : ∀ (x : X) (u : E 1), u ≠ 0 → F x (A x x, u) ≠ 0 ∧
      ∀ (v : E 1 × E 1) (a : ℂ), fderiv ℂ (F x) (A x x, u) v = a • F x (A x x, u) →
        v.1 = 0 ∧ ∃ b : ℂ, v.2 = b • u

section Global

variable {X : Type} [TopologicalSpace X] {A : Atlas 1 X} {G : Frames 1 X} {d : ℕ}
  {F : X → E 1 × E 1 → E d}

lemma one_ne : (fun _ => (1 : ℂ) : E 1) ≠ 0 := fun h => one_ne_zero (congrFun h 0)

lemma g_ne (S : Setup A G F) {i j x : X} (hi : x ∈ (A i).source) (hj : x ∈ (A j).source) :
    G i j x 0 0 ≠ 0 := by
  have h1 := S.hG.2.1 i j i x hi hj hi
  rw [S.hG.1 i x hi] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.one_apply_eq] at h2
  intro h0
  rw [h0, mul_zero] at h2
  exact zero_ne_one h2

lemma sig_glue (S : Setup A G F) {i j x : X} (hi : x ∈ (A i).source) (hj : x ∈ (A j).source) :
    sig F j (A j x) = G i j x 0 0 • sig F i (A i x) := by
  have h1 := S.hglue i j x hi hj (fun _ => 1)
  have h2 : Matrix.vecMul (fun _ => (1 : ℂ)) (G i j x) =
      G i j x 0 0 • (fun _ => (1 : ℂ) : E 1) := by
    ext b
    fin_cases b
    simp [Matrix.vecMul, dotProduct]
  rw [h2, (S.hF i (A i x) ((A i).map_source hi) _).2] at h1
  exact h1

lemma sig_ne (S : Setup A G F) {i : X} {z : E 1} (hz : z ∈ (A i).target) : sig F i z ≠ 0 := by
  have hy : (A i).symm z ∈ (A i).source := (A i).map_target hz
  have h1 := sig_glue S hy (S.hA.1 ((A i).symm z))
  rw [(A i).right_inv hz] at h1
  have h2 := (S.himm ((A i).symm z) (fun _ => 1) one_ne).1
  intro h0
  rw [h0, smul_zero] at h1
  exact h2 h1

lemma Pm_symm (S : Setup A G F) {i : X} {z : E 1} (hz : z ∈ (A i).target) :
    Pm A F ((A i).symm z) = Qmat (sig F i z) := by
  have hy : (A i).symm z ∈ (A i).source := (A i).map_target hz
  have hyy := S.hA.1 ((A i).symm z)
  have h1 := sig_glue S hy hyy
  rw [(A i).right_inv hz] at h1
  unfold Pm
  rw [h1, Qmat_smul _ (g_ne S hy hyy)]

lemma sig_differentiableAt (S : Setup A G F) {i : X} {z : E 1} (hz : z ∈ (A i).target) :
    DifferentiableAt ℂ (sig F i) z := by
  have h1 := (S.hF i z hz (fun _ => 1)).1
  have h2 : DifferentiableAt ℂ (fun y : E 1 => (y, (fun _ => (1 : ℂ) : E 1))) z :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  exact h1.comp z h2

lemma sig_contDiffOn (S : Setup A G F) (i : X) : ContDiffOn ℝ ∞ (sig F i) (A i).target := by
  let e : ℂ ≃L[ℂ] E 1 := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  have hopen : IsOpen (e ⁻¹' (A i).target) := (A i).open_target.preimage e.continuous
  have hdiff : DifferentiableOn ℂ (sig F i ∘ e) (e ⁻¹' (A i).target) := by
    intro c hc
    exact ((sig_differentiableAt S hc).comp c e.differentiableAt).differentiableWithinAt
  have hcd : ContDiffOn ℂ ∞ (sig F i ∘ e) (e ⁻¹' (A i).target) := hdiff.contDiffOn hopen
  have hcd2 : ContDiffOn ℂ ∞ ((sig F i ∘ e) ∘ e.symm) (A i).target :=
    hcd.comp e.symm.contDiff.contDiffOn (fun z hz => by simpa using hz)
  have heq : (sig F i ∘ e) ∘ e.symm = sig F i := by
    ext z
    simp
  rw [heq] at hcd2
  exact hcd2.restrict_scalars ℝ

lemma sig_entry_contDiffOn (S : Setup A G F) (i : X) (k : Fin d) :
    ContDiffOn ℝ ∞ (fun z => sig F i z k) (A i).target :=
  contDiffOn_pi.1 (sig_contDiffOn S i) k

lemma sig_star_contDiffOn (S : Setup A G F) (i : X) (k : Fin d) :
    ContDiffOn ℝ ∞ (fun z => star (sig F i z k)) (A i).target :=
  (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp_contDiffOn (sig_entry_contDiffOn S i k)

lemma nsq_contDiffOn (S : Setup A G F) (i : X) :
    ContDiffOn ℝ ∞ (fun z => nsq (sig F i z)) (A i).target := by
  unfold nsq
  exact ContDiffOn.sum (fun k _ => (sig_star_contDiffOn S i k).mul (sig_entry_contDiffOn S i k))

lemma Qmat_sig_contDiffOn (S : Setup A G F) (i : X) (a b : Fin d) :
    ContDiffOn ℝ ∞ (fun z => Qmat (sig F i z) a b) (A i).target := by
  simp only [Qmat_apply, div_eq_mul_inv]
  exact ((sig_star_contDiffOn S i a).mul (sig_entry_contDiffOn S i b)).mul
    ((nsq_contDiffOn S i).fun_inv (fun z hz => nsq_ne_zero (sig_ne S hz)))

lemma Pm_contDiffOn (S : Setup A G F) (i : X) (a b : Fin d) :
    ContDiffOn ℝ ∞ (fun z => Pm A F ((A i).symm z) a b) (A i).target := by
  refine (Qmat_sig_contDiffOn S i a b).congr (fun z hz => ?_)
  rw [Pm_symm S hz]

/-- the image of the projection is the line bundle with frames `G` -/
lemma projection (S : Setup A G F) : Projection A G (Pm A F) := by
  refine ⟨Lfr F, ?_, Pm_contDiffOn S, ?_, ?_⟩
  · intro i a b
    simp only [Lfr, Matrix.of_apply, div_eq_mul_inv]
    exact (sig_star_contDiffOn S i a).mul
      ((nsq_contDiffOn S i).fun_inv (fun z hz => nsq_ne_zero (sig_ne S hz)))
  · intro i j x hi hj
    have hg := g_ne S hi hj
    ext a b
    have hb : b = 0 := Subsingleton.elim _ _
    subst hb
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Lfr, Matrix.of_apply]
    rw [sig_glue S hi hj, nsq_smul]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul']
    have hg' : star (G i j x 0 0) ≠ 0 := star_ne_zero.2 hg
    have hn := nsq_ne_zero (sig_ne S ((A i).map_source hi))
    field_simp
  · intro x
    have hx := S.hA.1 x
    have hw : sig F x (A x x) ≠ 0 := sig_ne S ((A x).map_source hx)
    have hn := nsq_ne_zero hw
    refine ⟨Qmat_isHermitian _, Qmat_idem _, ?_, ?_⟩
    · intro u v huv
      obtain ⟨a, ha⟩ : ∃ a, sig F x (A x x) a ≠ 0 := by
        by_contra h
        exact hw (funext fun k => not_not.1 fun hk => h ⟨k, hk⟩)
      have h1 := congrFun huv a
      simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Lfr, Matrix.of_apply] at h1
      have h2 : star (sig F x (A x x) a) / nsq (sig F x (A x x)) ≠ 0 :=
        div_ne_zero (star_ne_zero.2 ha) hn
      have h3 := mul_left_cancel₀ h2 h1
      ext b
      have hb : b = 0 := Subsingleton.elim _ _
      subst hb
      exact h3
    · ext y
      constructor
      · rintro ⟨u, rfl⟩
        refine ⟨(u 0 / nsq (sig F x (A x x))) • star (sig F x (A x x)), ?_⟩
        unfold Pm
        rw [Matrix.mulVec_smul, Qmat_mulVec_star_self]
        ext a
        simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Lfr, Matrix.of_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul]
        ring
      · rintro ⟨y, rfl⟩
        refine ⟨fun _ => sig F x (A x x) ⬝ᵥ y, ?_⟩
        unfold Pm
        rw [Qmat_mulVec]
        ext a
        simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Lfr, Matrix.of_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul]
        ring

lemma cform_apply (A : Atlas 1 X) (F : X → E 1 × E 1 → E d) (i : X) (z : E 1)
    (v : Fin 2 → E 1) :
    cform A F i z v = kap (fun y => Pm A F ((A i).symm y)) z (v 0) (v 1) := by
  unfold cform
  rw [ContinuousAlternatingMap.smul_apply, area_apply, smul_eq_mul, kap_area _ _ (v 0) (v 1),
    mul_comm]

lemma cform_contDiffOn (S : Setup A G F) (i : X) :
    ContDiffOn ℝ ∞ (cform A F i) (A i).target :=
  (kap_contDiffOn (fun y => Pm A F ((A i).symm y)) (A i).target (A i).open_target
    (Pm_contDiffOn S i) (fun _ => 1) (fun _ => Complex.I)).smul_const area

lemma cform_pullback (S : Setup A G F) {i j x : X} (hi : x ∈ (A i).source)
    (hj : x ∈ (A j).source) :
    cform A F i (A i x) = (cform A F j (A j x)).compContinuousLinearMap
      (fderiv ℝ (fun z => A j ((A i).symm z)) (A i x)) := by
  have hT : DifferentiableAt ℝ (fun z => A j ((A i).symm z)) (A i x) :=
    (S.hA.2 i j x hi hj).restrictScalars ℝ
  have hTz : A j ((A i).symm (A i x)) = A j x := by
    rw [(A i).left_inv hi]
  have hQ : ∀ a b, DifferentiableAt ℝ (fun y => Pm A F ((A j).symm y) a b)
      ((fun z => A j ((A i).symm z)) (A i x)) := by
    intro a b
    show DifferentiableAt ℝ (fun y => Pm A F ((A j).symm y) a b) (A j ((A i).symm (A i x)))
    rw [hTz]
    exact ((Pm_contDiffOn S j a b).differentiableOn (by simp)).differentiableAt
      ((A j).open_target.mem_nhds ((A j).map_source hj))
  have heq : ∀ᶠ y in nhds (A i x), Pm A F ((A i).symm y) =
      Pm A F ((A j).symm ((fun z => A j ((A i).symm z)) y)) := by
    have h1 : (A i).symm ⁻¹' (A j).source ∈ nhds (A i x) :=
      ((A i).continuousAt_symm ((A i).map_source hi)).preimage_mem_nhds
        ((A j).open_source.mem_nhds (by rw [(A i).left_inv hi]; exact hj))
    filter_upwards [h1] with y hy
    simp only [(A j).left_inv hy]
  have h := kap_comp (fun y => Pm A F ((A i).symm y)) (fun y => Pm A F ((A j).symm y))
    (fun z => A j ((A i).symm z)) (A i x) hT hQ heq
  ext v
  rw [cform_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply, cform_apply]
  simp only [Function.comp_apply]
  rw [h, hTz]

lemma cform_chern (S : Setup A G F) (x : X) (v : Fin 2 → E 1) :
    cform A F x (A x x) v = chernForm A (Pm A F) 1 x v := by
  have hx := S.hA.1 x
  rw [cform_apply, chernForm_one, trace_curvature A _ x hx, trace_curvature A _ x hx,
    kap_area _ _ (v 0) (v 1), kap_area _ _ (v 1) (v 0)]
  push_cast
  ring

lemma cform_pos (S : Setup A G F) (x : X) :
    ∃ r : ℝ, 0 < r ∧ kap (fun y => Pm A F ((A x).symm y)) (A x x) (fun _ => 1)
      (fun _ => Complex.I) = (r : ℂ) := by
  have hx := S.hA.1 x
  have hz : A x x ∈ (A x).target := (A x).map_source hx
  have hnhds : (A x).target ∈ nhds (A x x) := (A x).open_target.mem_nhds hz
  refine kap_fs (sig F x) (A x x) (sig_differentiableAt S hz) (sig_ne S hz) _ ?_ ?_ ?_
  · intro a b
    exact ((Pm_contDiffOn S x a b).differentiableOn (by simp)).differentiableAt hnhds
  · filter_upwards [hnhds] with y hy using Pm_symm S hy
  · intro a h
    have hF' := (S.hF x (A x x) hz (fun _ => 1)).1
    have hcomp : HasFDerivAt (sig F x)
        ((fderiv ℂ (F x) (A x x, fun _ => 1)).comp (ContinuousLinearMap.inl ℂ (E 1) (E 1)))
        (A x x) :=
      hF'.hasFDerivAt.comp (A x x) (hasFDerivAt_prodMk_left (A x x) (fun _ => (1 : ℂ)))
    rw [hcomp.fderiv] at h
    have h2 := (S.himm x (fun _ => 1) one_ne).2 ((fun _ => 1), 0) a h
    exact one_ne h2.1

theorem main_aux (S : Setup A G F) :
    ∃ f : Form 1 2 X, Projection A G (Pm A F) ∧ SmoothForm A f ∧
      (∀ x v, f x (A x x) v = chernForm A (Pm A F) 1 x v) ∧
      ∀ x, extDeriv (f x) (A x x) = 0 ∧
        ∀ v : Fin 2 → E 1,
          (f x (A x x) v).im = 0 ∧
          (∑ i, f x (A x x) (Function.update v i (Complex.I • v i))) = 0 ∧
          (LinearIndependent ℂ (fun i : Fin 1 => v (evenSlot i)) →
            (∀ i : Fin 1, v (oddSlot i) = Complex.I • v (evenSlot i)) →
            0 < (f x (A x x) v).re) := by
  refine ⟨cform A F, projection S, ⟨cform_contDiffOn S, fun i j x hi hj => cform_pullback S hi hj⟩,
    cform_chern S, fun x => ⟨three_form_zero _, fun v => ?_⟩⟩
  obtain ⟨r, hr, hk⟩ := cform_pos S x
  refine ⟨?_, ?_, ?_⟩
  · rw [cform_apply, kap_area, hk, ← Complex.ofReal_mul, Complex.ofReal_im]
  · rw [Fin.sum_univ_two, cform_apply, cform_apply, kap_area _ _ (Function.update v 0 _ 0),
      kap_area _ _ (Function.update v 1 _ 0)]
    simp only [Function.update_self, Function.update_of_ne, ne_eq, one_ne_zero, zero_ne_one,
      not_false_eq_true, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    push_cast
    ring
  · intro hli hodd
    have h1 : v 1 = Complex.I • v 0 := hodd 0
    have h0 : v 0 ≠ 0 := hli.ne_zero 0
    have h00 : v 0 0 ≠ 0 := by
      intro h
      apply h0
      ext b
      have hb : b = 0 := Subsingleton.elim _ _
      subst hb
      exact h
    rw [cform_apply, kap_area, hk, ← Complex.ofReal_mul, Complex.ofReal_re, h1]
    refine mul_pos ?_ hr
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im]
    have h3 := Complex.normSq_pos.2 h00
    rw [Complex.normSq_apply] at h3
    nlinarith [h3]

end Global

end OMA.Sol245543

theorem OMA.solution : OMA.R_mo_245543_R1.H1 := by
  unfold OMA.R_mo_245543_R1.H1
  intro X _ _ _ _ A G hA hG d F hF hglue _ himm
  exact OMA.Sol245543.main_aux ⟨hA, hG, hF, hglue, himm⟩
