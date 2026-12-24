import OMAStatements.S_mo_68243

open MeasureTheory Set Filter
open scoped Topology ContDiff
open OMA.S_mo_68243

namespace OMA_mo_68243_Proof

/-! ### 1. Calculus helpers for `partialDeriv` and locality of curvature -/

lemma contDiff_coord {n : ℕ} (j : Fin n) : ContDiff ℝ ∞ (fun y : Rn n => y j) :=
  contDiff_apply ℝ ℝ j

lemma differentiableAt_coord {n : ℕ} (j : Fin n) (x : Rn n) :
    DifferentiableAt ℝ (fun y : Rn n => y j) x :=
  (contDiff_coord j).differentiable (by simp) x

lemma partialDeriv_congr_nhds {n : ℕ} {i : Fin n} {F G : Rn n → ℝ} {x : Rn n}
    (h : F =ᶠ[𝓝 x] G) : partialDeriv i F x = partialDeriv i G x := by
  unfold partialDeriv
  rw [h.fderiv_eq]

lemma partialDeriv_const {n : ℕ} (i : Fin n) (c : ℝ) (x : Rn n) :
    partialDeriv i (fun _ => c) x = 0 := by
  simp [partialDeriv]

lemma partialDeriv_coord {n : ℕ} (i j : Fin n) (x : Rn n) :
    partialDeriv i (fun y : Rn n => y j) x = if j = i then 1 else 0 := by
  unfold partialDeriv
  have h : HasFDerivAt (fun y : Rn n => y j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).hasFDerivAt
  rw [h.fderiv]
  simp [Pi.single_apply]

lemma partialDeriv_add {n : ℕ} {i : Fin n} {F G : Rn n → ℝ} {x : Rn n}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    partialDeriv i (fun y => F y + G y) x = partialDeriv i F x + partialDeriv i G x := by
  unfold partialDeriv
  rw [fderiv_fun_add hF hG]
  rfl

lemma partialDeriv_sub {n : ℕ} {i : Fin n} {F G : Rn n → ℝ} {x : Rn n}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    partialDeriv i (fun y => F y - G y) x = partialDeriv i F x - partialDeriv i G x := by
  unfold partialDeriv
  rw [fderiv_fun_sub hF hG]
  rfl

lemma partialDeriv_neg {n : ℕ} {i : Fin n} {F : Rn n → ℝ} {x : Rn n} :
    partialDeriv i (fun y => -F y) x = -partialDeriv i F x := by
  unfold partialDeriv
  rw [fderiv_fun_neg]
  rfl

lemma partialDeriv_const_mul {n : ℕ} {i : Fin n} (c : ℝ) {F : Rn n → ℝ} {x : Rn n}
    (hF : DifferentiableAt ℝ F x) :
    partialDeriv i (fun y => c * F y) x = c * partialDeriv i F x := by
  unfold partialDeriv
  rw [fderiv_const_mul hF]
  simp [smul_eq_mul]

lemma partialDeriv_mul {n : ℕ} {i : Fin n} {F G : Rn n → ℝ} {x : Rn n}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    partialDeriv i (fun y => F y * G y) x =
      partialDeriv i F x * G x + F x * partialDeriv i G x := by
  unfold partialDeriv
  rw [fderiv_fun_mul hF hG]
  simp [mul_comm, add_comm]

lemma partialDeriv_sum {n : ℕ} {ι : Type*} (s : Finset ι) {i : Fin n}
    {F : ι → Rn n → ℝ} {x : Rn n} (hF : ∀ a ∈ s, DifferentiableAt ℝ (F a) x) :
    partialDeriv i (fun y => ∑ a ∈ s, F a y) x = ∑ a ∈ s, partialDeriv i (F a) x := by
  unfold partialDeriv
  rw [fderiv_fun_sum hF]
  simp

lemma partialDeriv_comp_real {n : ℕ} {i : Fin n} {g : ℝ → ℝ} {g' : ℝ} {F : Rn n → ℝ} {x : Rn n}
    (hg : HasDerivAt g g' (F x)) (hF : DifferentiableAt ℝ F x) :
    partialDeriv i (fun y => g (F y)) x = g' * partialDeriv i F x := by
  unfold partialDeriv
  have h1 : HasFDerivAt g (ContinuousLinearMap.toSpanSingleton ℝ g') (F x) :=
    hg.hasFDerivAt
  have hcomp : HasFDerivAt (fun y => g (F y))
      ((ContinuousLinearMap.toSpanSingleton ℝ g').comp (fderiv ℝ F x)) x :=
    h1.comp x hF.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  simp [smul_eq_mul, mul_comm]

lemma partialDeriv_exp {n : ℕ} {i : Fin n} {F : Rn n → ℝ} {x : Rn n}
    (hF : DifferentiableAt ℝ F x) :
    partialDeriv i (fun y => Real.exp (F y)) x = Real.exp (F x) * partialDeriv i F x :=
  partialDeriv_comp_real (Real.hasDerivAt_exp (F x)) hF

lemma contDiff_partialDeriv {n : ℕ} {i : Fin n} {F : Rn n → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (partialDeriv i F) := by
  unfold partialDeriv
  exact (hF.fderiv_right (by simp)).clm_apply contDiff_const

lemma christoffel_congr_nhds {n : ℕ} {g₁ g₂ : Rn n → Matrix (Fin n) (Fin n) ℝ}
    {x : Rn n} (h : g₁ =ᶠ[𝓝 x] g₂) (k i j : Fin n) :
    christoffel g₁ k i j x = christoffel g₂ k i j x := by
  unfold christoffel
  have hx : g₁ x = g₂ x := h.self_of_nhds
  rw [hx]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hjl : (fun y => g₁ y j l) =ᶠ[𝓝 x] (fun y => g₂ y j l) :=
    h.mono fun y hy => congrFun (congrFun hy j) l
  have hil : (fun y => g₁ y i l) =ᶠ[𝓝 x] (fun y => g₂ y i l) :=
    h.mono fun y hy => congrFun (congrFun hy i) l
  have hij : (fun y => g₁ y i j) =ᶠ[𝓝 x] (fun y => g₂ y i j) :=
    h.mono fun y hy => congrFun (congrFun hy i) j
  rw [partialDeriv_congr_nhds hjl, partialDeriv_congr_nhds hil, partialDeriv_congr_nhds hij]

lemma christoffel_eventuallyEq {n : ℕ} {g₁ g₂ : Rn n → Matrix (Fin n) (Fin n) ℝ}
    {x : Rn n} (h : g₁ =ᶠ[𝓝 x] g₂) (k i j : Fin n) :
    christoffel g₁ k i j =ᶠ[𝓝 x] christoffel g₂ k i j := by
  rcases eventually_nhds_iff.mp h with ⟨U, hU, hUopen, hxU⟩
  refine eventually_nhds_iff.mpr ⟨U, fun y hy => ?_, hUopen, hxU⟩
  exact christoffel_congr_nhds (eventually_nhds_iff.mpr ⟨U, hU, hUopen, hy⟩) k i j

lemma ricciTensor_congr_nhds {n : ℕ} {g₁ g₂ : Rn n → Matrix (Fin n) (Fin n) ℝ}
    {x : Rn n} (h : g₁ =ᶠ[𝓝 x] g₂) (i j : Fin n) :
    ricciTensor g₁ i j x = ricciTensor g₂ i j x := by
  unfold ricciTensor
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [partialDeriv_congr_nhds (christoffel_eventuallyEq h k i j),
        partialDeriv_congr_nhds (christoffel_eventuallyEq h k i k)]
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [christoffel_congr_nhds h k k l, christoffel_congr_nhds h l i j,
        christoffel_congr_nhds h k j l, christoffel_congr_nhds h l i k]

lemma paneitzIntegrand_congr_nhds {n : ℕ} {g₁ g₂ : Rn n → Matrix (Fin n) (Fin n) ℝ}
    {x : Rn n} (h : g₁ =ᶠ[𝓝 x] g₂) :
    paneitzIntegrand n g₁ x = paneitzIntegrand n g₂ x := by
  have hx : g₁ x = g₂ x := h.self_of_nhds
  unfold paneitzIntegrand scalarCurvature ricciNormSq volumeDensity
  rw [hx]
  have hric : ∀ i j, ricciTensor g₁ i j x = ricciTensor g₂ i j x :=
    fun i j => ricciTensor_congr_nhds h i j
  simp_rw [hric]

/-! ### 2. Stereographic transition and Jacobian identities -/

lemma sqNorm_nonneg {n : ℕ} (x : Rn n) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqNorm_pos_of_ne_zero {n : ℕ} {x : Rn n} (hx : x ≠ 0) : 0 < sqNorm x := by
  have hne : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  rcases hne with ⟨i, hi⟩
  have hpos : 0 < (x i) ^ 2 := sq_pos_of_ne_zero hi
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))

lemma sqNorm_ne_zero_of_ne_zero {n : ℕ} {x : Rn n} (hx : x ≠ 0) : sqNorm x ≠ 0 :=
  (sqNorm_pos_of_ne_zero hx).ne'

lemma contDiff_sqNorm {n : ℕ} : ContDiff ℝ ∞ (sqNorm (n := n)) := by
  unfold sqNorm
  exact ContDiff.sum fun i _ => (contDiff_coord i).pow 2

lemma sqNorm_stereoTransition {n : ℕ} {y : Rn n} (hy : y ≠ 0) :
    sqNorm (stereoTransition y) = (sqNorm y)⁻¹ := by
  have hr : sqNorm y ≠ 0 := sqNorm_ne_zero_of_ne_zero hy
  unfold sqNorm stereoTransition
  simp_rw [div_pow, ← Finset.sum_div]
  change sqNorm y / (sqNorm y) ^ 2 = (sqNorm y)⁻¹
  field_simp [hr]

lemma stereoTransition_ne_zero {n : ℕ} {y : Rn n} (hy : y ≠ 0) :
    stereoTransition y ≠ 0 := by
  intro h
  have h1 : sqNorm (stereoTransition y) = 0 := by simp [h, sqNorm]
  rw [sqNorm_stereoTransition hy] at h1
  exact inv_ne_zero (sqNorm_ne_zero_of_ne_zero hy) h1

lemma stereoTransition_involutive {n : ℕ} {y : Rn n} (hy : y ≠ 0) :
    stereoTransition (stereoTransition y) = y := by
  have hr : sqNorm y ≠ 0 := sqNorm_ne_zero_of_ne_zero hy
  ext i
  simp only [stereoTransition, sqNorm_stereoTransition hy]
  field_simp [hr]

lemma stereoJacobian_transpose {n : ℕ} (y : Rn n) :
    (stereoJacobian y).transpose = stereoJacobian y := by
  ext i j
  simp only [Matrix.transpose_apply, stereoJacobian, Matrix.of_apply]
  by_cases h : i = j
  · subst h; ring
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']; ring

lemma stereoJacobian_mul_self {n : ℕ} {y : Rn n} (hy : y ≠ 0) :
    stereoJacobian y * stereoJacobian y = ((sqNorm y) ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hr : sqNorm y ≠ 0 := sqNorm_ne_zero_of_ne_zero hy
  ext i j
  simp only [Matrix.mul_apply, stereoJacobian, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hexp :
      ∑ k : Fin n,
        ((if i = k then (1 : ℝ) else 0) / sqNorm y - 2 * y i * y k / (sqNorm y) ^ 2) *
        ((if k = j then (1 : ℝ) else 0) / sqNorm y - 2 * y k * y j / (sqNorm y) ^ 2) =
      (∑ k : Fin n, ((if i = k then (1 : ℝ) else 0) / sqNorm y) *
          ((if k = j then (1 : ℝ) else 0) / sqNorm y))
      - (∑ k : Fin n, ((if i = k then (1 : ℝ) else 0) / sqNorm y) * (2 * y k * y j / (sqNorm y) ^ 2))
      - (∑ k : Fin n, (2 * y i * y k / (sqNorm y) ^ 2) * ((if k = j then (1 : ℝ) else 0) / sqNorm y))
      + (∑ k : Fin n, (2 * y i * y k / (sqNorm y) ^ 2) * (2 * y k * y j / (sqNorm y) ^ 2)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hexp]
  have s1 :
      ∑ k : Fin n, ((if i = k then (1 : ℝ) else 0) / sqNorm y) *
          ((if k = j then (1 : ℝ) else 0) / sqNorm y) =
      (if i = j then (1 : ℝ) else 0) / (sqNorm y) ^ 2 := by
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij, sq]
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have s2 :
      ∑ k : Fin n, ((if i = k then (1 : ℝ) else 0) / sqNorm y) * (2 * y k * y j / (sqNorm y) ^ 2) =
      2 * y i * y j / (sqNorm y) ^ 3 := by
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have s3 :
      ∑ k : Fin n, (2 * y i * y k / (sqNorm y) ^ 2) * ((if k = j then (1 : ℝ) else 0) / sqNorm y) =
      2 * y i * y j / (sqNorm y) ^ 3 := by
    rw [Finset.sum_eq_single j]
    · simp; ring
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have s4 :
      ∑ k : Fin n, (2 * y i * y k / (sqNorm y) ^ 2) * (2 * y k * y j / (sqNorm y) ^ 2) =
      4 * y i * y j * sqNorm y / (sqNorm y) ^ 4 := by
    have : ∀ k : Fin n,
        (2 * y i * y k / (sqNorm y) ^ 2) * (2 * y k * y j / (sqNorm y) ^ 2) =
        (4 * y i * y j / (sqNorm y) ^ 4) * (y k) ^ 2 := fun k => by ring
    simp_rw [this, ← Finset.mul_sum]
    unfold sqNorm
    ring
  rw [s1, s2, s3, s4]
  by_cases hij : i = j <;> simp [hij] <;> field_simp [hr] <;> ring

lemma stereoJacobian_stereoTransition {n : ℕ} {y : Rn n} (hy : y ≠ 0) :
    stereoJacobian (stereoTransition y) = (sqNorm y) ^ 2 • stereoJacobian y := by
  have hr : sqNorm y ≠ 0 := sqNorm_ne_zero_of_ne_zero hy
  ext i j
  simp only [stereoJacobian, stereoTransition, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, sqNorm_stereoTransition hy]
  by_cases hij : i = j <;> simp [hij] <;> field_simp [hr]

lemma stereoJacobian_mul_stereoTransition {n : ℕ} {y : Rn n} (hy : y ≠ 0) :
    stereoJacobian y * stereoJacobian (stereoTransition y) = 1 := by
  have hr : sqNorm y ≠ 0 := sqNorm_ne_zero_of_ne_zero hy
  rw [stereoJacobian_stereoTransition hy, Matrix.mul_smul, stereoJacobian_mul_self hy, smul_smul]
  have h1 : (sqNorm y) ^ 2 * ((sqNorm y) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hr)
  rw [h1, one_smul]

lemma stereoJacobian_pullback_round {n : ℕ} {y : Rn n} (hy : y ≠ 0) :
    (stereoJacobian y).transpose *
      ((4 / (1 + sqNorm (stereoTransition y)) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) *
      stereoJacobian y =
    (4 / (1 + sqNorm y) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hr : sqNorm y ≠ 0 := sqNorm_ne_zero_of_ne_zero hy
  have h1 : 1 + sqNorm y ≠ 0 := by linarith [sqNorm_nonneg y]
  have h2 : sqNorm y + 1 ≠ 0 := by linarith [sqNorm_nonneg y]
  rw [stereoJacobian_transpose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      stereoJacobian_mul_self hy, smul_smul, sqNorm_stereoTransition hy]
  congr 1
  have hinv_add : 1 + (sqNorm y)⁻¹ = (sqNorm y + 1) / sqNorm y := by
    field_simp [hr]
  rw [hinv_add]
  field_simp [hr, h1, h2]
  ring

lemma posDef_conj_stereoJacobian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {y : Rn n} (hy : y ≠ 0) :
    ((stereoJacobian y).transpose * M * stereoJacobian y).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, ?_⟩
  · have hMt : M.transpose = M := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.1.eq
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    rw [Matrix.mul_assoc, hMt]
  · intro x hx
    set v : Fin n → ℝ := (stereoJacobian y).mulVec x
    have hv : v ≠ 0 := by
      intro hv0
      have hmul : (stereoJacobian y).mulVec v = 0 := by rw [hv0, Matrix.mulVec_zero]
      have hsmul : ∀ (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ),
          (c • A).mulVec z = c • A.mulVec z := by
        intro c A z; ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [Matrix.mulVec_mulVec, stereoJacobian_mul_self hy, hsmul, Matrix.one_mulVec] at hmul
      have hc : ((sqNorm y) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 (sqNorm_ne_zero_of_ne_zero hy))
      exact hx ((smul_eq_zero.mp hmul).resolve_left hc)
    have hpos := hM.2 hv
    have heq : star x ⬝ᵥ (((stereoJacobian y).transpose * M * stereoJacobian y).mulVec x) =
        star v ⬝ᵥ (M.mulVec v) := by
      simp only [star_trivial, v]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
    rw [heq]
    exact hpos

/-! ### 3. Round sphere metric and integrability of its Paneitz integrand -/

noncomputable def fRound {n : ℕ} (x : Rn n) : ℝ :=
  Real.log (2 / (1 + sqNorm x))

noncomputable def gRound (n : ℕ) (x : Rn n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun _ => Real.exp (2 * fRound x)

lemma one_add_sqNorm_pos {n : ℕ} (x : Rn n) : 0 < 1 + sqNorm x := by
  linarith [sqNorm_nonneg x]

lemma exp_two_fRound {n : ℕ} (x : Rn n) :
    Real.exp (2 * fRound x) = 4 / (1 + sqNorm x) ^ 2 := by
  have h1 : 1 + sqNorm x ≠ 0 := (one_add_sqNorm_pos x).ne'
  have hpos : 0 < 2 / (1 + sqNorm x) := div_pos (by norm_num) (one_add_sqNorm_pos x)
  unfold fRound
  rw [show (2 : ℝ) * Real.log (2 / (1 + sqNorm x)) =
      Real.log (2 / (1 + sqNorm x)) + Real.log (2 / (1 + sqNorm x)) by ring,
      Real.exp_add, Real.exp_log hpos]
  field_simp [h1]
  ring

lemma gRound_eq_smul_one {n : ℕ} (x : Rn n) :
    gRound n x = (4 / (1 + sqNorm x) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  simp [gRound, Matrix.diagonal, Matrix.one_apply, exp_two_fRound]

lemma contDiff_fRound {n : ℕ} : ContDiff ℝ ∞ (fRound (n := n)) := by
  unfold fRound
  refine ContDiff.log (contDiff_const.div (contDiff_const.add contDiff_sqNorm)
    (fun x => (one_add_sqNorm_pos x).ne')) ?_
  intro x
  exact (div_pos (by norm_num) (one_add_sqNorm_pos x)).ne'

lemma partialDeriv_sqNorm {n : ℕ} (i : Fin n) (x : Rn n) :
    partialDeriv i sqNorm x = 2 * x i := by
  unfold sqNorm
  rw [partialDeriv_sum Finset.univ (fun j _ => ((contDiff_coord j).pow 2).differentiable (by simp) x)]
  rw [Finset.sum_eq_single i]
  · rw [partialDeriv_comp_real (hasDerivAt_pow 2 (x i)) (differentiableAt_coord i x),
        partialDeriv_coord]
    simp
  · intro j _ hji
    rw [partialDeriv_comp_real (hasDerivAt_pow 2 (x j)) (differentiableAt_coord j x),
        partialDeriv_coord]
    simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma partialDeriv_fRound {n : ℕ} (i : Fin n) (x : Rn n) :
    partialDeriv i fRound x = -2 * x i / (1 + sqNorm x) := by
  have h1 : 1 + sqNorm x ≠ 0 := (one_add_sqNorm_pos x).ne'
  have hpos : 2 / (1 + sqNorm x) ≠ 0 := (div_pos (by norm_num) (one_add_sqNorm_pos x)).ne'
  have hdiff_den : DifferentiableAt ℝ (fun y : Rn n => 1 + sqNorm y) x :=
    (contDiff_const.add contDiff_sqNorm).differentiable (by simp) x
  have hdiff_inv : DifferentiableAt ℝ (fun y : Rn n => (1 + sqNorm y)⁻¹) x :=
    ((contDiff_const.add contDiff_sqNorm).inv (fun y => (one_add_sqNorm_pos y).ne')).differentiable
      (by simp) x
  have hdiff_quot : DifferentiableAt ℝ (fun y : Rn n => 2 / (1 + sqNorm y)) x :=
    (contDiff_const.div (contDiff_const.add contDiff_sqNorm)
      (fun y => (one_add_sqNorm_pos y).ne')).differentiable (by simp) x
  unfold fRound
  rw [partialDeriv_comp_real (Real.hasDerivAt_log hpos) hdiff_quot]
  have hquot : partialDeriv i (fun y : Rn n => 2 / (1 + sqNorm y)) x =
      -2 * (2 * x i) / (1 + sqNorm x) ^ 2 := by
    have heq : (fun y : Rn n => 2 / (1 + sqNorm y)) = fun y => (2 : ℝ) * (1 + sqNorm y)⁻¹ := by
      ext y; ring
    rw [heq, partialDeriv_const_mul 2 hdiff_inv,
        partialDeriv_comp_real (hasDerivAt_inv h1) hdiff_den,
        partialDeriv_add (differentiableAt_const 1) (contDiff_sqNorm.differentiable (by simp) x),
        partialDeriv_const, zero_add, partialDeriv_sqNorm]
    ring
  rw [hquot]
  field_simp [h1]

lemma partialDeriv_partialDeriv_fRound {n : ℕ} (j i : Fin n) (x : Rn n) :
    partialDeriv j (partialDeriv i fRound) x =
      (if i = j then -2 / (1 + sqNorm x) else 0) + 4 * x i * x j / (1 + sqNorm x) ^ 2 := by
  have h1 : 1 + sqNorm x ≠ 0 := (one_add_sqNorm_pos x).ne'
  have hfn : partialDeriv i fRound = fun y : Rn n => (-2 * y i) * (1 + sqNorm y)⁻¹ := by
    ext y; rw [partialDeriv_fRound]; ring
  rw [hfn]
  have hdiff1 : DifferentiableAt ℝ (fun y : Rn n => -2 * y i) x :=
    (contDiff_const.mul (contDiff_coord i)).differentiable (by simp) x
  have hdiff_den : DifferentiableAt ℝ (fun y : Rn n => 1 + sqNorm y) x :=
    (contDiff_const.add contDiff_sqNorm).differentiable (by simp) x
  have hdiff_inv : DifferentiableAt ℝ (fun y : Rn n => (1 + sqNorm y)⁻¹) x :=
    ((contDiff_const.add contDiff_sqNorm).inv (fun y => (one_add_sqNorm_pos y).ne')).differentiable
      (by simp) x
  rw [partialDeriv_mul hdiff1 hdiff_inv,
      partialDeriv_const_mul (-2) (differentiableAt_coord i x),
      partialDeriv_coord,
      partialDeriv_comp_real (hasDerivAt_inv h1) hdiff_den,
      partialDeriv_add (differentiableAt_const 1) (contDiff_sqNorm.differentiable (by simp) x),
      partialDeriv_const, zero_add, partialDeriv_sqNorm]
  by_cases hij : i = j <;> simp [hij] <;> field_simp [h1] <;> ring

lemma inv_diagonal_exp {n : ℕ} (v : Fin n → ℝ) :
    (Matrix.diagonal (fun i => Real.exp (v i)))⁻¹ =
      Matrix.diagonal (fun i => Real.exp (-v i)) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h; simp [← Real.exp_add]
  · simp [Matrix.diagonal, h]

lemma christoffel_conformal {n : ℕ} {φ : Rn n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (k i j : Fin n) (x : Rn n) :
    christoffel (fun y => Matrix.diagonal (fun _ => Real.exp (2 * φ y))) k i j x =
      (if k = j then partialDeriv i φ x else 0) +
      (if k = i then partialDeriv j φ x else 0) -
      (if i = j then partialDeriv k φ x else 0) := by
  have hdiff : ∀ y, DifferentiableAt ℝ (fun z => 2 * φ z) y := fun y =>
    (contDiff_const.mul hφ).differentiable (by simp) y
  have hd_entry : ∀ (a b c : Fin n),
      partialDeriv a (fun y => Matrix.diagonal (fun _ : Fin n => Real.exp (2 * φ y)) b c) x =
        if b = c then 2 * Real.exp (2 * φ x) * partialDeriv a φ x else 0 := by
    intro a b c
    by_cases hbc : b = c
    · subst hbc
      have heq : (fun y => Matrix.diagonal (fun _ : Fin n => Real.exp (2 * φ y)) b b) =
          fun y => Real.exp (2 * φ y) := by ext y; simp [Matrix.diagonal]
      rw [heq, partialDeriv_exp (hdiff x), partialDeriv_const_mul 2 (hφ.differentiable (by simp) x)]
      simp; ring
    · have heq : (fun y => Matrix.diagonal (fun _ : Fin n => Real.exp (2 * φ y)) b c) =
          fun _ => 0 := by ext y; simp [Matrix.diagonal, hbc]
      rw [heq, partialDeriv_const]
      simp [hbc]
  unfold christoffel
  rw [inv_diagonal_exp, Finset.sum_eq_single k]
  · simp only [Matrix.diagonal_apply_eq, hd_entry]
    have hexp : Real.exp (-(2 * φ x)) * Real.exp (2 * φ x) = 1 := by
      rw [← Real.exp_add]; simp
    have hsimp : ∀ (p : Prop) [Decidable p] (a : ℝ),
        (1 / 2 : ℝ) * (Real.exp (-(2 * φ x)) * (if p then 2 * Real.exp (2 * φ x) * a else 0)) =
          if p then a else 0 := by
      intro p _ a
      by_cases hp : p
      · simp only [hp, ↓reduceIte]
        calc (1 / 2 : ℝ) * (Real.exp (-(2 * φ x)) * (2 * Real.exp (2 * φ x) * a))
            = (Real.exp (-(2 * φ x)) * Real.exp (2 * φ x)) * a := by ring
          _ = a := by rw [hexp, one_mul]
      · simp [hp]
    have hsplit :
        (1 / 2 : ℝ) * (Real.exp (-(2 * φ x)) *
          (((if j = k then 2 * Real.exp (2 * φ x) * partialDeriv i φ x else 0) +
            (if i = k then 2 * Real.exp (2 * φ x) * partialDeriv j φ x else 0)) -
           (if i = j then 2 * Real.exp (2 * φ x) * partialDeriv k φ x else 0))) =
        (1 / 2 : ℝ) * (Real.exp (-(2 * φ x)) *
            (if j = k then 2 * Real.exp (2 * φ x) * partialDeriv i φ x else 0)) +
        (1 / 2 : ℝ) * (Real.exp (-(2 * φ x)) *
            (if i = k then 2 * Real.exp (2 * φ x) * partialDeriv j φ x else 0)) -
        (1 / 2 : ℝ) * (Real.exp (-(2 * φ x)) *
            (if i = j then 2 * Real.exp (2 * φ x) * partialDeriv k φ x else 0)) := by ring
    rw [hsplit, hsimp, hsimp, hsimp]
    have hkj : (j = k) ↔ (k = j) := eq_comm
    have hki : (i = k) ↔ (k = i) := eq_comm
    simp [hkj, hki]
  · intro l _ hlk
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hlk)]
  · intro hk; exact absurd (Finset.mem_univ k) hk

lemma ricciTensor_gRound {n : ℕ} (i j : Fin n) (x : Rn n) :
    ricciTensor (gRound n) i j x =
      ((n : ℝ) - 1) * (if i = j then 4 / (1 + sqNorm x) ^ 2 else 0) := by
  have h1 : 1 + sqNorm x ≠ 0 := (one_add_sqNorm_pos x).ne'
  have hG : ∀ k a b, christoffel (gRound n) k a b =
      fun y => (if k = b then partialDeriv a fRound y else 0) +
               (if k = a then partialDeriv b fRound y else 0) -
               (if a = b then partialDeriv k fRound y else 0) := fun k a b => by
    ext y; exact christoffel_conformal contDiff_fRound k a b y
  have hdiff_pf : ∀ a, DifferentiableAt ℝ (partialDeriv a fRound) x := fun a =>
    (contDiff_partialDeriv contDiff_fRound).differentiable (by simp) x
  have hG_trace : ∀ k, christoffel (gRound n) k i k = fun y => partialDeriv i fRound y := fun k => by
    ext y
    rw [hG k i k]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki, Ne.symm hki]
  unfold ricciTensor
  have hterm1 :
      ∑ k : Fin n,
        (partialDeriv k (christoffel (gRound n) k i j) x -
         partialDeriv j (christoffel (gRound n) k i k) x) =
      (if i = j then -((n : ℝ) - 2) * (-2 / (1 + sqNorm x)) -
        (-2 * (n : ℝ) / (1 + sqNorm x) + 4 * sqNorm x / (1 + sqNorm x) ^ 2) else 0) -
      ((n : ℝ) - 2) * (4 * x i * x j / (1 + sqNorm x) ^ 2) := by
    have hpart : ∀ k : Fin n,
        partialDeriv k (christoffel (gRound n) k i j) x =
          (if k = j then partialDeriv k (partialDeriv i fRound) x else 0) +
          (if k = i then partialDeriv k (partialDeriv j fRound) x else 0) -
          (if i = j then partialDeriv k (partialDeriv k fRound) x else 0) := by
      intro k
      rw [hG k i j]
      have hd1 : DifferentiableAt ℝ (fun y => if k = j then partialDeriv i fRound y else 0) x := by
        by_cases h : k = j <;> simp [h, hdiff_pf]
      have hd2 : DifferentiableAt ℝ (fun y => if k = i then partialDeriv j fRound y else 0) x := by
        by_cases h : k = i <;> simp [h, hdiff_pf]
      have hd12 : DifferentiableAt ℝ (fun y =>
          (if k = j then partialDeriv i fRound y else 0) +
          (if k = i then partialDeriv j fRound y else 0)) x := hd1.add hd2
      have hd3 : DifferentiableAt ℝ (fun y => if i = j then partialDeriv k fRound y else 0) x := by
        by_cases h : i = j <;> simp [h, hdiff_pf]
      rw [partialDeriv_sub hd12 hd3, partialDeriv_add hd1 hd2]
      by_cases hkj : k = j <;> by_cases hki : k = i <;> by_cases hij : i = j <;>
        simp [hkj, hki, hij, partialDeriv_const] <;> split_ifs <;> simp_all [partialDeriv_const]
    simp_rw [hpart, hG_trace]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have s1 : ∑ k : Fin n, (if k = j then partialDeriv k (partialDeriv i fRound) x else 0) =
        partialDeriv j (partialDeriv i fRound) x := by simp
    have s2 : ∑ k : Fin n, (if k = i then partialDeriv k (partialDeriv j fRound) x else 0) =
        partialDeriv i (partialDeriv j fRound) x := by simp
    have s3 : ∑ k : Fin n, (if i = j then partialDeriv k (partialDeriv k fRound) x else 0) =
        if i = j then -2 * (n : ℝ) / (1 + sqNorm x) + 4 * sqNorm x / (1 + sqNorm x) ^ 2 else 0 := by
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte, partialDeriv_partialDeriv_fRound, Finset.sum_add_distrib]
        have ha : ∑ _k : Fin n, (-2 / (1 + sqNorm x)) = -2 * (n : ℝ) / (1 + sqNorm x) := by
          simp; ring
        have hb : ∑ k : Fin n, 4 * x k * x k / (1 + sqNorm x) ^ 2 =
            4 * sqNorm x / (1 + sqNorm x) ^ 2 := by
          have : ∀ k : Fin n, 4 * x k * x k / (1 + sqNorm x) ^ 2 =
              (4 / (1 + sqNorm x) ^ 2) * (x k) ^ 2 := fun k => by ring
          simp_rw [this, ← Finset.mul_sum]; unfold sqNorm; ring
        rw [ha, hb]
      · simp [hij]
    have s4 : ∑ _k : Fin n, partialDeriv j (partialDeriv i fRound) x =
        (n : ℝ) * partialDeriv j (partialDeriv i fRound) x := by simp
    rw [s1, s2, s3, s4, partialDeriv_partialDeriv_fRound j i x,
        partialDeriv_partialDeriv_fRound i j x]
    by_cases hij : i = j
    · subst hij; simp; ring
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]; ring
  have hterm2 :
      ∑ k : Fin n, ∑ l : Fin n,
        (christoffel (gRound n) k k l x * christoffel (gRound n) l i j x -
         christoffel (gRound n) k j l x * christoffel (gRound n) l i k x) =
      ((n : ℝ) - 2) * (4 * x i * x j / (1 + sqNorm x) ^ 2) -
      (if i = j then ((n : ℝ) - 2) * (4 * sqNorm x / (1 + sqNorm x) ^ 2) else 0) := by
    have hkl : ∀ k l, christoffel (gRound n) k k l x = partialDeriv l fRound x := by
      intro k l
      rw [hG k k l]
      by_cases h : k = l
      · subst h; simp
      · simp [h]
    have hsum1 : ∑ k : Fin n, ∑ l : Fin n,
        christoffel (gRound n) k k l x * christoffel (gRound n) l i j x =
        (n : ℝ) * (2 * partialDeriv i fRound x * partialDeriv j fRound x -
          if i = j then ∑ l : Fin n, (partialDeriv l fRound x) ^ 2 else 0) := by
      simp_rw [hkl, hG]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1
      have : ∀ l : Fin n,
          partialDeriv l fRound x *
            ((if l = j then partialDeriv i fRound x else 0) +
             (if l = i then partialDeriv j fRound x else 0) -
             (if i = j then partialDeriv l fRound x else 0)) =
          (if l = j then partialDeriv j fRound x * partialDeriv i fRound x else 0) +
          (if l = i then partialDeriv i fRound x * partialDeriv j fRound x else 0) -
          (if i = j then (partialDeriv l fRound x) ^ 2 else 0) := by
        intro l
        split_ifs <;> simp_all <;> ring
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      by_cases hij : i = j <;> simp [hij] <;> ring
    have hsum2 : ∑ k : Fin n, ∑ l : Fin n,
        christoffel (gRound n) k j l x * christoffel (gRound n) l i k x =
        ((n : ℝ) + 2) * partialDeriv i fRound x * partialDeriv j fRound x -
        (if i = j then 2 * ∑ l : Fin n, (partialDeriv l fRound x) ^ 2 else 0) := by
      simp_rw [hG]
      let d : Fin n → ℝ := fun a => partialDeriv a fRound x
      let B : Fin n → Fin n → ℝ := fun k l =>
        (if l = k then d i else 0) + (if l = i then d k else 0) - (if i = k then d l else 0)
      have hB_self : ∀ k : Fin n, B k k = d i := by
        intro k
        simp only [B, ↓reduceIte]
        by_cases h : k = i
        · subst h; simp
        · simp [h, Ne.symm h]
      have hB_sum : ∀ k : Fin n,
          ∑ l : Fin n, d l * B k l =
            2 * d i * d k - (if i = k then ∑ l : Fin n, (d l) ^ 2 else 0) := by
        intro k
        have hstep : ∀ l : Fin n,
            d l * B k l =
              (if l = k then d k * d i else 0) +
              (if l = i then d i * d k else 0) -
              (if i = k then (d l) ^ 2 else 0) := by
          intro l
          simp only [B]
          split_ifs <;> simp_all <;> ring
        simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        by_cases h : i = k <;> simp [h] <;> ring
      have hinner : ∀ k : Fin n,
          ∑ l : Fin n,
            ((if k = l then d j else 0) + (if k = j then d l else 0) - (if j = l then d k else 0)) *
            B k l =
          d j * d i +
          (if k = j then 2 * d i * d j - (if i = j then ∑ l : Fin n, (d l) ^ 2 else 0) else 0) -
          (if k = j then d j * d i else 0) -
          (if i = j then (d k) ^ 2 else 0) +
          (if i = k then d i * d j else 0) := by
        intro k
        have hsplit : ∀ l : Fin n,
            ((if k = l then d j else 0) + (if k = j then d l else 0) - (if j = l then d k else 0)) *
              B k l =
            (if l = k then d j * B k l else 0) +
            (if k = j then d l * B k l else 0) -
            (if l = j then d k * B k l else 0) := by
          intro l
          have hlk : (k = l) ↔ (l = k) := eq_comm
          have hlj : (j = l) ↔ (l = j) := eq_comm
          simp only [hlk, hlj]
          split_ifs <;> simp_all <;> ring
        simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have s1 : ∑ l : Fin n, (if l = k then d j * B k l else 0) = d j * d i := by
          simp [hB_self]
        have s2 : ∑ l : Fin n, (if k = j then d l * B k l else 0) =
            if k = j then 2 * d i * d j - (if i = j then ∑ l : Fin n, (d l) ^ 2 else 0) else 0 := by
          by_cases h : k = j
          · subst h; simp [hB_sum]
          · simp [h]
        have s3 : ∑ l : Fin n, (if l = j then d k * B k l else 0) =
            (if k = j then d j * d i else 0) +
            (if i = j then (d k) ^ 2 else 0) -
            (if i = k then d i * d j else 0) := by
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, B]
          have hjk : (j = k) ↔ (k = j) := eq_comm
          have hji : (j = i) ↔ (i = j) := eq_comm
          simp only [hjk, hji]
          split_ifs <;> simp_all <;> ring
        rw [s1, s2, s3]
        ring
      have hchange :
          ∑ k : Fin n, ∑ l : Fin n,
            ((if k = l then partialDeriv j fRound x else 0) +
             (if k = j then partialDeriv l fRound x else 0) -
             (if j = l then partialDeriv k fRound x else 0)) *
            ((if l = k then partialDeriv i fRound x else 0) +
             (if l = i then partialDeriv k fRound x else 0) -
             (if i = k then partialDeriv l fRound x else 0)) =
          ∑ k : Fin n, (d j * d i +
            (if k = j then 2 * d i * d j - (if i = j then ∑ l : Fin n, (d l) ^ 2 else 0) else 0) -
            (if k = j then d j * d i else 0) -
            (if i = j then (d k) ^ 2 else 0) +
            (if i = k then d i * d j else 0)) :=
        Finset.sum_congr rfl fun k _ => hinner k
      rw [hchange]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have t1 : ∑ _k : Fin n, d j * d i = (n : ℝ) * (d j * d i) := by simp
      have t2 : ∑ k : Fin n, (if k = j then 2 * d i * d j -
            (if i = j then ∑ l : Fin n, (d l) ^ 2 else 0) else 0) =
          2 * d i * d j - (if i = j then ∑ l : Fin n, (d l) ^ 2 else 0) := by simp
      have t3 : ∑ k : Fin n, (if k = j then d j * d i else 0) = d j * d i := by simp
      have t4 : ∑ k : Fin n, (if i = j then (d k) ^ 2 else 0) =
          if i = j then ∑ l : Fin n, (d l) ^ 2 else 0 := by
        by_cases h : i = j <;> simp [h]
      have t5 : ∑ k : Fin n, (if i = k then d i * d j else 0) = d i * d j := by
        simp
      rw [t1, t2, t3, t4, t5]
      change _ = ((n : ℝ) + 2) * d i * d j - (if i = j then 2 * ∑ l : Fin n, (d l) ^ 2 else 0)
      by_cases hij : i = j <;> simp [hij] <;> ring
    have hsum_sq : ∑ l : Fin n, (partialDeriv l fRound x) ^ 2 =
        4 * sqNorm x / (1 + sqNorm x) ^ 2 := by
      simp_rw [partialDeriv_fRound]
      have : ∀ l : Fin n, (-2 * x l / (1 + sqNorm x)) ^ 2 =
          (4 / (1 + sqNorm x) ^ 2) * (x l) ^ 2 := fun l => by field_simp [h1]; ring
      simp_rw [this, ← Finset.mul_sum]; unfold sqNorm; ring
    have hprod : partialDeriv i fRound x * partialDeriv j fRound x =
        4 * x i * x j / (1 + sqNorm x) ^ 2 := by
      rw [partialDeriv_fRound, partialDeriv_fRound]; field_simp [h1]; ring
    simp_rw [Finset.sum_sub_distrib]
    rw [hsum1, hsum2, hsum_sq, mul_assoc 2, mul_assoc ((n : ℝ) + 2), hprod]
    by_cases hij : i = j <;> simp [hij] <;> ring
  rw [hterm1, hterm2]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    field_simp [h1]
    ring
  · simp [hij]

lemma paneitzIntegrand_gRound {n : ℕ} (x : Rn n) :
    paneitzIntegrand n (gRound n) x =
      (paneitzA n * ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 -
       paneitzB n * ((n : ℝ) * ((n : ℝ) - 1) ^ 2)) *
      (2 / (1 + sqNorm x)) ^ n := by
  have h1 : 1 + sqNorm x ≠ 0 := (one_add_sqNorm_pos x).ne'
  have h2pos : 0 < 2 / (1 + sqNorm x) := div_pos (by norm_num) (one_add_sqNorm_pos x)
  have hinv : (gRound n x)⁻¹ =
      Matrix.diagonal (fun _ : Fin n => (1 + sqNorm x) ^ 2 / 4) := by
    unfold gRound
    rw [inv_diagonal_exp]
    ext i j
    have hne : Real.exp (-(2 * fRound x)) = (1 + sqNorm x) ^ 2 / 4 := by
      rw [Real.exp_neg, exp_two_fRound]; field_simp [h1]
    simp [Matrix.diagonal, hne]
  have hR : scalarCurvature (gRound n) x = (n : ℝ) * ((n : ℝ) - 1) := by
    unfold scalarCurvature
    rw [hinv]
    have hinner : ∀ i : Fin n,
        ∑ j : Fin n, Matrix.diagonal (fun _ : Fin n => (1 + sqNorm x) ^ 2 / 4) i j *
          ricciTensor (gRound n) i j x = (n : ℝ) - 1 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.diagonal_apply_eq, ricciTensor_gRound, ↓reduceIte]
        field_simp [h1]
      · intro j _ hji; simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner]
    simp; ring
  have hRic2 : ricciNormSq (gRound n) x = (n : ℝ) * ((n : ℝ) - 1) ^ 2 := by
    unfold ricciNormSq
    rw [hinv]
    have hstep : ∀ i : Fin n,
        ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          Matrix.diagonal (fun _ : Fin n => (1 + sqNorm x) ^ 2 / 4) i k *
          Matrix.diagonal (fun _ : Fin n => (1 + sqNorm x) ^ 2 / 4) j l *
          ricciTensor (gRound n) i j x * ricciTensor (gRound n) k l x =
        ((n : ℝ) - 1) ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp only [Matrix.diagonal_apply_eq, ricciTensor_gRound, ↓reduceIte]
            field_simp [h1]
          · intro l _ hli; simp [Matrix.diagonal_apply_ne _ (Ne.symm hli)]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro k _ hki
          refine Finset.sum_eq_zero fun l _ => ?_
          simp [Matrix.diagonal_apply_ne _ (Ne.symm hki)]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro j _ hji
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
        simp [ricciTensor_gRound, Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hstep]
    simp
  have hvol : volumeDensity (gRound n) x = (2 / (1 + sqNorm x)) ^ n := by
    unfold volumeDensity gRound
    rw [Matrix.det_diagonal]
    simp_rw [exp_two_fRound]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have heq : (4 / (1 + sqNorm x) ^ 2) ^ n = ((2 / (1 + sqNorm x)) ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm n 2, pow_mul]
      congr 1
      field_simp [h1]
      ring
    rw [heq, Real.sqrt_sq (pow_nonneg h2pos.le n)]
  unfold paneitzIntegrand
  rw [hR, hRic2, hvol]

lemma integrable_pow_two_div_one_add_sqNorm (n : ℕ) :
    Integrable (fun x : Rn n => (2 / (1 + sqNorm x)) ^ n) := by
  have hprod_int : Integrable (fun x : Rn n => (2 : ℝ) ^ n * ∏ i : Fin n, (1 + (x i) ^ 2)⁻¹) := by
    exact (Integrable.fintype_prod (fun _ : Fin n => integrable_inv_one_add_sq)).const_mul _
  refine hprod_int.mono' ?_ ?_
  · exact ((contDiff_const.div (contDiff_const.add contDiff_sqNorm)
      (fun x => (one_add_sqNorm_pos x).ne')).pow n).continuous.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    have hpos : 0 ≤ (2 / (1 + sqNorm x)) ^ n :=
      pow_nonneg (div_nonneg (by norm_num) (one_add_sqNorm_pos x).le) n
    rw [Real.norm_of_nonneg hpos, div_pow, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) n)
    have hprod_pos : 0 < ∏ i : Fin n, (1 + (x i) ^ 2) :=
      Finset.prod_pos fun i _ => by linarith [sq_nonneg (x i)]
    have hle : ∏ i : Fin n, (1 + (x i) ^ 2) ≤ (1 + sqNorm x) ^ n := by
      calc ∏ i : Fin n, (1 + (x i) ^ 2)
          ≤ ∏ _i : Fin n, (1 + sqNorm x) := by
            refine Finset.prod_le_prod (fun i _ => by linarith [sq_nonneg (x i)]) fun i _ => ?_
            have hsi : (x i) ^ 2 ≤ sqNorm x :=
              Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
            linarith
        _ = (1 + sqNorm x) ^ n := by simp
    calc ((1 + sqNorm x) ^ n)⁻¹
        ≤ (∏ i : Fin n, (1 + (x i) ^ 2))⁻¹ := inv_anti₀ hprod_pos hle
      _ = ∏ i : Fin n, (1 + (x i) ^ 2)⁻¹ := by rw [Finset.prod_inv_distrib]

lemma integrable_paneitzIntegrand_gRound (n : ℕ) :
    Integrable (paneitzIntegrand n (gRound n)) := by
  have heq : paneitzIntegrand n (gRound n) =
      fun x => (paneitzA n * ((n : ℝ) * ((n : ℝ) - 1)) ^ 2 -
                paneitzB n * ((n : ℝ) * ((n : ℝ) - 1) ^ 2)) *
               (2 / (1 + sqNorm x)) ^ n :=
    funext (paneitzIntegrand_gRound (n := n))
  rw [heq]
  exact (integrable_pow_two_div_one_add_sqNorm n).const_mul _

/-! ### 4. Curvature of the diagonal perturbation `gW w = diag(e^{2w}, e^{-2w}, 1, ..., 1)` -/

def signVec (n : ℕ) (hn : 4 < n) (i : Fin n) : ℝ :=
  if i = ⟨0, by omega⟩ then 1 else if i = ⟨1, by omega⟩ then -1 else 0

noncomputable def gW (n : ℕ) (hn : 4 < n) (w : Rn n → ℝ) (x : Rn n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => Real.exp (2 * signVec n hn i * w x)

lemma fin0_ne_fin1 {n : ℕ} (hn : 4 < n) : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
  intro h; have := congrArg Fin.val h; simp at this

lemma fin0_ne_fin2 {n : ℕ} (hn : 4 < n) : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by
  intro h; have := congrArg Fin.val h; simp at this

lemma fin1_ne_fin2 {n : ℕ} (hn : 4 < n) : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by
  intro h; have := congrArg Fin.val h; simp at this

lemma sum_signVec (n : ℕ) (hn : 4 < n) : ∑ i : Fin n, signVec n hn i = 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fin0_ne_fin1 hn
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, signVec n hn i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [signVec, i0, i1, hi0, hi1]
  rw [hrest]
  simp [signVec, i0, i1, h01.symm]

lemma sum_signVec_sq (n : ℕ) (hn : 4 < n) : ∑ i : Fin n, (signVec n hn i) ^ 2 = 2 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fin0_ne_fin1 hn
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, (signVec n hn i) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [signVec, i0, i1, hi0, hi1]
  rw [hrest]
  simp [signVec, i0, i1, h01.symm]; norm_num

lemma volumeDensity_gW {n : ℕ} (hn : 4 < n) (w : Rn n → ℝ) (x : Rn n) :
    volumeDensity (gW n hn w) x = 1 := by
  unfold volumeDensity gW
  rw [Matrix.det_diagonal, ← Real.exp_sum]
  have hsum : ∑ i : Fin n, 2 * signVec n hn i * w x = 0 := by
    have : ∀ i : Fin n, 2 * signVec n hn i * w x = (2 * w x) * signVec n hn i := fun _ => by ring
    simp_rw [this, ← Finset.mul_sum, sum_signVec n hn, mul_zero]
  rw [hsum, Real.exp_zero, Real.sqrt_one]

lemma christoffel_gW {n : ℕ} (hn : 4 < n) {w : Rn n → ℝ} (hw : ContDiff ℝ ∞ w)
    (k i j : Fin n) (x : Rn n) :
    christoffel (gW n hn w) k i j x =
      (if k = j then signVec n hn k * partialDeriv i w x else 0) +
      (if k = i then signVec n hn k * partialDeriv j w x else 0) -
      (if i = j then signVec n hn i *
        Real.exp (2 * (signVec n hn i - signVec n hn k) * w x) * partialDeriv k w x else 0) := by
  have hd_entry : ∀ (a b c : Fin n),
      partialDeriv a (fun y => gW n hn w y b c) x =
        if b = c then
          2 * signVec n hn b * Real.exp (2 * signVec n hn b * w x) * partialDeriv a w x
        else 0 := by
    intro a b c
    by_cases hbc : b = c
    · subst hbc
      have heq : (fun y => gW n hn w y b b) = fun y => Real.exp (2 * signVec n hn b * w y) := by
        ext y; simp [gW, Matrix.diagonal]
      have hdiff : DifferentiableAt ℝ (fun y => 2 * signVec n hn b * w y) x :=
        (contDiff_const.mul hw).differentiable (by simp) x
      rw [heq, partialDeriv_exp hdiff,
          partialDeriv_const_mul (2 * signVec n hn b) (hw.differentiable (by simp) x)]
      simp; ring
    · have heq : (fun y => gW n hn w y b c) = fun _ => 0 := by
        ext y; simp [gW, Matrix.diagonal, hbc]
      rw [heq, partialDeriv_const]; simp [hbc]
  unfold christoffel
  have hinv : (gW n hn w x)⁻¹ =
      Matrix.diagonal (fun l => Real.exp (-(2 * signVec n hn l * w x))) :=
    inv_diagonal_exp _
  rw [hinv, Finset.sum_eq_single k]
  · simp only [Matrix.diagonal_apply_eq, hd_entry]
    have hexp0 : Real.exp (-(2 * signVec n hn k * w x)) *
        Real.exp (2 * signVec n hn k * w x) = 1 := by
      rw [← Real.exp_add]; simp
    have hexp1 : Real.exp (-(2 * signVec n hn k * w x)) *
        Real.exp (2 * signVec n hn i * w x) =
        Real.exp (2 * (signVec n hn i - signVec n hn k) * w x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsplit :
        (1 / 2 : ℝ) * (Real.exp (-(2 * signVec n hn k * w x)) *
          (((if j = k then 2 * signVec n hn j * Real.exp (2 * signVec n hn j * w x) * partialDeriv i w x else 0) +
            (if i = k then 2 * signVec n hn i * Real.exp (2 * signVec n hn i * w x) * partialDeriv j w x else 0)) -
           (if i = j then 2 * signVec n hn i * Real.exp (2 * signVec n hn i * w x) * partialDeriv k w x else 0))) =
        (1 / 2 : ℝ) * (Real.exp (-(2 * signVec n hn k * w x)) *
            (if j = k then 2 * signVec n hn j * Real.exp (2 * signVec n hn j * w x) * partialDeriv i w x else 0)) +
        (1 / 2 : ℝ) * (Real.exp (-(2 * signVec n hn k * w x)) *
            (if i = k then 2 * signVec n hn i * Real.exp (2 * signVec n hn i * w x) * partialDeriv j w x else 0)) -
        (1 / 2 : ℝ) * (Real.exp (-(2 * signVec n hn k * w x)) *
            (if i = j then 2 * signVec n hn i * Real.exp (2 * signVec n hn i * w x) * partialDeriv k w x else 0)) := by
      ring
    rw [hsplit]
    have ht1 :
        (1 / 2 : ℝ) * (Real.exp (-(2 * signVec n hn k * w x)) *
            (if j = k then 2 * signVec n hn j * Real.exp (2 * signVec n hn j * w x) * partialDeriv i w x else 0)) =
        if k = j then signVec n hn k * partialDeriv i w x else 0 := by
      by_cases h : k = j
      · subst h
        simp only [↓reduceIte]
        calc (1 / 2 : ℝ) * (Real.exp (-(2 * signVec n hn k * w x)) *
              (2 * signVec n hn k * Real.exp (2 * signVec n hn k * w x) * partialDeriv i w x))
            = (Real.exp (-(2 * signVec n hn k * w x)) * Real.exp (2 * signVec n hn k * w x)) *
              (signVec n hn k * partialDeriv i w x) := by ring
          _ = signVec n hn k * partialDeriv i w x := by rw [hexp0, one_mul]
      · simp [h, Ne.symm h]
    have ht2 :
        (1 / 2 : ℝ) * (Real.exp (-(2 * signVec n hn k * w x)) *
            (if i = k then 2 * signVec n hn i * Real.exp (2 * signVec n hn i * w x) * partialDeriv j w x else 0)) =
        if k = i then signVec n hn k * partialDeriv j w x else 0 := by
      by_cases h : k = i
      · subst h
        simp only [↓reduceIte]
        calc (1 / 2 : ℝ) * (Real.exp (-(2 * signVec n hn k * w x)) *
              (2 * signVec n hn k * Real.exp (2 * signVec n hn k * w x) * partialDeriv j w x))
            = (Real.exp (-(2 * signVec n hn k * w x)) * Real.exp (2 * signVec n hn k * w x)) *
              (signVec n hn k * partialDeriv j w x) := by ring
          _ = signVec n hn k * partialDeriv j w x := by rw [hexp0, one_mul]
      · simp [h, Ne.symm h]
    have ht3 :
        (1 / 2 : ℝ) * (Real.exp (-(2 * signVec n hn k * w x)) *
            (if i = j then 2 * signVec n hn i * Real.exp (2 * signVec n hn i * w x) * partialDeriv k w x else 0)) =
        if i = j then signVec n hn i *
          Real.exp (2 * (signVec n hn i - signVec n hn k) * w x) * partialDeriv k w x else 0 := by
      by_cases h : i = j
      · simp only [h, ↓reduceIte]
        calc (1 / 2 : ℝ) * (Real.exp (-(2 * signVec n hn k * w x)) *
              (2 * signVec n hn j * Real.exp (2 * signVec n hn j * w x) * partialDeriv k w x))
            = signVec n hn j * (Real.exp (-(2 * signVec n hn k * w x)) *
              Real.exp (2 * signVec n hn j * w x)) * partialDeriv k w x := by ring
          _ = signVec n hn j * Real.exp (2 * (signVec n hn j - signVec n hn k) * w x) *
              partialDeriv k w x := by rw [← h, hexp1, h]
      · simp [h]
    rw [ht1, ht2, ht3]
  · intro l _ hlk; simp [Matrix.diagonal_apply_ne _ (Ne.symm hlk)]
  · intro hk; exact absurd (Finset.mem_univ k) hk

lemma christoffel_gW_trace {n : ℕ} (hn : 4 < n) {w : Rn n → ℝ} (hw : ContDiff ℝ ∞ w)
    (k i : Fin n) (x : Rn n) :
    christoffel (gW n hn w) k i k x = signVec n hn k * partialDeriv i w x := by
  rw [christoffel_gW hn hw k i k x]
  by_cases hki : k = i
  · subst hki; simp
  · simp [hki, Ne.symm hki]

lemma christoffel_gW_symm {n : ℕ} (hn : 4 < n) {w : Rn n → ℝ} (hw : ContDiff ℝ ∞ w)
    (k i j : Fin n) (x : Rn n) :
    christoffel (gW n hn w) k i j x = christoffel (gW n hn w) k j i x := by
  rw [christoffel_gW hn hw k i j x, christoffel_gW hn hw k j i x]
  by_cases hij : i = j
  · subst hij; ring
  · simp [hij, Ne.symm hij]; ring

lemma ricciTensor_gW_diag {n : ℕ} (hn : 4 < n) {w : Rn n → ℝ} (hw : ContDiff ℝ ∞ w)
    (i : Fin n) (x : Rn n) :
    ricciTensor (gW n hn w) i i x =
      2 * signVec n hn i * partialDeriv i (partialDeriv i w) x -
      2 * (1 + (signVec n hn i) ^ 2) * (partialDeriv i w x) ^ 2 -
      signVec n hn i * ∑ k : Fin n,
        Real.exp (2 * (signVec n hn i - signVec n hn k) * w x) *
          (partialDeriv k (partialDeriv k w) x -
           2 * signVec n hn k * (partialDeriv k w x) ^ 2) := by
  have hdw : DifferentiableAt ℝ w x := hw.differentiable (by simp) x
  have hdpw : ∀ a, DifferentiableAt ℝ (partialDeriv a w) x := fun a =>
    (contDiff_partialDeriv hw).differentiable (by simp) x
  unfold ricciTensor
  have hsum_trace_deriv :
      ∑ k : Fin n, partialDeriv i (christoffel (gW n hn w) k i k) x = 0 := by
    have htr : ∀ k, christoffel (gW n hn w) k i k = fun y => signVec n hn k * partialDeriv i w y :=
      fun k => funext (christoffel_gW_trace hn hw k i)
    simp_rw [htr]
    have h1 : ∀ k : Fin n,
        partialDeriv i (fun y => signVec n hn k * partialDeriv i w y) x =
          signVec n hn k * partialDeriv i (partialDeriv i w) x :=
      fun k => partialDeriv_const_mul _ (hdpw i)
    simp_rw [h1, ← Finset.sum_mul, sum_signVec n hn, zero_mul]
  have hsum_trace_quad :
      ∑ k : Fin n, ∑ l : Fin n,
        christoffel (gW n hn w) k k l x * christoffel (gW n hn w) l i i x = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    have h1 : ∀ k, christoffel (gW n hn w) k k l x = signVec n hn k * partialDeriv l w x := by
      intro k; rw [christoffel_gW_symm hn hw, christoffel_gW_trace hn hw]
    simp_rw [h1, ← Finset.sum_mul, sum_signVec n hn, zero_mul]
  have hterm1a :
      ∑ k : Fin n, partialDeriv k (christoffel (gW n hn w) k i i) x =
      2 * signVec n hn i * partialDeriv i (partialDeriv i w) x -
      signVec n hn i * ∑ k : Fin n,
        Real.exp (2 * (signVec n hn i - signVec n hn k) * w x) *
          (partialDeriv k (partialDeriv k w) x +
           2 * (signVec n hn i - signVec n hn k) * (partialDeriv k w x) ^ 2) := by
    have hk_deriv : ∀ k : Fin n,
        partialDeriv k (christoffel (gW n hn w) k i i) x =
          (if k = i then 2 * signVec n hn i * partialDeriv i (partialDeriv i w) x else 0) -
          signVec n hn i * Real.exp (2 * (signVec n hn i - signVec n hn k) * w x) *
            (partialDeriv k (partialDeriv k w) x +
             2 * (signVec n hn i - signVec n hn k) * (partialDeriv k w x) ^ 2) := by
      intro k
      have hfn : christoffel (gW n hn w) k i i = fun y =>
          (if k = i then 2 * signVec n hn i * partialDeriv i w y else 0) -
          signVec n hn i * Real.exp (2 * (signVec n hn i - signVec n hn k) * w y) *
            partialDeriv k w y := by
        ext y
        rw [christoffel_gW hn hw k i i y]
        by_cases hki : k = i
        · subst hki; simp; ring
        · simp [hki]
      rw [hfn]
      have hdA : DifferentiableAt ℝ
          (fun y => if k = i then 2 * signVec n hn i * partialDeriv i w y else 0) x := by
        by_cases hki : k = i
        · subst hki; simp [(hdpw k).const_mul]
        · simp [hki]
      have hdE : DifferentiableAt ℝ
          (fun y => Real.exp (2 * (signVec n hn i - signVec n hn k) * w y)) x :=
        ((contDiff_const.mul hw).exp).differentiable (by simp) x
      have hdB : DifferentiableAt ℝ
          (fun y => signVec n hn i * Real.exp (2 * (signVec n hn i - signVec n hn k) * w y) *
            partialDeriv k w y) x :=
        (hdE.const_mul _).mul (hdpw k)
      rw [partialDeriv_sub hdA hdB]
      have hpA : partialDeriv k
          (fun y => if k = i then 2 * signVec n hn i * partialDeriv i w y else 0) x =
          if k = i then 2 * signVec n hn i * partialDeriv i (partialDeriv i w) x else 0 := by
        by_cases hki : k = i
        · subst hki; simp [partialDeriv_const_mul _ (hdpw k)]
        · simp [hki, partialDeriv_const]
      have hpB : partialDeriv k
          (fun y => signVec n hn i * Real.exp (2 * (signVec n hn i - signVec n hn k) * w y) *
            partialDeriv k w y) x =
          signVec n hn i * Real.exp (2 * (signVec n hn i - signVec n hn k) * w x) *
            (partialDeriv k (partialDeriv k w) x +
             2 * (signVec n hn i - signVec n hn k) * (partialDeriv k w x) ^ 2) := by
        rw [partialDeriv_mul (hdE.const_mul _) (hdpw k),
            partialDeriv_const_mul _ hdE,
            partialDeriv_exp ((contDiff_const.mul hw).differentiable (by simp) x),
            partialDeriv_const_mul _ hdw]
        ring
      rw [hpA, hpB]
    simp_rw [hk_deriv, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  have hterm2b :
      ∑ k : Fin n, ∑ l : Fin n,
        christoffel (gW n hn w) k i l x * christoffel (gW n hn w) l i k x =
      2 * (1 + (signVec n hn i) ^ 2) * (partialDeriv i w x) ^ 2 -
      2 * (signVec n hn i) ^ 2 * ∑ k : Fin n,
        Real.exp (2 * (signVec n hn i - signVec n hn k) * w x) * (partialDeriv k w x) ^ 2 := by
    have hinner : ∀ k : Fin n,
        ∑ l : Fin n, christoffel (gW n hn w) k i l x * christoffel (gW n hn w) l i k x =
          (signVec n hn k) ^ 2 * (partialDeriv i w x) ^ 2 +
          (if k = i then
            ∑ l : Fin n, (if l ≠ i then
              -(signVec n hn i) ^ 2 *
                Real.exp (2 * (signVec n hn i - signVec n hn l) * w x) * (partialDeriv l w x) ^ 2
            else 0)
          else -(signVec n hn i) ^ 2 *
            Real.exp (2 * (signVec n hn i - signVec n hn k) * w x) * (partialDeriv k w x) ^ 2) := by
      intro k
      by_cases hki : k = i
      · subst hki
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hdiag : christoffel (gW n hn w) k k k x * christoffel (gW n hn w) k k k x =
            (signVec n hn k) ^ 2 * (partialDeriv k w x) ^ 2 := by
          rw [christoffel_gW_trace hn hw]; ring
        rw [hdiag]
        simp only [↓reduceIte]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
        simp only [hlk]
        rw [christoffel_gW hn hw k k l x, christoffel_gW hn hw l k k x]
        simp [hlk, hlk.symm]; ring
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i⟩)]
        have hrest : ∑ l ∈ (Finset.univ.erase k).erase i,
            christoffel (gW n hn w) k i l x * christoffel (gW n hn w) l i k x = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          have hli : l ≠ i := (Finset.mem_erase.mp hl).1
          have hlk : l ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          rw [christoffel_gW hn hw k i l x]
          simp [hki, hlk.symm, hli.symm]
        rw [hrest, add_zero]
        simp only [hki, ↓reduceIte]
        have h1 : christoffel (gW n hn w) k i k x * christoffel (gW n hn w) k i k x =
            (signVec n hn k) ^ 2 * (partialDeriv i w x) ^ 2 := by
          rw [christoffel_gW_trace hn hw]; ring
        have h2 : christoffel (gW n hn w) k i i x * christoffel (gW n hn w) i i k x =
            -(signVec n hn i) ^ 2 *
              Real.exp (2 * (signVec n hn i - signVec n hn k) * w x) * (partialDeriv k w x) ^ 2 := by
          rw [christoffel_gW hn hw k i i x, christoffel_gW hn hw i i k x]
          simp [hki, Ne.symm hki]; ring
        rw [h1, h2]
    simp_rw [hinner, Finset.sum_add_distrib]
    have hs1 : ∑ k : Fin n, (signVec n hn k) ^ 2 * (partialDeriv i w x) ^ 2 =
        2 * (partialDeriv i w x) ^ 2 := by
      rw [← Finset.sum_mul, sum_signVec_sq n hn]
    have hs2 :
        ∑ k : Fin n, (if k = i then
            ∑ l : Fin n, (if l ≠ i then
              -(signVec n hn i) ^ 2 *
                Real.exp (2 * (signVec n hn i - signVec n hn l) * w x) * (partialDeriv l w x) ^ 2
            else 0)
          else -(signVec n hn i) ^ 2 *
            Real.exp (2 * (signVec n hn i - signVec n hn k) * w x) * (partialDeriv k w x) ^ 2) =
        2 * (signVec n hn i) ^ 2 * (partialDeriv i w x) ^ 2 -
        2 * (signVec n hn i) ^ 2 * ∑ k : Fin n,
          Real.exp (2 * (signVec n hn i - signVec n hn k) * w x) * (partialDeriv k w x) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have h_other :
          ∑ k ∈ Finset.univ.erase i,
            (if k = i then
              ∑ l : Fin n, (if l ≠ i then
                -(signVec n hn i) ^ 2 *
                  Real.exp (2 * (signVec n hn i - signVec n hn l) * w x) * (partialDeriv l w x) ^ 2
              else 0)
            else -(signVec n hn i) ^ 2 *
              Real.exp (2 * (signVec n hn i - signVec n hn k) * w x) * (partialDeriv k w x) ^ 2) =
          ∑ k ∈ Finset.univ.erase i,
            (-(signVec n hn i) ^ 2 *
              Real.exp (2 * (signVec n hn i - signVec n hn k) * w x) * (partialDeriv k w x) ^ 2) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [(Finset.mem_erase.mp hk).1]
      have h_first :
          ∑ l : Fin n, (if l ≠ i then
            -(signVec n hn i) ^ 2 *
              Real.exp (2 * (signVec n hn i - signVec n hn l) * w x) * (partialDeriv l w x) ^ 2
          else 0) =
          ∑ l ∈ Finset.univ.erase i,
            (-(signVec n hn i) ^ 2 *
              Real.exp (2 * (signVec n hn i - signVec n hn l) * w x) * (partialDeriv l w x) ^ 2) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun l hl => by simp [(Finset.mem_erase.mp hl).1]
      rw [h_other, h_first]
      have hfull :
          ∑ k : Fin n,
            Real.exp (2 * (signVec n hn i - signVec n hn k) * w x) * (partialDeriv k w x) ^ 2 =
          (partialDeriv i w x) ^ 2 +
          ∑ k ∈ Finset.univ.erase i,
            Real.exp (2 * (signVec n hn i - signVec n hn k) * w x) * (partialDeriv k w x) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp
      rw [hfull]
      have hpull :
          ∑ k ∈ Finset.univ.erase i,
            (-(signVec n hn i) ^ 2 *
              Real.exp (2 * (signVec n hn i - signVec n hn k) * w x) * (partialDeriv k w x) ^ 2) =
          -(signVec n hn i) ^ 2 * ∑ k ∈ Finset.univ.erase i,
            Real.exp (2 * (signVec n hn i - signVec n hn k) * w x) * (partialDeriv k w x) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hpull]
      ring
    rw [hs1, hs2]; ring
  simp_rw [Finset.sum_sub_distrib]
  rw [hterm1a, hsum_trace_deriv, sub_zero, hsum_trace_quad, zero_sub, hterm2b]
  have hcombine :
      -(signVec n hn i * ∑ k : Fin n,
          Real.exp (2 * (signVec n hn i - signVec n hn k) * w x) *
            (partialDeriv k (partialDeriv k w) x +
             2 * (signVec n hn i - signVec n hn k) * (partialDeriv k w x) ^ 2)) +
      2 * (signVec n hn i) ^ 2 * ∑ k : Fin n,
          Real.exp (2 * (signVec n hn i - signVec n hn k) * w x) * (partialDeriv k w x) ^ 2 =
      -(signVec n hn i * ∑ k : Fin n,
          Real.exp (2 * (signVec n hn i - signVec n hn k) * w x) *
            (partialDeriv k (partialDeriv k w) x -
             2 * signVec n hn k * (partialDeriv k w x) ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  linarith [hcombine]

lemma scalarCurvature_gW {n : ℕ} (hn : 4 < n) {w : Rn n → ℝ} (hw : ContDiff ℝ ∞ w) (x : Rn n) :
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    scalarCurvature (gW n hn w) x =
      2 * Real.exp (-2 * w x) * (partialDeriv i0 (partialDeriv i0 w) x - 2 * (partialDeriv i0 w x) ^ 2) -
      2 * Real.exp (2 * w x) * (partialDeriv i1 (partialDeriv i1 w) x + 2 * (partialDeriv i1 w x) ^ 2) -
      2 * ∑ i ∈ (Finset.univ.erase i0).erase i1, (partialDeriv i w x) ^ 2 := by
  intro i0 i1
  have h01 : i0 ≠ i1 := fin0_ne_fin1 hn
  unfold scalarCurvature
  have hinv : (gW n hn w x)⁻¹ =
      Matrix.diagonal (fun l => Real.exp (-(2 * signVec n hn l * w x))) :=
    inv_diagonal_exp _
  rw [hinv]
  have hdiag : ∀ i : Fin n,
      ∑ j : Fin n, Matrix.diagonal (fun l => Real.exp (-(2 * signVec n hn l * w x))) i j *
        ricciTensor (gW n hn w) i j x =
      Real.exp (-(2 * signVec n hn i * w x)) * ricciTensor (gW n hn w) i i x := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [Matrix.diagonal_apply_eq]
    · intro j _ hji; simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hdiag, ricciTensor_gW_diag hn hw]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
  have hrest :
      ∑ i ∈ (Finset.univ.erase i0).erase i1,
        Real.exp (-(2 * signVec n hn i * w x)) *
          (2 * signVec n hn i * partialDeriv i (partialDeriv i w) x -
           2 * (1 + (signVec n hn i) ^ 2) * (partialDeriv i w x) ^ 2 -
           signVec n hn i * ∑ k : Fin n,
             Real.exp (2 * (signVec n hn i - signVec n hn k) * w x) *
               (partialDeriv k (partialDeriv k w) x -
                2 * signVec n hn k * (partialDeriv k w x) ^ 2)) =
      -2 * ∑ i ∈ (Finset.univ.erase i0).erase i1, (partialDeriv i w x) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hsi : signVec n hn i = 0 := by simp [signVec, i0, i1, hi0, hi1]
    rw [hsi]; simp
  rw [hrest]
  have hs0 : signVec n hn i0 = 1 := by simp [signVec, i0]
  have hs1 : signVec n hn i1 = -1 := by simp [signVec, i0, i1, h01.symm]
  have hexp_cancel0 : ∀ k : Fin n,
      Real.exp (-(2 * (1 : ℝ) * w x)) * Real.exp (2 * ((1 : ℝ) - signVec n hn k) * w x) =
        Real.exp (-(2 * signVec n hn k * w x)) := by
    intro k; rw [← Real.exp_add]; congr 1; ring
  have hexp_cancel1 : ∀ k : Fin n,
      Real.exp (-(2 * (-1 : ℝ) * w x)) * Real.exp (2 * ((-1 : ℝ) - signVec n hn k) * w x) =
        Real.exp (-(2 * signVec n hn k * w x)) := by
    intro k; rw [← Real.exp_add]; congr 1; ring
  rw [hs0, hs1]
  have hsum0 :
      Real.exp (-(2 * (1 : ℝ) * w x)) *
        (1 * ∑ k : Fin n, Real.exp (2 * ((1 : ℝ) - signVec n hn k) * w x) *
          (partialDeriv k (partialDeriv k w) x - 2 * signVec n hn k * (partialDeriv k w x) ^ 2)) =
      ∑ k : Fin n, Real.exp (-(2 * signVec n hn k * w x)) *
        (partialDeriv k (partialDeriv k w) x - 2 * signVec n hn k * (partialDeriv k w x) ^ 2) := by
    rw [one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, hexp_cancel0]
  have hsum1 :
      Real.exp (-(2 * (-1 : ℝ) * w x)) *
        ((-1) * ∑ k : Fin n, Real.exp (2 * ((-1 : ℝ) - signVec n hn k) * w x) *
          (partialDeriv k (partialDeriv k w) x - 2 * signVec n hn k * (partialDeriv k w x) ^ 2)) =
      -(∑ k : Fin n, Real.exp (-(2 * signVec n hn k * w x)) *
        (partialDeriv k (partialDeriv k w) x - 2 * signVec n hn k * (partialDeriv k w x) ^ 2)) := by
    rw [neg_one_mul, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, hexp_cancel1]
  have hneg2 : -(2 * (1 : ℝ) * w x) = -2 * w x := by ring
  have hpos2 : -(2 * (-1 : ℝ) * w x) = 2 * w x := by ring
  have hlhs0 :
      Real.exp (-(2 * (1 : ℝ) * w x)) *
        (2 * 1 * partialDeriv i0 (partialDeriv i0 w) x - 2 * (1 + 1 ^ 2) * (partialDeriv i0 w x) ^ 2 -
          1 * ∑ k : Fin n, Real.exp (2 * (1 - signVec n hn k) * w x) *
            (partialDeriv k (partialDeriv k w) x - 2 * signVec n hn k * (partialDeriv k w x) ^ 2)) =
      Real.exp (-2 * w x) * (2 * partialDeriv i0 (partialDeriv i0 w) x - 4 * (partialDeriv i0 w x) ^ 2) -
      ∑ k : Fin n, Real.exp (-(2 * signVec n hn k * w x)) *
        (partialDeriv k (partialDeriv k w) x - 2 * signVec n hn k * (partialDeriv k w x) ^ 2) := by
    rw [mul_sub, hsum0, hneg2]; ring
  have hlhs1 :
      Real.exp (-(2 * (-1 : ℝ) * w x)) *
        (2 * (-1) * partialDeriv i1 (partialDeriv i1 w) x - 2 * (1 + (-1) ^ 2) * (partialDeriv i1 w x) ^ 2 -
          (-1) * ∑ k : Fin n, Real.exp (2 * ((-1) - signVec n hn k) * w x) *
            (partialDeriv k (partialDeriv k w) x - 2 * signVec n hn k * (partialDeriv k w x) ^ 2)) =
      Real.exp (2 * w x) * (-2 * partialDeriv i1 (partialDeriv i1 w) x - 4 * (partialDeriv i1 w x) ^ 2) +
      ∑ k : Fin n, Real.exp (-(2 * signVec n hn k * w x)) *
        (partialDeriv k (partialDeriv k w) x - 2 * signVec n hn k * (partialDeriv k w x) ^ 2) := by
    rw [mul_sub, hsum1, hpos2]; ring
  rw [hlhs0, hlhs1]
  ring

lemma ricciNormSq_gW_ge {n : ℕ} (hn : 4 < n) (w : Rn n → ℝ) (x : Rn n) :
    let i0 : Fin n := ⟨0, by omega⟩
    (Real.exp (-2 * w x) * ricciTensor (gW n hn w) i0 i0 x) ^ 2 ≤ ricciNormSq (gW n hn w) x := by
  intro i0
  unfold ricciNormSq
  have hinv : (gW n hn w x)⁻¹ =
      Matrix.diagonal (fun l => Real.exp (-(2 * signVec n hn l * w x))) :=
    inv_diagonal_exp _
  rw [hinv]
  have hterm : ∀ i j : Fin n,
      ∑ k : Fin n, ∑ l : Fin n,
        Matrix.diagonal (fun m => Real.exp (-(2 * signVec n hn m * w x))) i k *
        Matrix.diagonal (fun m => Real.exp (-(2 * signVec n hn m * w x))) j l *
        ricciTensor (gW n hn w) i j x * ricciTensor (gW n hn w) k l x =
      Real.exp (-(2 * signVec n hn i * w x)) * Real.exp (-(2 * signVec n hn j * w x)) *
        (ricciTensor (gW n hn w) i j x) ^ 2 := by
    intro i j
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp only [Matrix.diagonal_apply_eq]; ring
      · intro l _ hlj; simp [Matrix.diagonal_apply_ne _ (Ne.symm hlj)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro k _ hki
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [Matrix.diagonal_apply_ne _ (Ne.symm hki)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hterm]
  have hnonneg : ∀ i j : Fin n,
      0 ≤ Real.exp (-(2 * signVec n hn i * w x)) * Real.exp (-(2 * signVec n hn j * w x)) *
        (ricciTensor (gW n hn w) i j x) ^ 2 :=
    fun i j => mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (sq_nonneg _)
  have hle1 :
      Real.exp (-(2 * signVec n hn i0 * w x)) * Real.exp (-(2 * signVec n hn i0 * w x)) *
        (ricciTensor (gW n hn w) i0 i0 x) ^ 2 ≤
      ∑ j : Fin n, Real.exp (-(2 * signVec n hn i0 * w x)) * Real.exp (-(2 * signVec n hn j * w x)) *
        (ricciTensor (gW n hn w) i0 j x) ^ 2 :=
    Finset.single_le_sum (fun j _ => hnonneg i0 j) (Finset.mem_univ i0)
  have hle2 :
      (∑ j : Fin n, Real.exp (-(2 * signVec n hn i0 * w x)) * Real.exp (-(2 * signVec n hn j * w x)) *
        (ricciTensor (gW n hn w) i0 j x) ^ 2) ≤
      ∑ i : Fin n, ∑ j : Fin n,
        Real.exp (-(2 * signVec n hn i * w x)) * Real.exp (-(2 * signVec n hn j * w x)) *
        (ricciTensor (gW n hn w) i j x) ^ 2 :=
    Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hnonneg i j) (Finset.mem_univ i0)
  have hs0 : signVec n hn i0 = 1 := by simp [signVec, i0]
  have heq : (Real.exp (-2 * w x) * ricciTensor (gW n hn w) i0 i0 x) ^ 2 =
      Real.exp (-(2 * signVec n hn i0 * w x)) * Real.exp (-(2 * signVec n hn i0 * w x)) *
        (ricciTensor (gW n hn w) i0 i0 x) ^ 2 := by
    rw [hs0]
    have : -(2 * (1 : ℝ) * w x) = -2 * w x := by ring
    rw [this]; ring
  linarith

/-! ### 5. Construction of the perturbed metric family `gMetric n hn m` on `S^n` -/

noncomputable def bumpChi : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def sigmaBg {n : ℕ} (x : Rn n) : ℝ :=
  (1 - bumpChi (sqNorm x)) * fRound x

lemma contDiff_sigmaBg {n : ℕ} : ContDiff ℝ ∞ (sigmaBg (n := n)) := by
  unfold sigmaBg
  have hchi : ContDiff ℝ ∞ (fun x : Rn n => bumpChi (sqNorm x)) :=
    (bumpChi.contDiff).comp contDiff_sqNorm
  exact (contDiff_const.sub hchi).mul contDiff_fRound

lemma sigmaBg_eq_zero_of_sqNorm_le {n : ℕ} {x : Rn n} (hx : sqNorm x ≤ 1 / 4) :
    sigmaBg x = 0 := by
  unfold sigmaBg
  have hmem : sqNorm x ∈ Metric.closedBall (0 : ℝ) bumpChi.rIn := by
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, bumpChi]
    rwa [abs_of_nonneg (sqNorm_nonneg x)]
  rw [bumpChi.one_of_mem_closedBall hmem, sub_self, zero_mul]

lemma sigmaBg_eq_fRound_of_one_le {n : ℕ} {x : Rn n} (hx : 1 ≤ sqNorm x) :
    sigmaBg x = fRound x := by
  unfold sigmaBg
  have hdist : bumpChi.rOut ≤ dist (sqNorm x) 0 := by
    simp only [dist_zero_right, Real.norm_eq_abs, bumpChi]
    rwa [abs_of_nonneg (sqNorm_nonneg x)]
  rw [bumpChi.zero_of_le_dist hdist, sub_zero, one_mul]

noncomputable def boxRadius (n : ℕ) : ℝ := 1 / (4 * (n : ℝ))

lemma boxRadius_pos {n : ℕ} (hn : 4 < n) : 0 < boxRadius n := by
  unfold boxRadius
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  positivity

noncomputable def bumpEta (n : ℕ) (hn : 4 < n) : ContDiffBump (0 : ℝ) where
  rIn := boxRadius n / 2
  rOut := boxRadius n
  rIn_pos := half_pos (boxRadius_pos hn)
  rIn_lt_rOut := half_lt_self (boxRadius_pos hn)

noncomputable def bumpPsi (n : ℕ) (hn : 4 < n) (x : Rn n) : ℝ :=
  ∏ i : Fin n, bumpEta n hn (x i)

lemma contDiff_finsetProd {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F : ι → Rn n → ℝ) (hF : ∀ i ∈ s, ContDiff ℝ ∞ (F i)) :
    ContDiff ℝ ∞ (fun x => ∏ i ∈ s, F i x) := by
  induction s using Finset.induction with
  | empty => simp [contDiff_const]
  | insert a s ha ih =>
    have heq : (fun x => ∏ i ∈ insert a s, F i x) = fun x => F a x * ∏ i ∈ s, F i x := by
      ext x; rw [Finset.prod_insert ha]
    rw [heq]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma contDiff_bumpPsi (n : ℕ) (hn : 4 < n) : ContDiff ℝ ∞ (bumpPsi n hn) := by
  unfold bumpPsi
  exact contDiff_finsetProd Finset.univ (fun i x => bumpEta n hn (x i)) fun i _ =>
    (bumpEta n hn).contDiff.comp (contDiff_coord i)

noncomputable def waveW (n : ℕ) (hn : 4 < n) (m : ℕ) (x : Rn n) : ℝ :=
  let i2 : Fin n := ⟨2, by omega⟩
  (1 / ((m : ℝ) ^ 3)) * bumpPsi n hn x * Real.cos (((m : ℝ) ^ 2) * x i2)

lemma contDiff_waveW (n : ℕ) (hn : 4 < n) (m : ℕ) : ContDiff ℝ ∞ (waveW n hn m) := by
  unfold waveW
  have hcos : ContDiff ℝ ∞ (fun x : Rn n => Real.cos (((m : ℝ) ^ 2) * x ⟨2, by omega⟩)) :=
    Real.contDiff_cos.comp (contDiff_const.mul (contDiff_coord _))
  exact (contDiff_const.mul (contDiff_bumpPsi n hn)).mul hcos

lemma waveW_eq_zero_of_exists_ge {n : ℕ} (hn : 4 < n) (m : ℕ) {x : Rn n}
    (hx : ∃ i : Fin n, boxRadius n ≤ |x i|) : waveW n hn m x = 0 := by
  rcases hx with ⟨i, hi⟩
  unfold waveW bumpPsi
  have h0 : bumpEta n hn (x i) = 0 := by
    apply (bumpEta n hn).zero_of_le_dist
    simpa [dist_zero_right, Real.norm_eq_abs, bumpEta] using hi
  rw [Finset.prod_eq_zero (Finset.mem_univ i) h0]
  ring

lemma sqNorm_lt_quarter_of_box {n : ℕ} (hn : 4 < n) {x : Rn n}
    (hx : ∀ i : Fin n, |x i| ≤ boxRadius n) : sqNorm x < 1 / 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hle : sqNorm x ≤ (n : ℝ) * (boxRadius n) ^ 2 := by
    unfold sqNorm
    calc ∑ i : Fin n, (x i) ^ 2
        ≤ ∑ _i : Fin n, (boxRadius n) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (x i), boxRadius_pos hn]) (hx i)
      _ = (n : ℝ) * (boxRadius n) ^ 2 := by simp
  have hval : (n : ℝ) * (boxRadius n) ^ 2 = 1 / (16 * (n : ℝ)) := by
    unfold boxRadius; field_simp [hn_pos.ne']; ring
  have hlt : 1 / (16 * (n : ℝ)) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  linarith

lemma waveW_eq_zero_of_quarter_le_sqNorm {n : ℕ} (hn : 4 < n) (m : ℕ) {x : Rn n}
    (hx : 1 / 4 ≤ sqNorm x) : waveW n hn m x = 0 := by
  apply waveW_eq_zero_of_exists_ge hn m
  by_contra h
  push Not at h
  have hlt := sqNorm_lt_quarter_of_box hn (fun i => (h i).le)
  linarith

noncomputable def expF (n : ℕ) (hn : 4 < n) (m : ℕ) (i : Fin n) (x : Rn n) : ℝ :=
  sigmaBg x + signVec n hn i * waveW n hn m x

lemma contDiff_expF (n : ℕ) (hn : 4 < n) (m : ℕ) (i : Fin n) :
    ContDiff ℝ ∞ (expF n hn m i) :=
  contDiff_sigmaBg.add (contDiff_const.mul (contDiff_waveW n hn m))

noncomputable def gNMet (n : ℕ) (hn : 4 < n) (m : ℕ) (x : Rn n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => Real.exp (2 * expF n hn m i x)

noncomputable def gBgMet (n : ℕ) (x : Rn n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun _ => Real.exp (2 * sigmaBg x)

noncomputable def gSMet (n : ℕ) (hn : 4 < n) (m : ℕ) (z : Rn n) :
    Matrix (Fin n) (Fin n) ℝ :=
  if sqNorm z ≤ 1 then
    (4 / (1 + sqNorm z) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
  else
    (stereoJacobian z).transpose * gNMet n hn m (stereoTransition z) * stereoJacobian z

lemma gNMet_eq_gRound_of_one_le {n : ℕ} (hn : 4 < n) (m : ℕ) {y : Rn n} (hy : 1 ≤ sqNorm y) :
    gNMet n hn m y = gRound n y := by
  ext i j
  have hw : waveW n hn m y = 0 := waveW_eq_zero_of_quarter_le_sqNorm hn m (by linarith)
  have hs : sigmaBg y = fRound y := sigmaBg_eq_fRound_of_one_le hy
  simp [gNMet, gRound, expF, hw, hs]

lemma gNMet_eq_gW_of_sqNorm_le {n : ℕ} (hn : 4 < n) (m : ℕ) {y : Rn n} (hy : sqNorm y ≤ 1 / 4) :
    gNMet n hn m y = gW n hn (waveW n hn m) y := by
  ext a b
  simp [gNMet, gW, expF, sigmaBg_eq_zero_of_sqNorm_le hy, mul_assoc]

lemma gSMet_eq_pullback {n : ℕ} (hn : 4 < n) (m : ℕ) {z : Rn n} (hz : z ≠ 0) :
    gSMet n hn m z =
      (stereoJacobian z).transpose * gNMet n hn m (stereoTransition z) * stereoJacobian z := by
  unfold gSMet
  by_cases hle : sqNorm z ≤ 1
  · simp only [hle, ↓reduceIte]
    have hpos : 0 < sqNorm z := sqNorm_pos_of_ne_zero hz
    have hinv : 1 ≤ sqNorm (stereoTransition z) := by
      rw [sqNorm_stereoTransition hz]
      exact (one_le_inv₀ hpos).mpr hle
    rw [gNMet_eq_gRound_of_one_le hn m hinv, gRound_eq_smul_one,
        stereoJacobian_pullback_round hz]
  · simp [hle]

lemma contDiff_gNMet (n : ℕ) (hn : 4 < n) (m : ℕ) (i j : Fin n) :
    ContDiff ℝ ∞ (fun x => gNMet n hn m x i j) := by
  by_cases hij : i = j
  · subst hij
    have heq : (fun x => gNMet n hn m x i i) = fun x => Real.exp (2 * expF n hn m i x) := by
      ext x; simp [gNMet, Matrix.diagonal]
    rw [heq]
    exact (contDiff_const.mul (contDiff_expF n hn m i)).exp
  · have heq : (fun x => gNMet n hn m x i j) = fun _ => 0 := by
      ext x; simp [gNMet, Matrix.diagonal, hij]
    rw [heq]
    exact contDiff_const

lemma contDiff_gSMet (n : ℕ) (hn : 4 < n) (m : ℕ) (i j : Fin n) :
    ContDiff ℝ ∞ (fun z => gSMet n hn m z i j) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : sqNorm z < 1
  · have hopen : IsOpen {y : Rn n | sqNorm y < 1} :=
      isOpen_lt contDiff_sqNorm.continuous continuous_const
    have hev : (fun y => gSMet n hn m y i j) =ᶠ[𝓝 z]
        fun y => ((4 / (1 + sqNorm y) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hz) fun y hy => ?_
      have hyle : sqNorm y ≤ 1 := le_of_lt (show sqNorm y < 1 from hy)
      simp [gSMet, hyle]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    by_cases hij : i = j
    · subst hij
      have hcd : ContDiff ℝ ∞ (fun y : Rn n => 4 / (1 + sqNorm y) ^ 2) :=
        contDiff_const.div ((contDiff_const.add contDiff_sqNorm).pow 2)
          (fun y => pow_ne_zero 2 (one_add_sqNorm_pos y).ne')
      simpa [Matrix.one_apply] using hcd.contDiffAt
    · simpa [Matrix.one_apply, hij] using contDiffAt_const
  · push Not at hz
    have hpos : 0 < sqNorm z := by linarith
    have hopen : IsOpen {y : Rn n | (0 : ℝ) < sqNorm y} :=
      isOpen_lt continuous_const contDiff_sqNorm.continuous
    have hev : (fun y => gSMet n hn m y i j) =ᶠ[𝓝 z]
        fun y => ((stereoJacobian y).transpose * gNMet n hn m (stereoTransition y) *
          stereoJacobian y) i j := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hpos) fun y hy => ?_
      have hy0 : y ≠ 0 := by
        intro h; have : (0 : ℝ) < sqNorm y := hy; rw [h] at this; simp [sqNorm] at this
      exact congrFun (congrFun (gSMet_eq_pullback hn m hy0) i) j
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have htau : ContDiffAt ℝ ∞ (stereoTransition (n := n)) z := by
      rw [contDiffAt_pi]
      intro a
      exact (contDiff_coord a).contDiffAt.div contDiff_sqNorm.contDiffAt hpos.ne'
    have hJ : ∀ a b : Fin n, ContDiffAt ℝ ∞ (fun y => stereoJacobian y a b) z := by
      intro a b
      unfold stereoJacobian
      simp only [Matrix.of_apply]
      have h1 : ContDiffAt ℝ ∞ (fun y : Rn n => (if a = b then (1 : ℝ) else 0) / sqNorm y) z :=
        contDiffAt_const.div contDiff_sqNorm.contDiffAt hpos.ne'
      have h2 : ContDiffAt ℝ ∞ (fun y : Rn n => 2 * y a * y b / (sqNorm y) ^ 2) z :=
        ((contDiffAt_const.mul (contDiff_coord a).contDiffAt).mul
          (contDiff_coord b).contDiffAt).div
          (contDiff_sqNorm.contDiffAt.pow 2) (pow_ne_zero 2 hpos.ne')
      exact h1.sub h2
    have hpull :
        (fun y => ((stereoJacobian y).transpose * gNMet n hn m (stereoTransition y) *
          stereoJacobian y) i j) =
        fun y => ∑ k : Fin n, ∑ l : Fin n,
          stereoJacobian y l i * gNMet n hn m (stereoTransition y) l k * stereoJacobian y k j := by
      ext y
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [hpull]
    refine ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ => ?_
    have hmid : ContDiffAt ℝ ∞ (fun y => gNMet n hn m (stereoTransition y) l k) z :=
      (contDiff_gNMet n hn m l k).contDiffAt.comp z htau
    exact ((hJ l i).mul hmid).mul (hJ k j)

noncomputable def gMetric (n : ℕ) (hn : 4 < n) (m : ℕ) : SphereRiemannianMetric n where
  gN := gNMet n hn m
  gS := gSMet n hn m
  gN_smooth := contDiff_gNMet n hn m
  gS_smooth := contDiff_gSMet n hn m
  gN_posDef := fun x => Matrix.posDef_diagonal_iff.mpr fun _ => Real.exp_pos _
  gS_posDef := fun z => by
    unfold gSMet
    by_cases hle : sqNorm z ≤ 1
    · simp only [hle, ↓reduceIte]
      have hpos : 0 < 4 / (1 + sqNorm z) ^ 2 :=
        div_pos (by norm_num) (pow_pos (one_add_sqNorm_pos z) 2)
      have heq : (4 / (1 + sqNorm z) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) =
          Matrix.diagonal (fun _ => 4 / (1 + sqNorm z) ^ 2) := by
        ext i j; simp [Matrix.diagonal, Matrix.one_apply]
      rw [heq]
      exact Matrix.posDef_diagonal_iff.mpr fun _ => hpos
    · simp only [hle, ↓reduceIte]
      have hz : z ≠ 0 := by intro h; apply hle; simp [h, sqNorm]
      exact posDef_conj_stereoJacobian
        (Matrix.posDef_diagonal_iff.mpr fun _ => Real.exp_pos _) hz
  compat := fun y hy => by
    have htau : stereoTransition y ≠ 0 := stereoTransition_ne_zero hy
    rw [gSMet_eq_pullback hn m htau, stereoTransition_involutive hy]
    rw [stereoJacobian_transpose, stereoJacobian_transpose]
    have hassoc :
        stereoJacobian y *
          (stereoJacobian (stereoTransition y) * gNMet n hn m y *
            stereoJacobian (stereoTransition y)) *
          stereoJacobian y =
        (stereoJacobian y * stereoJacobian (stereoTransition y)) * gNMet n hn m y *
          (stereoJacobian (stereoTransition y) * stereoJacobian y) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, stereoJacobian_mul_stereoTransition hy, Matrix.one_mul]
    have hcomm : stereoJacobian (stereoTransition y) * stereoJacobian y = 1 := by
      have := stereoJacobian_mul_stereoTransition htau
      rwa [stereoTransition_involutive hy] at this
    rw [hcomm, Matrix.mul_one]

/-! ### 6. Continuity and integrability of `paneitzIntegrand n (gNMet n hn m)` -/

lemma continuous_paneitzIntegrand_diag {n : ℕ} {f : Fin n → Rn n → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    Continuous (paneitzIntegrand n (fun x => Matrix.diagonal fun i => Real.exp (2 * f i x))) := by
  let g : Rn n → Matrix (Fin n) (Fin n) ℝ :=
    fun x => Matrix.diagonal fun i => Real.exp (2 * f i x)
  have hg_cd : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have : (fun x => g x i i) = fun x => Real.exp (2 * f i x) := by ext x; simp [g]
      rw [this]; exact (contDiff_const.mul (hf i)).exp
    · have : (fun x => g x i j) = fun _ => 0 := by ext x; simp [g, Matrix.diagonal, hij]
      rw [this]; exact contDiff_const
  have hginv_cd : ∀ i j, ContDiff ℝ ∞ (fun x => (g x)⁻¹ i j) := by
    intro i j
    have hinv : ∀ x, (g x)⁻¹ = Matrix.diagonal (fun l => Real.exp (-(2 * f l x))) :=
      fun x => inv_diagonal_exp _
    simp_rw [hinv]
    by_cases hij : i = j
    · subst hij
      have : (fun x => Matrix.diagonal (fun l => Real.exp (-(2 * f l x))) i i) =
          fun x => Real.exp (-(2 * f i x)) := by ext x; simp
      rw [this]; exact ((contDiff_const.mul (hf i)).neg).exp
    · have : (fun x => Matrix.diagonal (fun l => Real.exp (-(2 * f l x))) i j) =
          fun _ => 0 := by ext x; simp [Matrix.diagonal, hij]
      rw [this]; exact contDiff_const
  have hG_cd : ∀ k i j, ContDiff ℝ ∞ (christoffel g k i j) := by
    intro k i j
    unfold christoffel
    refine contDiff_const.mul (ContDiff.sum fun l _ => (hginv_cd k l).mul ?_)
    exact ((contDiff_partialDeriv (hg_cd j l)).add (contDiff_partialDeriv (hg_cd i l))).sub
      (contDiff_partialDeriv (hg_cd i j))
  have hRic_cd : ∀ i j, ContDiff ℝ ∞ (ricciTensor g i j) := by
    intro i j
    unfold ricciTensor
    refine (ContDiff.sum fun k _ => (contDiff_partialDeriv (hG_cd k i j)).sub
      (contDiff_partialDeriv (hG_cd k i k))).add ?_
    exact ContDiff.sum fun k _ => ContDiff.sum fun l _ =>
      ((hG_cd k k l).mul (hG_cd l i j)).sub ((hG_cd k j l).mul (hG_cd l i k))
  have hR_cd : ContDiff ℝ ∞ (scalarCurvature g) :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hginv_cd i j).mul (hRic_cd i j)
  have hRic2_cd : ContDiff ℝ ∞ (ricciNormSq g) :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ => ContDiff.sum fun k _ => ContDiff.sum fun l _ =>
      (((hginv_cd i k).mul (hginv_cd j l)).mul (hRic_cd i j)).mul (hRic_cd k l)
  have hvol_cont : Continuous (volumeDensity g) := by
    unfold volumeDensity
    have hdet : Continuous (fun x => (g x).det) := by
      have : (fun x => (g x).det) = fun x => ∏ i : Fin n, Real.exp (2 * f i x) := by
        ext x; simp [g, Matrix.det_diagonal]
      rw [this]
      exact continuous_finsetProd _ fun i _ => ((contDiff_const.mul (hf i)).exp).continuous
    exact Real.continuous_sqrt.comp hdet
  unfold paneitzIntegrand
  exact (((contDiff_const.mul (hR_cd.pow 2)).sub (contDiff_const.mul hRic2_cd)).continuous).mul
    hvol_cont

lemma integrable_paneitzIntegrand_gNMet (n : ℕ) (hn : 4 < n) (m : ℕ) :
    Integrable (paneitzIntegrand n (gNMet n hn m)) := by
  let S : Set (Rn n) := {x | sqNorm x ≤ 2}
  have hS_meas : MeasurableSet S := isClosed_le contDiff_sqNorm.continuous continuous_const |>.measurableSet
  have hS_compact : IsCompact S := by
    have hsub : S ⊆ Metric.closedBall (0 : Rn n) 2 := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      rw [Real.norm_eq_abs]
      have hsq : (x i) ^ 2 ≤ 2 :=
        (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans hx
      have habs : |x i| ^ 2 ≤ 2 ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (x i)]
    exact (isCompact_closedBall (0 : Rn n) 2).of_isClosed_subset
      (isClosed_le contDiff_sqNorm.continuous continuous_const) hsub
  have hcont : Continuous (paneitzIntegrand n (gNMet n hn m)) :=
    continuous_paneitzIntegrand_diag (contDiff_expF n hn m)
  have hint_S : IntegrableOn (paneitzIntegrand n (gNMet n hn m)) S :=
    hcont.continuousOn.integrableOn_compact hS_compact
  have hint_Sc : IntegrableOn (paneitzIntegrand n (gNMet n hn m)) Sᶜ := by
    refine ((integrable_paneitzIntegrand_gRound n).integrableOn (s := Sᶜ)).congr_fun ?_
      hS_meas.compl
    intro x hx
    have hgt : 2 < sqNorm x := lt_of_not_ge hx
    have hopen : IsOpen {y : Rn n | 1 < sqNorm y} :=
      isOpen_lt continuous_const contDiff_sqNorm.continuous
    have hev : gRound n =ᶠ[𝓝 x] gNMet n hn m := by
      refine Filter.eventually_of_mem (hopen.mem_nhds (show (1 : ℝ) < sqNorm x by linarith)) fun y hy => ?_
      exact (gNMet_eq_gRound_of_one_le hn m (show (1 : ℝ) < sqNorm y from hy).le).symm
    exact paneitzIntegrand_congr_nhds hev
  rw [← integrableOn_univ, ← Set.union_compl_self S]
  exact hint_S.union hint_Sc

/-! ### 7. Uniform upper bound on `scalarCurvature` and lower bound on `ricciNormSq` -/

lemma exists_uniform_scalar_bound (n : ℕ) (hn : 4 < n) :
    ∃ M_R : ℝ, 0 ≤ M_R ∧ ∀ (m : ℕ), 1 ≤ m → ∀ x : Rn n,
      (∀ i : Fin n, |x i| ≤ boxRadius n) →
        |scalarCurvature (gNMet n hn m) x| ≤ M_R := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h02 : i0 ≠ i2 := fin0_ne_fin2 hn
  have h12 : i1 ≠ i2 := fin1_ne_fin2 hn
  let Q : Set (Rn n) := Set.univ.pi fun _ : Fin n => Set.Icc (-boxRadius n) (boxRadius n)
  have hQ_compact : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  have hpsi_cd := contDiff_bumpPsi n hn
  have hB1 : ∀ i : Fin n, ∃ B : ℝ, ∀ x ∈ Q, |partialDeriv i (bumpPsi n hn) x| ≤ B := fun i => by
    obtain ⟨B, hB⟩ := hQ_compact.exists_bound_of_continuousOn
      (contDiff_partialDeriv hpsi_cd).continuous.continuousOn
    exact ⟨B, fun x hx => by simpa [Real.norm_eq_abs] using hB x hx⟩
  have hB2 : ∀ i : Fin n, ∃ B : ℝ, ∀ x ∈ Q, |partialDeriv i (partialDeriv i (bumpPsi n hn)) x| ≤ B :=
    fun i => by
      obtain ⟨B, hB⟩ := hQ_compact.exists_bound_of_continuousOn
        (contDiff_partialDeriv (contDiff_partialDeriv hpsi_cd)).continuous.continuousOn
      exact ⟨B, fun x hx => by simpa [Real.norm_eq_abs] using hB x hx⟩
  choose B1 hB1 using hB1
  choose B2 hB2 using hB2
  let B : ℝ := max 1 (max (Finset.univ.sup' ⟨i0, Finset.mem_univ _⟩ B1)
                          (Finset.univ.sup' ⟨i0, Finset.mem_univ _⟩ B2))
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  have hB1_le : ∀ i x, x ∈ Q → |partialDeriv i (bumpPsi n hn) x| ≤ B := fun i x hx =>
    (hB1 i x hx).trans ((Finset.le_sup' B1 (Finset.mem_univ i)).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  have hB2_le : ∀ i x, x ∈ Q → |partialDeriv i (partialDeriv i (bumpPsi n hn)) x| ≤ B := fun i x hx =>
    (hB2 i x hx).trans ((Finset.le_sup' B2 (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨4 * Real.exp 2 * (B + 2 * B ^ 2) + 2 * (n : ℝ) * (B + 1) ^ 2, by positivity, ?_⟩
  intro m hm x hx
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm3_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm_ge1
  have hinv_m3 : 1 / (m : ℝ) ^ 3 ≤ 1 := div_le_one_of_le₀ hm3_ge1 (by positivity)
  have hxQ : x ∈ Q := fun i _ => abs_le.mp (hx i)
  have hsq_lt : sqNorm x < 1 / 4 := sqNorm_lt_quarter_of_box hn hx
  have hopen : IsOpen {y : Rn n | sqNorm y < 1 / 4} :=
    isOpen_lt contDiff_sqNorm.continuous continuous_const
  have hev_g : gNMet n hn m =ᶠ[𝓝 x] gW n hn (waveW n hn m) := by
    refine Filter.eventually_of_mem (hopen.mem_nhds hsq_lt) fun y hy => ?_
    exact gNMet_eq_gW_of_sqNorm_le hn m (show sqNorm y < 1 / 4 from hy).le
  have hR_eq : scalarCurvature (gNMet n hn m) x = scalarCurvature (gW n hn (waveW n hn m)) x := by
    unfold scalarCurvature
    rw [hev_g.self_of_nhds]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [ricciTensor_congr_nhds hev_g]
  rw [hR_eq, scalarCurvature_gW hn (contDiff_waveW n hn m) x]
  have hpsi_le : |bumpPsi n hn x| ≤ 1 := by
    unfold bumpPsi
    rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (bumpEta n hn).nonneg)]
    exact Finset.prod_le_one (fun i _ => (bumpEta n hn).nonneg) (fun i _ => (bumpEta n hn).le_one)
  have hw_le : |waveW n hn m x| ≤ 1 := by
    unfold waveW
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    calc 1 / (m : ℝ) ^ 3 * |bumpPsi n hn x| * |Real.cos ((m : ℝ) ^ 2 * x i2)|
        ≤ 1 * 1 * 1 := by
          refine mul_le_mul (mul_le_mul hinv_m3 hpsi_le (abs_nonneg _) zero_le_one)
            (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
      _ = 1 := by ring
  have hexp_pos : Real.exp (2 * waveW n hn m x) ≤ Real.exp 2 :=
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp hw_le).2])
  have hexp_neg : Real.exp (-2 * waveW n hn m x) ≤ Real.exp 2 :=
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp hw_le).1])
  have hcos_cd : ContDiff ℝ ∞ (fun z : Rn n => Real.cos ((m : ℝ) ^ 2 * z i2)) :=
    Real.contDiff_cos.comp (contDiff_const.mul (contDiff_coord i2))
  have hdw_eq : ∀ i : Fin n, ∀ y : Rn n,
      partialDeriv i (waveW n hn m) y =
        (1 / (m : ℝ) ^ 3) * (partialDeriv i (bumpPsi n hn) y * Real.cos ((m : ℝ) ^ 2 * y i2) +
          bumpPsi n hn y * (if i = i2 then -((m : ℝ) ^ 2) * Real.sin ((m : ℝ) ^ 2 * y i2) else 0)) := by
    intro i y
    unfold waveW
    have hcd1 : DifferentiableAt ℝ (bumpPsi n hn) y := hpsi_cd.differentiable (by simp) y
    have hcd2 : DifferentiableAt ℝ (fun z : Rn n => Real.cos ((m : ℝ) ^ 2 * z i2)) y :=
      hcos_cd.differentiable (by simp) y
    have hcd12 : DifferentiableAt ℝ (fun z => bumpPsi n hn z * Real.cos ((m : ℝ) ^ 2 * z i2)) y :=
      hcd1.mul hcd2
    have hfn : (fun z : Rn n => 1 / (m : ℝ) ^ 3 * bumpPsi n hn z * Real.cos ((m : ℝ) ^ 2 * z i2)) =
        fun z => (1 / (m : ℝ) ^ 3) * (bumpPsi n hn z * Real.cos ((m : ℝ) ^ 2 * z i2)) := by
      ext z; ring
    rw [hfn, partialDeriv_const_mul _ hcd12, partialDeriv_mul hcd1 hcd2]
    have hcos_d : partialDeriv i (fun z : Rn n => Real.cos ((m : ℝ) ^ 2 * z i2)) y =
        if i = i2 then -((m : ℝ) ^ 2) * Real.sin ((m : ℝ) ^ 2 * y i2) else 0 := by
      rw [partialDeriv_comp_real (Real.hasDerivAt_cos _)
            ((contDiff_const.mul (contDiff_coord i2)).differentiable (by simp) y),
          partialDeriv_const_mul _ (differentiableAt_coord i2 y),
          partialDeriv_coord]
      by_cases h : i = i2
      · subst h; simp; ring
      · simp [h, Ne.symm h]
    rw [hcos_d]
  have hdw_ne : ∀ i : Fin n, i ≠ i2 → |partialDeriv i (waveW n hn m) x| ≤ B := by
    intro i hi
    rw [hdw_eq i x]
    simp only [hi, ↓reduceIte, mul_zero, add_zero]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    calc 1 / (m : ℝ) ^ 3 * (|partialDeriv i (bumpPsi n hn) x| * |Real.cos ((m : ℝ) ^ 2 * x i2)|)
        ≤ 1 * (B * 1) := by
          refine mul_le_mul hinv_m3
            (mul_le_mul (hB1_le i x hxQ) (Real.abs_cos_le_one _) (abs_nonneg _) (by linarith))
            (by positivity) zero_le_one
      _ = B := by ring
  have hdw_any : ∀ i : Fin n, |partialDeriv i (waveW n hn m) x| ≤ B + 1 := by
    intro i
    by_cases hi : i = i2
    · rw [hdw_eq i x, hi]
      simp only [↓reduceIte]
      have h2 : 1 / (m : ℝ) ^ 3 * (m : ℝ) ^ 2 ≤ 1 := by
        have : 1 / (m : ℝ) ^ 3 * (m : ℝ) ^ 2 = 1 / (m : ℝ) := by field_simp [hm_pos.ne']
        rw [this]
        exact div_le_one_of_le₀ hm_ge1 hm_pos.le
      calc |1 / (m : ℝ) ^ 3 * (partialDeriv i2 (bumpPsi n hn) x * Real.cos ((m : ℝ) ^ 2 * x i2) +
              bumpPsi n hn x * (-((m : ℝ) ^ 2) * Real.sin ((m : ℝ) ^ 2 * x i2)))|
          = |1 / (m : ℝ) ^ 3 * (partialDeriv i2 (bumpPsi n hn) x * Real.cos ((m : ℝ) ^ 2 * x i2)) +
              (1 / (m : ℝ) ^ 3 * (m : ℝ) ^ 2) * (-(bumpPsi n hn x * Real.sin ((m : ℝ) ^ 2 * x i2)))| := by
            congr 1; ring
        _ ≤ |1 / (m : ℝ) ^ 3 * (partialDeriv i2 (bumpPsi n hn) x * Real.cos ((m : ℝ) ^ 2 * x i2))| +
            |(1 / (m : ℝ) ^ 3 * (m : ℝ) ^ 2) * (-(bumpPsi n hn x * Real.sin ((m : ℝ) ^ 2 * x i2)))| :=
            abs_add_le _ _
        _ ≤ B + 1 := by
            have ha : |1 / (m : ℝ) ^ 3 * (partialDeriv i2 (bumpPsi n hn) x * Real.cos ((m : ℝ) ^ 2 * x i2))| ≤ B := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
              calc 1 / (m : ℝ) ^ 3 * (|partialDeriv i2 (bumpPsi n hn) x| * |Real.cos ((m : ℝ) ^ 2 * x i2)|)
                  ≤ 1 * (B * 1) := mul_le_mul hinv_m3 (mul_le_mul (hB1_le i2 x hxQ) (Real.abs_cos_le_one _)
                      (abs_nonneg _) (by linarith)) (by positivity) zero_le_one
                _ = B := by ring
            have hb : |(1 / (m : ℝ) ^ 3 * (m : ℝ) ^ 2) * (-(bumpPsi n hn x * Real.sin ((m : ℝ) ^ 2 * x i2)))| ≤ 1 := by
              rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (m : ℝ) ^ 3 * (m : ℝ) ^ 2),
                  abs_neg, abs_mul]
              calc (1 / (m : ℝ) ^ 3 * (m : ℝ) ^ 2) * (|bumpPsi n hn x| * |Real.sin ((m : ℝ) ^ 2 * x i2)|)
                  ≤ 1 * (1 * 1) := mul_le_mul h2 (mul_le_mul hpsi_le (Real.abs_sin_le_one _)
                      (abs_nonneg _) zero_le_one) (by positivity) zero_le_one
                _ = 1 := by ring
            linarith
    · linarith [hdw_ne i hi]
  have hd2w_ne : ∀ i : Fin n, i ≠ i2 → |partialDeriv i (partialDeriv i (waveW n hn m)) x| ≤ B := by
    intro i hi
    have hfn : partialDeriv i (waveW n hn m) =
        fun y => (1 / (m : ℝ) ^ 3) * (partialDeriv i (bumpPsi n hn) y * Real.cos ((m : ℝ) ^ 2 * y i2)) := by
      ext y; rw [hdw_eq i y]; simp [hi]
    rw [hfn]
    have hcd1 : DifferentiableAt ℝ (partialDeriv i (bumpPsi n hn)) x :=
      (contDiff_partialDeriv hpsi_cd).differentiable (by simp) x
    have hcd2 : DifferentiableAt ℝ (fun z : Rn n => Real.cos ((m : ℝ) ^ 2 * z i2)) x :=
      hcos_cd.differentiable (by simp) x
    have hcd12 : DifferentiableAt ℝ
        (fun z => partialDeriv i (bumpPsi n hn) z * Real.cos ((m : ℝ) ^ 2 * z i2)) x :=
      hcd1.mul hcd2
    rw [partialDeriv_const_mul _ hcd12, partialDeriv_mul hcd1 hcd2]
    have hcos_d : partialDeriv i (fun z : Rn n => Real.cos ((m : ℝ) ^ 2 * z i2)) x = 0 := by
      rw [partialDeriv_comp_real (Real.hasDerivAt_cos _)
            ((contDiff_const.mul (contDiff_coord i2)).differentiable (by simp) x),
          partialDeriv_const_mul _ (differentiableAt_coord i2 x),
          partialDeriv_coord]
      simp [hi.symm]
    rw [hcos_d, mul_zero, add_zero, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    calc 1 / (m : ℝ) ^ 3 * (|partialDeriv i (partialDeriv i (bumpPsi n hn)) x| *
            |Real.cos ((m : ℝ) ^ 2 * x i2)|)
        ≤ 1 * (B * 1) := mul_le_mul hinv_m3 (mul_le_mul (hB2_le i x hxQ) (Real.abs_cos_le_one _)
            (abs_nonneg _) (by linarith)) (by positivity) zero_le_one
      _ = B := by ring
  have hT0 : |2 * Real.exp (-2 * waveW n hn m x) *
      (partialDeriv i0 (partialDeriv i0 (waveW n hn m)) x - 2 * (partialDeriv i0 (waveW n hn m) x) ^ 2)| ≤
      2 * Real.exp 2 * (B + 2 * B ^ 2) := by
    rw [abs_mul, abs_of_pos (mul_pos (by norm_num) (Real.exp_pos _))]
    have hinner : |partialDeriv i0 (partialDeriv i0 (waveW n hn m)) x -
        2 * (partialDeriv i0 (waveW n hn m) x) ^ 2| ≤ B + 2 * B ^ 2 := by
      calc |partialDeriv i0 (partialDeriv i0 (waveW n hn m)) x -
              2 * (partialDeriv i0 (waveW n hn m) x) ^ 2|
          ≤ |partialDeriv i0 (partialDeriv i0 (waveW n hn m)) x| +
            |2 * (partialDeriv i0 (waveW n hn m) x) ^ 2| := abs_sub _ _
        _ = |partialDeriv i0 (partialDeriv i0 (waveW n hn m)) x| +
            2 * |partialDeriv i0 (waveW n hn m) x| ^ 2 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
        _ ≤ B + 2 * B ^ 2 := by
            have h1 := hd2w_ne i0 h02
            have h2 := hdw_ne i0 h02
            have hsq : |partialDeriv i0 (waveW n hn m) x| ^ 2 ≤ B ^ 2 :=
              sq_le_sq' (by linarith [abs_nonneg (partialDeriv i0 (waveW n hn m) x)]) h2
            linarith
    exact mul_le_mul (by linarith) hinner (abs_nonneg _) (by positivity)
  have hT1 : |2 * Real.exp (2 * waveW n hn m x) *
      (partialDeriv i1 (partialDeriv i1 (waveW n hn m)) x + 2 * (partialDeriv i1 (waveW n hn m) x) ^ 2)| ≤
      2 * Real.exp 2 * (B + 2 * B ^ 2) := by
    rw [abs_mul, abs_of_pos (mul_pos (by norm_num) (Real.exp_pos _))]
    have hinner : |partialDeriv i1 (partialDeriv i1 (waveW n hn m)) x +
        2 * (partialDeriv i1 (waveW n hn m) x) ^ 2| ≤ B + 2 * B ^ 2 := by
      calc |partialDeriv i1 (partialDeriv i1 (waveW n hn m)) x +
              2 * (partialDeriv i1 (waveW n hn m) x) ^ 2|
          ≤ |partialDeriv i1 (partialDeriv i1 (waveW n hn m)) x| +
            |2 * (partialDeriv i1 (waveW n hn m) x) ^ 2| := abs_add_le _ _
        _ = |partialDeriv i1 (partialDeriv i1 (waveW n hn m)) x| +
            2 * |partialDeriv i1 (waveW n hn m) x| ^ 2 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
        _ ≤ B + 2 * B ^ 2 := by
            have h1 := hd2w_ne i1 h12
            have h2 := hdw_ne i1 h12
            have hsq : |partialDeriv i1 (waveW n hn m) x| ^ 2 ≤ B ^ 2 :=
              sq_le_sq' (by linarith [abs_nonneg (partialDeriv i1 (waveW n hn m) x)]) h2
            linarith
    exact mul_le_mul (by linarith) hinner (abs_nonneg _) (by positivity)
  have hT2 : |2 * ∑ i ∈ (Finset.univ.erase i0).erase i1, (partialDeriv i (waveW n hn m) x) ^ 2| ≤
      2 * (n : ℝ) * (B + 1) ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    have hsum : ∑ i ∈ (Finset.univ.erase i0).erase i1, (partialDeriv i (waveW n hn m) x) ^ 2 ≤
        (n : ℝ) * (B + 1) ^ 2 := by
      calc ∑ i ∈ (Finset.univ.erase i0).erase i1, (partialDeriv i (waveW n hn m) x) ^ 2
          ≤ ∑ i : Fin n, (partialDeriv i (waveW n hn m) x) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ ≤ ∑ _i : Fin n, (B + 1) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (partialDeriv i (waveW n hn m) x)]) (hdw_any i)
        _ = (n : ℝ) * (B + 1) ^ 2 := by simp
    linarith
  have htri1 := abs_sub (2 * Real.exp (-2 * waveW n hn m x) *
      (partialDeriv i0 (partialDeriv i0 (waveW n hn m)) x - 2 * (partialDeriv i0 (waveW n hn m) x) ^ 2) -
      2 * Real.exp (2 * waveW n hn m x) *
      (partialDeriv i1 (partialDeriv i1 (waveW n hn m)) x + 2 * (partialDeriv i1 (waveW n hn m) x) ^ 2))
      (2 * ∑ i ∈ (Finset.univ.erase i0).erase i1, (partialDeriv i (waveW n hn m) x) ^ 2)
  have htri2 := abs_sub (2 * Real.exp (-2 * waveW n hn m x) *
      (partialDeriv i0 (partialDeriv i0 (waveW n hn m)) x - 2 * (partialDeriv i0 (waveW n hn m) x) ^ 2))
      (2 * Real.exp (2 * waveW n hn m x) *
      (partialDeriv i1 (partialDeriv i1 (waveW n hn m)) x + 2 * (partialDeriv i1 (waveW n hn m) x) ^ 2))
  linarith

lemma ricciNormSq_inner_lower (n : ℕ) (hn : 4 < n) {m : ℕ} (hm : 1 ≤ m) {x : Rn n}
    (hx : ∀ i : Fin n, |x i| < boxRadius n / 2) :
    let i2 : Fin n := ⟨2, by omega⟩
    ((m : ℝ) * Real.cos ((m : ℝ) ^ 2 * x i2)) ^ 2 ≤ ricciNormSq (gNMet n hn m) x := by
  intro i2
  let i0 : Fin n := ⟨0, by omega⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hbox : ∀ i : Fin n, |x i| ≤ boxRadius n := fun i =>
    le_of_lt ((hx i).trans (half_lt_self (boxRadius_pos hn)))
  have hsq_lt : sqNorm x < 1 / 4 := sqNorm_lt_quarter_of_box hn hbox
  have hopen1 : IsOpen {y : Rn n | sqNorm y < 1 / 4} :=
    isOpen_lt contDiff_sqNorm.continuous continuous_const
  have hev_g : gNMet n hn m =ᶠ[𝓝 x] gW n hn (waveW n hn m) := by
    refine Filter.eventually_of_mem (hopen1.mem_nhds hsq_lt) fun y hy => ?_
    exact gNMet_eq_gW_of_sqNorm_le hn m (show sqNorm y < 1 / 4 from hy).le
  have hric2_eq : ricciNormSq (gNMet n hn m) x = ricciNormSq (gW n hn (waveW n hn m)) x := by
    unfold ricciNormSq
    rw [hev_g.self_of_nhds]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [ricciTensor_congr_nhds hev_g, ricciTensor_congr_nhds hev_g]
  rw [hric2_eq]
  refine le_trans ?_ (ricciNormSq_gW_ge hn (waveW n hn m) x)
  let Uin : Set (Rn n) := Set.univ.pi fun _ => Set.Ioo (-(boxRadius n / 2)) (boxRadius n / 2)
  have hUin_open : IsOpen Uin := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hxUin : x ∈ Uin := fun i _ => abs_lt.mp (hx i)
  let wPure : Rn n → ℝ := fun y => (1 / (m : ℝ) ^ 3) * Real.cos ((m : ℝ) ^ 2 * y i2)
  have hev_w : waveW n hn m =ᶠ[𝓝 x] wPure := by
    refine Filter.eventually_of_mem (hUin_open.mem_nhds hxUin) fun y hy => ?_
    have hpsi1 : bumpPsi n hn y = 1 := by
      unfold bumpPsi
      refine Finset.prod_eq_one fun i _ => ?_
      apply (bumpEta n hn).one_of_mem_closedBall
      have hyi := abs_lt.mpr (hy i (Set.mem_univ i))
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, bumpEta] using hyi.le
    simp [waveW, wPure, hpsi1, i2]
  have hdw_eq : ∀ k : Fin n, partialDeriv k (waveW n hn m) =ᶠ[𝓝 x] partialDeriv k wPure := by
    intro k
    rcases eventually_nhds_iff.mp hev_w with ⟨V, hV, hVopen, hxV⟩
    refine eventually_nhds_iff.mpr ⟨V, fun y hy => ?_, hVopen, hxV⟩
    exact partialDeriv_congr_nhds (eventually_nhds_iff.mpr ⟨V, hV, hVopen, hy⟩)
  have hcos_cd : ContDiff ℝ ∞ (fun z : Rn n => Real.cos ((m : ℝ) ^ 2 * z i2)) :=
    Real.contDiff_cos.comp (contDiff_const.mul (contDiff_coord i2))
  have hsin_cd : ContDiff ℝ ∞ (fun z : Rn n => Real.sin ((m : ℝ) ^ 2 * z i2)) :=
    Real.contDiff_sin.comp (contDiff_const.mul (contDiff_coord i2))
  have hdw_pure : ∀ k : Fin n, ∀ y : Rn n,
      partialDeriv k wPure y =
        if k = i2 then -(1 / (m : ℝ)) * Real.sin ((m : ℝ) ^ 2 * y i2) else 0 := by
    intro k y
    unfold wPure
    rw [partialDeriv_const_mul _ (hcos_cd.differentiable (by simp) y),
        partialDeriv_comp_real (Real.hasDerivAt_cos _)
          ((contDiff_const.mul (contDiff_coord i2)).differentiable (by simp) y),
        partialDeriv_const_mul _ (differentiableAt_coord i2 y),
        partialDeriv_coord]
    by_cases hk : k = i2
    · subst hk; simp; field_simp [hm_pos.ne']
    · simp [hk, Ne.symm hk]
  have hd2w_pure : ∀ k : Fin n,
      partialDeriv k (partialDeriv k wPure) x =
        if k = i2 then -(m : ℝ) * Real.cos ((m : ℝ) ^ 2 * x i2) else 0 := by
    intro k
    have hfn : partialDeriv k wPure =
        fun y => if k = i2 then -(1 / (m : ℝ)) * Real.sin ((m : ℝ) ^ 2 * y i2) else 0 :=
      funext (hdw_pure k)
    rw [hfn]
    by_cases hk : k = i2
    · subst hk
      simp only [↓reduceIte]
      rw [partialDeriv_const_mul _ (hsin_cd.differentiable (by simp) x),
          partialDeriv_comp_real (Real.hasDerivAt_sin _)
            ((contDiff_const.mul (contDiff_coord i2)).differentiable (by simp) x),
          partialDeriv_const_mul _ (differentiableAt_coord i2 x),
          partialDeriv_coord]
      simp; field_simp [hm_pos.ne']
    · simp [hk, partialDeriv_const]
  have h02 : i0 ≠ i2 := fin0_ne_fin2 hn
  have h12 : (⟨1, by omega⟩ : Fin n) ≠ i2 := fin1_ne_fin2 hn
  have hs0 : signVec n hn i0 = 1 := by simp [signVec, i0]
  have hs2 : signVec n hn i2 = 0 := by simp [signVec, i0, i2, h02.symm, h12.symm]
  have hric00 :
      Real.exp (-2 * waveW n hn m x) * ricciTensor (gW n hn (waveW n hn m)) i0 i0 x =
        (m : ℝ) * Real.cos ((m : ℝ) ^ 2 * x i2) := by
    rw [ricciTensor_gW_diag hn (contDiff_waveW n hn m) i0 x, hs0]
    have hdw0 : partialDeriv i0 (waveW n hn m) x = 0 := by
      rw [(hdw_eq i0).self_of_nhds, hdw_pure]; simp [h02]
    have hd2w0 : partialDeriv i0 (partialDeriv i0 (waveW n hn m)) x = 0 := by
      rw [partialDeriv_congr_nhds (hdw_eq i0), hd2w_pure]; simp [h02]
    rw [hdw0, hd2w0]
    have hsum :
        ∑ k : Fin n,
          Real.exp (2 * ((1 : ℝ) - signVec n hn k) * waveW n hn m x) *
            (partialDeriv k (partialDeriv k (waveW n hn m)) x -
             2 * signVec n hn k * (partialDeriv k (waveW n hn m) x) ^ 2) =
        Real.exp (2 * waveW n hn m x) * (-(m : ℝ) * Real.cos ((m : ℝ) ^ 2 * x i2)) := by
      rw [Finset.sum_eq_single i2]
      · rw [hs2, partialDeriv_congr_nhds (hdw_eq i2), hd2w_pure]
        simp
      · intro k _ hki2
        rw [partialDeriv_congr_nhds (hdw_eq k), hd2w_pure, (hdw_eq k).self_of_nhds, hdw_pure]
        simp [hki2]
      · intro hi2; exact absurd (Finset.mem_univ i2) hi2
    rw [hsum]
    have hexp : Real.exp (-2 * waveW n hn m x) * Real.exp (2 * waveW n hn m x) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (-2 * waveW n hn m x) *
          (2 * 1 * 0 - 2 * (1 + 1 ^ 2) * 0 ^ 2 -
            1 * (Real.exp (2 * waveW n hn m x) * (-(m : ℝ) * Real.cos ((m : ℝ) ^ 2 * x i2))))
        = (Real.exp (-2 * waveW n hn m x) * Real.exp (2 * waveW n hn m x)) *
            ((m : ℝ) * Real.cos ((m : ℝ) ^ 2 * x i2)) := by ring
      _ = (m : ℝ) * Real.cos ((m : ℝ) ^ 2 * x i2) := by rw [hexp, one_mul]
  rw [hric00]

/-! ### 8. 1D cosine-squared integral and `n`-dimensional box integral -/

lemma integral_cos_sq_lower {a : ℝ} (ha : 0 < a) {M : ℝ} (hM : 0 < M) :
    a - 1 / (2 * M) ≤ ∫ t in Set.Ioo (-a) a, (Real.cos (M * t)) ^ 2 := by
  have h1 : ∫ t in Set.Ioo (-a) a, (Real.cos (M * t)) ^ 2 =
      ∫ t in (-a)..a, (Real.cos (M * t)) ^ 2 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (by linarith)]
  rw [h1]
  let F : ℝ → ℝ := fun t => t / 2 + Real.sin (2 * M * t) / (4 * M)
  have hderiv : ∀ t ∈ Set.uIcc (-a) a, HasDerivAt F ((Real.cos (M * t)) ^ 2) t := by
    intro t _
    have h1d : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    have h2d : HasDerivAt (fun s : ℝ => Real.sin (2 * M * s) / (4 * M))
        ((Real.cos (2 * M * t) * (2 * M)) / (4 * M)) t := by
      have hin : HasDerivAt (fun s : ℝ => 2 * M * s) (2 * M) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * M)
      exact ((Real.hasDerivAt_sin (2 * M * t)).comp t hin).div_const (4 * M)
    have hsum : HasDerivAt F (1 / 2 + Real.cos (2 * M * t) * (2 * M) / (4 * M)) t :=
      h1d.add h2d
    have hval : 1 / 2 + Real.cos (2 * M * t) * (2 * M) / (4 * M) = (Real.cos (M * t)) ^ 2 := by
      have hcos2 : Real.cos (2 * M * t) = 2 * (Real.cos (M * t)) ^ 2 - 1 := by
        rw [show 2 * M * t = 2 * (M * t) by ring, Real.cos_two_mul]
      rw [hcos2]
      field_simp [hM.ne']
      ring
    rwa [hval] at hsum
  have hint : IntervalIntegrable (fun t => (Real.cos (M * t)) ^ 2) volume (-a) a :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin : |Real.sin (2 * M * a)| ≤ 1 := Real.abs_sin_le_one _
  have heval : F a - F (-a) = a + Real.sin (2 * M * a) / (2 * M) := by
    simp only [F, mul_neg, Real.sin_neg]
    ring
  rw [heval]
  have hlb : -(1 / (2 * M)) ≤ Real.sin (2 * M * a) / (2 * M) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (abs_le.mp hsin).1 (by positivity)
  linarith

lemma setIntegral_cos_sq_box (n : ℕ) (hn : 4 < n) {m : ℕ} (hm : 1 ≤ m) :
    let c := boxRadius n
    let i2 : Fin n := ⟨2, by omega⟩
    let Qin : Set (Rn n) := Set.univ.pi fun _ => Set.Ioo (-(c / 2)) (c / 2)
    c ^ (n - 1) * (c / 2 - 1 / (2 * (m : ℝ) ^ 2)) ≤
      ∫ x in Qin, (Real.cos ((m : ℝ) ^ 2 * x i2)) ^ 2 := by
  intro c i2 Qin
  have hc : 0 < c := boxRadius_pos hn
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    positivity
  have hQin_meas : MeasurableSet Qin := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  rw [← integral_indicator hQin_meas]
  let f : Fin n → ℝ → ℝ := fun i t =>
    if i = i2 then (Set.Ioo (-(c / 2)) (c / 2)).indicator (fun s => (Real.cos ((m : ℝ) ^ 2 * s)) ^ 2) t
    else (Set.Ioo (-(c / 2)) (c / 2)).indicator (fun _ => (1 : ℝ)) t
  have hind : Set.indicator Qin (fun x : Rn n => (Real.cos ((m : ℝ) ^ 2 * x i2)) ^ 2) =
      fun x : Rn n => ∏ i : Fin n, f i (x i) := by
    ext x
    by_cases hx : x ∈ Qin
    · rw [Set.indicator_of_mem hx]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i2)]
      have hrest : ∏ i ∈ Finset.univ.erase i2, f i (x i) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hne : i ≠ i2 := (Finset.mem_erase.mp hi).1
        simp [f, hne, Set.indicator_of_mem (hx i (Set.mem_univ i))]
      rw [hrest, mul_one]
      simp [f, Set.indicator_of_mem (hx i2 (Set.mem_univ i2))]
    · rw [Set.indicator_of_notMem hx]
      have hnot : ∃ i : Fin n, x i ∉ Set.Ioo (-(c / 2)) (c / 2) := by
        by_contra h
        push Not at h
        exact hx fun i _ => h i
      rcases hnot with ⟨i, hi⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      by_cases heq : i = i2
      · subst heq
        simp only [f, ↓reduceIte, Set.indicator_of_notMem hi]
      · simp only [f, heq, ↓reduceIte, Set.indicator_of_notMem hi]
  rw [hind, integral_fintype_prod_volume_eq_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i2)]
  have hrest_int : ∏ i ∈ Finset.univ.erase i2, ∫ t : ℝ, f i t = c ^ (n - 1) := by
    have h1 : ∀ i ∈ Finset.univ.erase i2, ∫ t : ℝ, f i t = c := by
      intro i hi
      have hne : i ≠ i2 := (Finset.mem_erase.mp hi).1
      simp only [f, hne, ↓reduceIte, integral_indicator measurableSet_Ioo]
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by linarith)]
      ring
    rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i2),
        Finset.card_univ, Fintype.card_fin]
  have hi2_int : ∫ t : ℝ, f i2 t = ∫ t in Set.Ioo (-(c / 2)) (c / 2), (Real.cos ((m : ℝ) ^ 2 * t)) ^ 2 := by
    simp only [f, ↓reduceIte, integral_indicator measurableSet_Ioo]
  rw [hrest_int, hi2_int, mul_comm (∫ _ in _, _)]
  exact mul_le_mul_of_nonneg_left (integral_cos_sq_lower (half_pos hc) hm2) (pow_nonneg hc.le _)

/-! ### 9. Final proof of `OMA.S_mo_68243.main` -/

lemma paneitzA_pos {n : ℕ} (hn : 4 < n) : 0 < paneitzA n := by
  unfold paneitzA
  have hn' : (4 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : 0 < (n : ℝ) - 4 := by linarith
  have h2 : 0 < (n : ℝ) ^ 3 - 4 * (n : ℝ) ^ 2 + 16 * (n : ℝ) - 16 := by nlinarith
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hn2 : 0 < (n : ℝ) - 2 := by linarith
  have h3 : 0 < 16 * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 2) ^ 2 := by positivity
  exact div_pos (mul_pos h1 h2) h3

lemma paneitzB_pos {n : ℕ} (hn : 4 < n) : 0 < paneitzB n := by
  unfold paneitzB
  have hn' : (4 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : 0 < 2 * ((n : ℝ) - 4) := by linarith
  have hn2 : 0 < (n : ℝ) - 2 := by linarith
  have h2 : 0 < ((n : ℝ) - 2) ^ 2 := by positivity
  exact div_pos h1 h2

lemma main_proof :
    ∀ n : ℕ, 4 < n →
      ∃ g : SphereRiemannianMetric n,
        Integrable (paneitzIntegrand n g.gN) ∧
        paneitzFunctional n g < 0 := by
  intro n hn
  let c := boxRadius n
  have hc : 0 < c := boxRadius_pos hn
  let i2 : Fin n := ⟨2, by omega⟩
  let Q : Set (Rn n) := Set.univ.pi fun _ : Fin n => Set.Icc (-c) c
  let Qin : Set (Rn n) := Set.univ.pi fun _ : Fin n => Set.Ioo (-(c / 2)) (c / 2)
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hQin_meas : MeasurableSet Qin := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hQin_sub : Qin ⊆ Q := by
    intro x hx i _
    have hxi := abs_lt.mpr (hx i (Set.mem_univ i))
    exact abs_le.mp (le_of_lt (hxi.trans (half_lt_self hc)))
  have hQ_compact : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨M_R, hMR_nonneg, hMR⟩ := exists_uniform_scalar_bound n hn
  let C_out : ℝ := ∫ x in Qᶜ, paneitzIntegrand n (gBgMet n) x
  have hA : 0 < paneitzA n := paneitzA_pos hn
  have hB : 0 < paneitzB n := paneitzB_pos hn
  have hcoeff_pos : 0 < paneitzB n * c ^ (n - 1) * (c / 2) := by positivity
  let K0 : ℝ := C_out + (2 * c) ^ n * (paneitzA n * M_R ^ 2) + paneitzB n * c ^ (n - 1) * (1 / 2)
  obtain ⟨m0, hm0⟩ := exists_nat_gt (max 1 (K0 / (paneitzB n * c ^ (n - 1) * (c / 2))))
  have hm_ge1 : 1 ≤ m0 := by
    have : (1 : ℝ) < (m0 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm0
    exact_mod_cast le_of_lt this
  have hm_real_ge1 : (1 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast hm_ge1
  refine ⟨gMetric n hn m0, integrable_paneitzIntegrand_gNMet n hn m0, ?_⟩
  unfold paneitzFunctional
  change ∫ x : Rn n, paneitzIntegrand n (gNMet n hn m0) x < 0
  have hint_m : Integrable (paneitzIntegrand n (gNMet n hn m0)) :=
    integrable_paneitzIntegrand_gNMet n hn m0
  have hsplit :
      ∫ x : Rn n, paneitzIntegrand n (gNMet n hn m0) x =
        (∫ x in Q, paneitzIntegrand n (gNMet n hn m0) x) +
        (∫ x in Qᶜ, paneitzIntegrand n (gNMet n hn m0) x) := by
    rw [← MeasureTheory.integral_add_compl hQ_meas hint_m]
  rw [hsplit]
  have hout_eq :
      ∫ x in Qᶜ, paneitzIntegrand n (gNMet n hn m0) x = C_out := by
    refine setIntegral_congr_fun hQ_meas.compl fun x hx => ?_
    have hex : ∃ i : Fin n, c < |x i| := by
      by_contra h
      push Not at h
      exact hx fun i _ => abs_le.mp (h i)
    rcases hex with ⟨i, hi⟩
    have hopen : IsOpen {y : Rn n | c < |y i|} :=
      isOpen_lt continuous_const (continuous_abs.comp (continuous_apply i))
    have hev : gNMet n hn m0 =ᶠ[𝓝 x] gBgMet n := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hi) fun y hy => ?_
      have hw0 : waveW n hn m0 y = 0 := waveW_eq_zero_of_exists_ge hn m0 ⟨i, hy.le⟩
      ext a b; simp [gNMet, gBgMet, expF, hw0]
    exact paneitzIntegrand_congr_nhds hev
  rw [hout_eq]
  have hvol_Q : ∀ x ∈ Q, volumeDensity (gNMet n hn m0) x = 1 := by
    intro x hx
    have hbox : ∀ i : Fin n, |x i| ≤ c := fun i => abs_le.mpr (hx i (Set.mem_univ i))
    have hsq : sqNorm x ≤ 1 / 4 := (sqNorm_lt_quarter_of_box hn hbox).le
    have hgx : gNMet n hn m0 x = gW n hn (waveW n hn m0) x :=
      gNMet_eq_gW_of_sqNorm_le hn m0 hsq
    unfold volumeDensity
    rw [hgx]
    exact volumeDensity_gW hn (waveW n hn m0) x
  have hric2_nonneg_Q : ∀ x ∈ Q, 0 ≤ ricciNormSq (gNMet n hn m0) x := by
    intro x hx
    have hbox : ∀ i : Fin n, |x i| ≤ c := fun i => abs_le.mpr (hx i (Set.mem_univ i))
    have hsq_lt : sqNorm x < 1 / 4 := sqNorm_lt_quarter_of_box hn hbox
    have hopen : IsOpen {y : Rn n | sqNorm y < 1 / 4} :=
      isOpen_lt contDiff_sqNorm.continuous continuous_const
    have hev : gNMet n hn m0 =ᶠ[𝓝 x] gW n hn (waveW n hn m0) := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hsq_lt) fun y hy => ?_
      exact gNMet_eq_gW_of_sqNorm_le hn m0 (show sqNorm y < 1 / 4 from hy).le
    have hric2_eq : ricciNormSq (gNMet n hn m0) x = ricciNormSq (gW n hn (waveW n hn m0)) x := by
      unfold ricciNormSq
      rw [hev.self_of_nhds]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [ricciTensor_congr_nhds hev, ricciTensor_congr_nhds hev]
    rw [hric2_eq]
    exact le_trans (sq_nonneg _) (ricciNormSq_gW_ge hn (waveW n hn m0) x)
  let upperFn : Rn n → ℝ := fun x =>
    paneitzA n * M_R ^ 2 -
    Set.indicator Qin (fun y => paneitzB n * ((m0 : ℝ) * Real.cos ((m0 : ℝ) ^ 2 * y i2)) ^ 2) x
  have hle_Q : ∀ x ∈ Q, paneitzIntegrand n (gNMet n hn m0) x ≤ upperFn x := by
    intro x hx
    have hbox : ∀ i : Fin n, |x i| ≤ c := fun i => abs_le.mpr (hx i (Set.mem_univ i))
    unfold paneitzIntegrand upperFn
    rw [hvol_Q x hx, mul_one]
    have hR2 : (scalarCurvature (gNMet n hn m0) x) ^ 2 ≤ M_R ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (scalarCurvature (gNMet n hn m0) x)]) (hMR m0 hm_ge1 x hbox)
    have hA_le : paneitzA n * (scalarCurvature (gNMet n hn m0) x) ^ 2 ≤ paneitzA n * M_R ^ 2 :=
      mul_le_mul_of_nonneg_left hR2 hA.le
    by_cases hxin : x ∈ Qin
    · rw [Set.indicator_of_mem hxin]
      have hric_lb := ricciNormSq_inner_lower n hn hm_ge1 (fun i => abs_lt.mpr (hxin i (Set.mem_univ i)))
      have hB_le : paneitzB n * ((m0 : ℝ) * Real.cos ((m0 : ℝ) ^ 2 * x i2)) ^ 2 ≤
          paneitzB n * ricciNormSq (gNMet n hn m0) x :=
        mul_le_mul_of_nonneg_left hric_lb hB.le
      linarith
    · rw [Set.indicator_of_notMem hxin]
      have hB_nn : 0 ≤ paneitzB n * ricciNormSq (gNMet n hn m0) x :=
        mul_nonneg hB.le (hric2_nonneg_Q x hx)
      linarith
  have hQ_vol_fin : volume Q < ⊤ := hQ_compact.measure_lt_top
  have hint_const : IntegrableOn (fun _ : Rn n => paneitzA n * M_R ^ 2) Q :=
    integrableOn_const hQ_vol_fin.ne
  have hcos_cont : Continuous (fun y : Rn n => paneitzB n * ((m0 : ℝ) * Real.cos ((m0 : ℝ) ^ 2 * y i2)) ^ 2) :=
    continuous_const.mul ((continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_apply i2)))).pow 2)
  have hint_ind : IntegrableOn
      (Set.indicator Qin (fun y : Rn n => paneitzB n * ((m0 : ℝ) * Real.cos ((m0 : ℝ) ^ 2 * y i2)) ^ 2)) Q := by
    exact (hcos_cont.continuousOn.integrableOn_compact hQ_compact).indicator hQin_meas
  have hQ_int_le :
      ∫ x in Q, paneitzIntegrand n (gNMet n hn m0) x ≤ ∫ x in Q, upperFn x :=
    setIntegral_mono_on hint_m.integrableOn (hint_const.sub hint_ind) hQ_meas hle_Q
  have hupper_eq :
      ∫ x in Q, upperFn x =
        (2 * c) ^ n * (paneitzA n * M_R ^ 2) -
        paneitzB n * (m0 : ℝ) ^ 2 * ∫ x in Qin, (Real.cos ((m0 : ℝ) ^ 2 * x i2)) ^ 2 := by
    unfold upperFn
    rw [integral_sub hint_const hint_ind]
    have h1 : ∫ _x in Q, paneitzA n * M_R ^ 2 = (2 * c) ^ n * (paneitzA n * M_R ^ 2) := by
      rw [setIntegral_const, smul_eq_mul]
      congr 1
      have hvolQ : volume Q = ENNReal.ofReal ((2 * c) ^ n) := by
        change Measure.pi (fun _ : Fin n => (volume : Measure ℝ))
          (Set.univ.pi fun _ : Fin n => Set.Icc (-c) c) = ENNReal.ofReal ((2 * c) ^ n)
        rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Real.volume_Icc, ← ENNReal.ofReal_pow (by linarith)]
        congr 2
        ring
      rw [Measure.real, hvolQ, ENNReal.toReal_ofReal (pow_nonneg (by linarith) n)]
    have h2 : ∫ x in Q,
          Set.indicator Qin (fun y => paneitzB n * ((m0 : ℝ) * Real.cos ((m0 : ℝ) ^ 2 * y i2)) ^ 2) x =
        paneitzB n * (m0 : ℝ) ^ 2 * ∫ x in Qin, (Real.cos ((m0 : ℝ) ^ 2 * x i2)) ^ 2 := by
      rw [setIntegral_indicator hQin_meas, Set.inter_eq_right.mpr hQin_sub]
      have hpull : (fun y : Rn n => paneitzB n * ((m0 : ℝ) * Real.cos ((m0 : ℝ) ^ 2 * y i2)) ^ 2) =
          fun y => (paneitzB n * (m0 : ℝ) ^ 2) * (Real.cos ((m0 : ℝ) ^ 2 * y i2)) ^ 2 := by
        ext y; ring
      rw [hpull, integral_const_mul]
    rw [h1, h2]
  have hcos_lb := setIntegral_cos_sq_box n hn hm_ge1
  have hBm2_nn : 0 ≤ paneitzB n * (m0 : ℝ) ^ 2 := by positivity
  have hprod_lb :
      paneitzB n * c ^ (n - 1) * (c / 2 * (m0 : ℝ) ^ 2 - 1 / 2) ≤
        paneitzB n * (m0 : ℝ) ^ 2 * ∫ x in Qin, (Real.cos ((m0 : ℝ) ^ 2 * x i2)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcos_lb hBm2_nn
    have hm_ne : (m0 : ℝ) ≠ 0 := by linarith
    have halg :
        paneitzB n * (m0 : ℝ) ^ 2 * (c ^ (n - 1) * (c / 2 - 1 / (2 * (m0 : ℝ) ^ 2))) =
        paneitzB n * c ^ (n - 1) * (c / 2 * (m0 : ℝ) ^ 2 - 1 / 2) := by
      field_simp [hm_ne]
    linarith
  have hm0_gt : K0 < paneitzB n * c ^ (n - 1) * (c / 2) * (m0 : ℝ) := by
    have hgt : K0 / (paneitzB n * c ^ (n - 1) * (c / 2)) < (m0 : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hm0
    have hmul := (div_lt_iff₀ hcoeff_pos).mp hgt
    linarith
  have hm_sq_ge : (m0 : ℝ) ≤ (m0 : ℝ) ^ 2 := by nlinarith
  have hfinal_gt : K0 < paneitzB n * c ^ (n - 1) * (c / 2) * (m0 : ℝ) ^ 2 :=
    lt_of_lt_of_le hm0_gt (mul_le_mul_of_nonneg_left hm_sq_ge hcoeff_pos.le)
  have hK0_def : K0 = C_out + (2 * c) ^ n * (paneitzA n * M_R ^ 2) +
      paneitzB n * c ^ (n - 1) * (1 / 2) := rfl
  linarith [hQ_int_le, hupper_eq, hprod_lb, hfinal_gt, hK0_def]

end OMA_mo_68243_Proof

theorem OMA.solution : type_of% @OMA.S_mo_68243.main :=
  OMA_mo_68243_Proof.main_proof
