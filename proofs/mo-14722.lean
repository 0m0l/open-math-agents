import OMAStatements.S_mo_14722

/-!
The cutoff argument of Michael Renardy (MathOverflow 14722) is applied to a smooth
approximation to the absolute value. A regular zero would contribute positive mass
on a family of transverse line segments. An exponential barrier gives a regular zero
at the contact point of a ball in the positive set if that set has a boundary.
-/

open MeasureTheory Set Metric Filter
open scoped Topology

namespace OMA.Mo14722

open OMA.S_mo_14722 (divergence)

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

private noncomputable def e (i : Fin n) : (Space n) := EuclideanSpace.single i 1

private noncomputable def D (i : Fin n) (v : (Space n) → ℝ) (x : (Space n)) : ℝ :=
  fderiv ℝ v x (e i)

private noncomputable def lap (v : (Space n) → ℝ) (x : (Space n)) : ℝ :=
  ∑ i, D i (D i v) x

private theorem D_diff {k : WithTop ℕ∞} {v : (Space n) → ℝ} (hv : ContDiff ℝ (k + 1) v)
    (i : Fin n) : ContDiff ℝ k (D i v) :=
  (hv.fderiv_right le_rfl).clm_apply contDiff_const

private theorem D_support {v : (Space n) → ℝ} (hv : HasCompactSupport v) (i : Fin n) :
    HasCompactSupport (D i v) :=
  hv.fderiv_apply ℝ (e i)

private theorem deriv_eval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : (Space n) → F} {x : (Space n)} (hv : DifferentiableAt ℝ v x) (A : F →L[ℝ] ℝ) (w : (Space n)) :
    fderiv ℝ (fun y => A (v y)) x w = A (fderiv ℝ v x w) := by
  change fderiv ℝ (A ∘ v) x w = _
  rw [(A.hasFDerivAt.comp x hv.hasFDerivAt).fderiv]
  rfl

private theorem lap_eq (v : (Space n) → ℝ) (hv : ContDiff ℝ 2 v) (x : (Space n)) :
    Laplacian.laplacian v x = lap v x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis v
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, D, e]
  exact (deriv_eval ((hv.fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num) x) (ContinuousLinearMap.apply ℝ ℝ (e i)) (e i)).symm

private theorem D_vec {g : (Space n) → (Space n)} {x : (Space n)} (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    D i (fun y => g y i) x = fderiv ℝ g x (e i) i :=
  deriv_eval hg (EuclideanSpace.proj i) (e i)

private theorem D_mul (i : Fin n) {v w : (Space n) → ℝ} {x : (Space n)}
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    D i (fun y => v y * w y) x = D i v x * w x + v x * D i w x := by
  change fderiv ℝ (v * w) x (e i) = _
  rw [(hv.hasFDerivAt.mul hw.hasFDerivAt).fderiv]
  simp only [D, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem D_chain (i : Fin n) {v : (Space n) → ℝ} {g : ℝ → ℝ} {x : (Space n)} {a : ℝ}
    (hv : DifferentiableAt ℝ v x) (hg : HasDerivAt g a (v x)) :
    D i (fun y => g (v y)) x = a * D i v x := by
  change fderiv ℝ (g ∘ v) x (e i) = _
  rw [(hg.comp_hasFDerivAt x hv.hasFDerivAt).fderiv]
  rfl

private theorem diff_one {v : (Space n) → ℝ} (hv : ContDiff ℝ 1 v) (x : (Space n)) :
    DifferentiableAt ℝ v x := hv.differentiable (by norm_num) x

private theorem diff_two {v : (Space n) → ℝ} (hv : ContDiff ℝ 2 v) (x : (Space n)) :
    DifferentiableAt ℝ v x := hv.differentiable (by norm_num) x

private theorem D_one {v : (Space n) → ℝ} (hv : ContDiff ℝ 2 v) (i : Fin n) :
    ContDiff ℝ 1 (D i v) :=
  D_diff (k := 1) (by norm_num; exact hv) i

private theorem D_cont {v : (Space n) → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin n) :
    Continuous (D i v) :=
  (D_diff (k := 0) (by norm_num; exact hv) i).continuous

private theorem lap_cont {v : (Space n) → ℝ} (hv : ContDiff ℝ 2 v) :
    Continuous (lap v) :=
  continuous_finsetSum _ (fun i _ => D_cont (D_one hv i) i)

private theorem lap_chain {v : (Space n) → ℝ} (hv : ContDiff ℝ 2 v)
    {g a b : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (a t) t)
    (ha : ∀ t, HasDerivAt a (b t) t) (x : (Space n)) :
    lap (fun y => g (v y)) x =
      a (v x) * lap v x + b (v x) * (∑ i, (D i v x) ^ 2) := by
  simp only [lap, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : D i (fun y => g (v y)) = fun y => a (v y) * D i v y :=
    funext fun y => D_chain i (diff_two hv y) (hg (v y))
  rw [h]
  have hd : DifferentiableAt ℝ (fun y => a (v y)) x :=
    (ha (v x)).differentiableAt.comp x (diff_two hv x)
  rw [D_mul i hd (diff_one (D_one hv i) x), D_chain i (diff_two hv x) (ha (v x))]
  ring

private theorem div_mul {f : (Space n) → (Space n)} {v : (Space n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hv : ContDiff ℝ 1 v) (x : (Space n)) :
    divergence (fun y => v y • f y) x =
      (∑ i, D i v x * f x i) + v x * divergence f x := by
  unfold divergence
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change fderiv ℝ (v • f) x (e i) i = D i v x * f x i + v x * fderiv ℝ f x (e i) i
  rw [← D_vec (hv.smul hf |>.differentiable (by norm_num) x) i,
    ← D_vec (hf.differentiable (by norm_num) x) i]
  have hd : DifferentiableAt ℝ (fun y => f y i) x :=
    by
      simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x (hf.differentiable (by norm_num) x)
  exact D_mul i (diff_one hv x) hd

private theorem div_cont {f : (Space n) → (Space n)} (hf : ContDiff ℝ 1 f) :
    Continuous (divergence f) := by
  unfold divergence
  apply continuous_finsetSum
  intro i _
  exact (EuclideanSpace.proj i).continuous.comp
    (hf.continuous_fderiv_apply (by norm_num) |>.comp (continuous_id.prodMk continuous_const))

private theorem ibp (i : Fin n) {v w : (Space n) → ℝ}
    (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport v) :
    (∫ x, v x * D i w x) = -(∫ x, D i v x * w x) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((D_cont hv i).mul hw.continuous).integrable_of_hasCompactSupport
      (D_support hc i).mul_right
  · exact (hv.continuous.mul (D_cont hw i)).integrable_of_hasCompactSupport hc.mul_right
  · exact (hv.continuous.mul hw.continuous).integrable_of_hasCompactSupport hc.mul_right
  · exact fun x _ => diff_one hv x
  · exact fun x _ => diff_one hw x

private theorem lap_ibp {v w : (Space n) → ℝ}
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport v) :
    (∫ x, v x * lap w x) = ∫ x, lap v x * w x := by
  simp only [lap, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [ibp i (hv.of_le (by norm_num)) (D_one hw i) hc]
    have h := ibp i (D_one hv i) (hw.of_le (by norm_num)) (D_support hc i)
    linarith
  · intro i _
    exact ((D_cont (D_one hv i) i).mul hw.continuous).integrable_of_hasCompactSupport
      (D_support (D_support hc i) i).mul_right
  · intro i _
    exact (hv.continuous.mul (D_cont (D_one hw i) i)).integrable_of_hasCompactSupport hc.mul_right

private theorem div_ibp {v : (Space n) → ℝ} {g : (Space n) → (Space n)}
    (hv : ContDiff ℝ 1 v) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport v) :
    (∫ x, v x * divergence g x) = -(∫ x, ∑ i, D i v x * g x i) := by
  simp only [divergence, Finset.mul_sum]
  rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
  · apply Finset.sum_congr rfl
    intro i _
    have h (x : (Space n)) : fderiv ℝ g x (EuclideanSpace.single i 1) i =
        D i (fun y => g y i) x := (D_vec (hg.differentiable (by norm_num) x) i).symm
    simp_rw [h]
    apply ibp i hv _ hc
    simpa only [Function.comp_def, EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hg
  · intro i _
    exact ((D_cont hv i).mul ((EuclideanSpace.proj i).continuous.comp hg.continuous)
      ).integrable_of_hasCompactSupport (D_support hc i).mul_right
  · intro i _
    have h (x : (Space n)) : fderiv ℝ g x (EuclideanSpace.single i 1) i =
        D i (fun y => g y i) x := (D_vec (hg.differentiable (by norm_num) x) i).symm
    simp_rw [h]
    have hgi : ContDiff ℝ 1 (fun y => g y i) := by
      simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hg
    exact (hv.continuous.mul (D_cont hgi i)).integrable_of_hasCompactSupport hc.mul_right

private theorem lap_support {v : (Space n) → ℝ} (hv : HasCompactSupport v) :
    HasCompactSupport (lap v) := by
  have h : lap v = ∑ i, D i (D i v) := by
    funext x
    simp [lap, Finset.sum_apply]
  rw [h]
  exact HasCompactSupport.finset_sum (fun i _ => D_support (D_support hv i) i)

private theorem D_const_mul (i : Fin n) {v : (Space n) → ℝ} {x : (Space n)}
    (hv : DifferentiableAt ℝ v x) (c : ℝ) :
    D i (fun y => c * v y) x = c * D i v x := by
  rw [D_mul i (differentiableAt_const c) hv]
  simp [D]

private theorem scale_deriv {v : (Space n) → ℝ} (i : Fin n) (c : ℝ) (x : (Space n))
    (hv : DifferentiableAt ℝ v (c • x)) :
    D i (fun y => v (c • y)) x = c * D i v (c • x) := by
  have hc : HasFDerivAt (fun y : (Space n) => c • y) (c • ContinuousLinearMap.id ℝ (Space n)) x :=
    (hasFDerivAt_id x).const_smul c
  have hd : HasFDerivAt (fun y => v (c • y))
      ((fderiv ℝ v (c • x)).comp (c • ContinuousLinearMap.id ℝ (Space n))) x :=
    hv.hasFDerivAt.comp x hc
  rw [D, hd.fderiv]
  simp [D]

private theorem scale_lap {v : (Space n) → ℝ} (hv : ContDiff ℝ 2 v) (c : ℝ) (x : (Space n)) :
    lap (fun y => v (c • y)) x = c ^ 2 * lap v (c • x) := by
  simp only [lap, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : D i (fun y => v (c • y)) = fun y => c * D i v (c • y) :=
    funext fun y => scale_deriv i c y (diff_two hv _)
  rw [h, D_const_mul i (by
    exact (show ContDiff ℝ 1 (fun y => D i v (c • y)) from
      (D_one hv i).comp (by fun_prop)).differentiable (by norm_num) x),
    scale_deriv i c x (diff_one (D_one hv i) _)]
  ring

private theorem cutoff (M δ : ℝ) (hδ : 0 < δ) :
    ∃ φ : (Space n) → ℝ, ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, ‖x‖ ≤ M → φ x = 1) ∧
      (∀ x, |lap φ x| ≤ δ) ∧ (∀ i x, |D i φ x| ≤ δ) := by
  let η : ContDiffBump (0 : (Space n)) := ⟨1, 2, by norm_num, by norm_num⟩
  have hη : ContDiff ℝ 2 (η : (Space n) → ℝ) := η.contDiff
  obtain ⟨A, hA⟩ := (η.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hη.continuous_fderiv (by norm_num))
  obtain ⟨B, hB⟩ := (lap_support η.hasCompactSupport).exists_bound_of_continuous (lap_cont hη)
  let K := 1 + |A| + |B| + |M|
  have hK : 0 < K := by dsimp [K]; positivity
  let c := min 1 δ / K
  have hc : 0 < c := div_pos (lt_min one_pos hδ) hK
  have hcK : c * K = min 1 δ := div_mul_cancel₀ _ hK.ne'
  have hcK₁ : c * K ≤ 1 := hcK.le.trans (min_le_left _ _)
  have hcKδ : c * K ≤ δ := hcK.le.trans (min_le_right _ _)
  have hc1 : c ≤ 1 := by
    have h : 1 ≤ K := by dsimp [K]; linarith [abs_nonneg A, abs_nonneg B, abs_nonneg M]
    nlinarith
  let φ : (Space n) → ℝ := fun x => η (c • x)
  refine ⟨φ, hη.comp (by fun_prop), ?_, fun _ => ⟨η.nonneg, η.le_one⟩, ?_, ?_, ?_⟩
  · let γ : ℝˣ := Units.mk0 c hc.ne'
    exact η.hasCompactSupport.comp_homeomorph (Homeomorph.smul γ)
  · intro x hx
    apply η.one_of_mem_closedBall
    change dist (c • x) 0 ≤ 1
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have hm : ‖x‖ ≤ K := by dsimp [K]; linarith [le_abs_self M, abs_nonneg A, abs_nonneg B]
    exact (mul_le_mul_of_nonneg_left hm hc.le).trans hcK₁
  · intro x
    change |lap (fun y => η (c • y)) x| ≤ δ
    rw [scale_lap hη, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hb : |lap η (c • x)| ≤ K := by
      have hh := hB (c • x)
      rw [Real.norm_eq_abs] at hh
      dsimp [K]
      linarith [le_abs_self B, abs_nonneg A, abs_nonneg M]
    have hcc : c ^ 2 ≤ c := by nlinarith
    exact ((mul_le_mul_of_nonneg_right hcc (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hb hc.le)).trans hcKδ
  · intro i x
    change |D i (fun y => η (c • y)) x| ≤ δ
    rw [scale_deriv i c x (diff_two hη _), abs_mul, abs_of_pos hc]
    have hh := (fderiv ℝ (η : (Space n) → ℝ) (c • x)).le_opNorm (e i)
    have he : ‖e i‖ = 1 := by simp [e]
    rw [he, mul_one, Real.norm_eq_abs] at hh
    have hh' : |D i η (c • x)| ≤ K := by
      dsimp [D]
      apply hh.trans ((hA _).trans ?_)
      dsimp [K]
      linarith [le_abs_self A, abs_nonneg B, abs_nonneg M]
    exact (mul_le_mul_of_nonneg_left hh' hc.le).trans hcKδ

private noncomputable def root (a t : ℝ) : ℝ := Real.sqrt (t ^ 2 + a ^ 2)
private noncomputable def regularize (a t : ℝ) : ℝ := root a t - a
private noncomputable def slope (a t : ℝ) : ℝ := t / root a t
private noncomputable def curvature (a t : ℝ) : ℝ := a ^ 2 / root a t ^ 3

private theorem root_pos {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < root a t :=
  Real.sqrt_pos.2 (by positivity)

private theorem root_sq (a t : ℝ) : root a t ^ 2 = t ^ 2 + a ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem le_root {a : ℝ} (ha : 0 < a) (t : ℝ) : a ≤ root a t :=
  (Real.le_sqrt ha.le (by positivity)).2 (by linarith [sq_nonneg t])

private theorem root_bound {a : ℝ} (ha : 0 < a) (t : ℝ) : root a t ≤ |t| + a := by
  apply (Real.sqrt_le_left (by positivity : 0 ≤ |t| + a)).2
  rw [add_sq, sq_abs]
  linarith [mul_nonneg (abs_nonneg t) ha.le]

private theorem reg_bound {a : ℝ} (ha : 0 < a) (t : ℝ) :
    |regularize a t| ≤ |t| := by
  rw [regularize, abs_of_nonneg (sub_nonneg.mpr (le_root ha t))]
  linarith [root_bound ha t]

private theorem bias_bound {a : ℝ} (ha : 0 < a) (t : ℝ) :
    |regularize a t - slope a t * t| ≤ a := by
  have hs := root_pos ha t
  have he : regularize a t - slope a t * t = a ^ 2 / root a t - a := by
    unfold regularize slope
    field_simp [hs.ne']
    linarith [root_sq a t]
  have hlow : 0 ≤ a ^ 2 / root a t := by positivity
  have hhigh : a ^ 2 / root a t ≤ a := (div_le_iff₀ hs).2 (by
    nlinarith [mul_le_mul_of_nonneg_left (le_root ha t) ha.le])
  rw [he]
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem root_deriv {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (root a) (slope a t) t := by
  have h := (((hasDerivAt_id' t).pow 2).add_const (a ^ 2)).sqrt
    (show t ^ 2 + a ^ 2 ≠ 0 by positivity)
  apply h.congr_deriv
  change (2 * t ^ 1 * 1) / (2 * root a t) = t / root a t
  field_simp [(root_pos ha t).ne']

private theorem reg_deriv {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (regularize a) (slope a t) t :=
  (root_deriv ha t).sub_const a

private theorem slope_deriv {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (slope a) (curvature a t) t := by
  have hs := root_pos ha t
  apply ((hasDerivAt_id' t).div (root_deriv ha t) hs.ne').congr_deriv
  unfold slope curvature
  field_simp [hs.ne']
  linarith [root_sq a t]

private theorem reg_diff {a : ℝ} (ha : 0 < a) : ContDiff ℝ 2 (regularize a) := by
  have hs : ContDiff ℝ 2 (fun t : ℝ => t ^ 2 + a ^ 2) := by fun_prop
  exact (hs.sqrt (fun t => by positivity)).sub contDiff_const

private theorem curvature_cont {a : ℝ} (ha : 0 < a) : Continuous (curvature a) :=
  continuous_const.div ((show Continuous (root a) by unfold root; fun_prop).pow 3)
    (fun t => pow_ne_zero _ (root_pos ha t).ne')

private theorem curvature_nonneg {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 ≤ curvature a t := by
  exact div_nonneg (sq_nonneg _) (pow_nonneg (root_pos ha t).le _)

private theorem slope_separated {a t₀ t₁ : ℝ} (ha : 0 < a)
    (h₀ : t₀ ≤ -a) (h₁ : a ≤ t₁) : 1 ≤ slope a t₁ - slope a t₀ := by
  have hone (t : ℝ) (ht : a ≤ t) : (1 / 2 : ℝ) ≤ slope a t := by
    apply (le_div_iff₀ (root_pos ha t)).2
    have hh := root_bound ha t
    rw [abs_of_nonneg (ha.le.trans ht)] at hh
    linarith
  have hneg : slope a (-t₀) = -slope a t₀ := by simp [slope, root, neg_div]
  have hh := hone (-t₀) (by linarith)
  rw [hneg] at hh
  linarith [hone t₁ h₁]

private noncomputable def energy (a : ℝ) (u : (Space n) → ℝ) (x : (Space n)) : ℝ :=
  curvature a (u x) * ∑ i, (D i u x) ^ 2

private theorem energy_cont {a : ℝ} (ha : 0 < a) {u : (Space n) → ℝ}
    (hu : ContDiff ℝ 2 u) : Continuous (energy a u) :=
  ((curvature_cont ha).comp hu.continuous).mul
    (continuous_finsetSum _ (fun i _ => (D_one hu i).continuous.pow 2))

private theorem energy_nonneg {a : ℝ} (ha : 0 < a) (u : (Space n) → ℝ) (x : (Space n)) :
    0 ≤ energy a u x :=
  mul_nonneg (curvature_nonneg ha _) (Finset.sum_nonneg fun _i _ => sq_nonneg _)

private theorem reg_equation {f : (Space n) → (Space n)} {u : (Space n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x, -lap u x = divergence (fun y => u y • f y) x)
    {a : ℝ} (ha : 0 < a) (x : (Space n)) :
    lap (fun y => regularize a (u y)) x +
        divergence (fun y => regularize a (u y) • f y) x =
      energy a u x + (regularize a (u x) - slope a (u x) * u x) * divergence f x := by
  have hu₁ : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have he := hpde x
  rw [div_mul hf hu₁] at he
  have hw : ContDiff ℝ 1 (fun y => regularize a (u y)) :=
    ((reg_diff ha).comp hu).of_le (by norm_num)
  rw [lap_chain hu (reg_deriv ha) (slope_deriv ha), div_mul hf hw]
  simp_rw [D_chain _ (diff_two hu _) (reg_deriv ha _), mul_assoc, ← Finset.mul_sum]
  unfold energy
  linear_combination -slope a (u x) * he

private theorem integral_bound {g h : (Space n) → ℝ} (hg : Integrable g) (hh : Integrable h)
    (hle : ∀ x, |g x| ≤ h x) : |∫ x, g x| ≤ ∫ x, h x :=
  abs_integral_le_integral_abs.trans (integral_mono hg.abs hh hle)

-- Testing the regularized absolute value against the cutoff gives an error of order
-- δ from the cutoff derivatives and an error of order a from the drift divergence.
private theorem weighted_energy_le {f : (Space n) → (Space n)} {u φ : (Space n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x, -lap u x = divergence (fun y => u y • f y) x)
    (hint : Integrable u) {C δ a : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (hδ : 0 ≤ δ)
    (ha : 0 < a) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hφ₀ : ∀ x, 0 ≤ φ x)
    (hlap : ∀ x, |lap φ x| ≤ δ) (hgrad : ∀ i x, |D i φ x| ≤ δ) :
    (∫ x, φ x * energy a u x) ≤
      (δ * (1 + n * C)) * (∫ x, |u x|) +
        a * ∫ x, φ x * |divergence f x| := by
  let w : (Space n) → ℝ := fun x => regularize a (u x)
  let g : (Space n) → (Space n) := fun x => w x • f x
  let bias : (Space n) → ℝ := fun x => w x - slope a (u x) * u x
  let drift : (Space n) → ℝ := fun x => ∑ i, D i φ x * g x i
  have hw : ContDiff ℝ 2 w := (reg_diff ha).comp hu
  have hg : ContDiff ℝ 1 g := (hw.of_le (by norm_num)).smul hf
  have hdiv := div_cont hf
  have hb : Continuous bias :=
    hw.continuous.sub
      (((continuous_id.div (show Continuous (root a) by unfold root; fun_prop)
        (fun t => (root_pos ha t).ne')).comp hu.continuous).mul hu.continuous)
  have hE := (hφ.continuous.mul (energy_cont ha hu)).integrable_of_hasCompactSupport (μ := volume) hc.mul_right
  have hB := ((hφ.continuous.mul hb).mul hdiv).integrable_of_hasCompactSupport (μ := volume) hc.mul_right.mul_right
  have hBa := (hφ.continuous.mul hdiv.abs).integrable_of_hasCompactSupport (μ := volume) hc.mul_right
  have hL₁ := (hφ.continuous.mul (lap_cont hw)).integrable_of_hasCompactSupport (μ := volume) hc.mul_right
  have hL₂ := ((lap_cont hφ).mul hw.continuous).integrable_of_hasCompactSupport (μ := volume)
    (lap_support hc).mul_right
  have hD₁ := (hφ.continuous.mul (div_cont hg)).integrable_of_hasCompactSupport (μ := volume) hc.mul_right
  have hD₂ : Integrable drift := by
    apply integrable_finsetSum
    intro i _
    exact ((D_one hφ i).continuous.mul ((EuclideanSpace.proj i).continuous.comp hg.continuous)
      ).integrable_of_hasCompactSupport (D_support hc i).mul_right
  change Integrable (fun x => φ x * energy a u x) at hE
  change Integrable (fun x => φ x * bias x * divergence f x) at hB
  change Integrable (fun x => φ x * |divergence f x|) at hBa
  change Integrable (fun x => φ x * lap w x) at hL₁
  change Integrable (fun x => lap φ x * w x) at hL₂
  change Integrable (fun x => φ x * divergence g x) at hD₁
  have eqInt : (∫ x, φ x * energy a u x) =
      (∫ x, lap φ x * w x) - (∫ x, drift x) - (∫ x, φ x * bias x * divergence f x) := by
    have hh : (∫ x, φ x * lap w x + φ x * divergence g x) =
        ∫ x, φ x * energy a u x + φ x * bias x * divergence f x := by
      apply integral_congr_ae
      filter_upwards with x
      have hh := reg_equation hf hu hpde ha x
      change lap w x + divergence g x =
        energy a u x + bias x * divergence f x at hh
      linear_combination φ x * hh
    rw [integral_add hL₁ hD₁, integral_add hE hB, lap_ibp hφ hw hc,
      div_ibp (hφ.of_le (by norm_num)) hg hc] at hh
    change (∫ x, lap φ x * w x) + -(∫ x, drift x) =
      (∫ x, φ x * energy a u x) + ∫ x, φ x * bias x * divergence f x at hh
    linarith
  have hl := integral_bound hL₂ (hint.abs.const_mul δ) fun x => by
    rw [abs_mul]
    exact mul_le_mul (hlap x) (reg_bound ha (u x)) (abs_nonneg _) hδ
  have hd := integral_bound hD₂ (hint.abs.const_mul (n * (δ * C))) fun x => by
    dsimp [drift]
    calc
      |∑ i, D i φ x * g x i| ≤ ∑ i, |D i φ x * g x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, δ * (|u x| * C) := by
        apply Finset.sum_le_sum
        intro i _
        change |D i φ x * (w x * f x i)| ≤ _
        have hh : |f x i| ≤ C := (PiLp.norm_apply_le (f x) i).trans (hC x)
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hgrad i x) (mul_le_mul (reg_bound ha _) hh
          (abs_nonneg _) (abs_nonneg _)) (by positivity) hδ
      _ = (n * (δ * C)) * |u x| := by simp; ring
  have hbi := integral_bound hB (hBa.const_mul a) fun x => by
    rw [abs_mul, abs_mul, abs_of_nonneg (hφ₀ x)]
    have hh : φ x * |bias x| ≤ φ x * a :=
      mul_le_mul_of_nonneg_left (bias_bound ha _) (hφ₀ x)
    calc
      φ x * |bias x| * |divergence f x| ≤ (φ x * a) * |divergence f x| :=
        mul_le_mul_of_nonneg_right hh (abs_nonneg _)
      _ = a * (φ x * |divergence f x|) := by ring
  rw [integral_const_mul] at hl hd hbi
  rw [eqInt]
  have hl' := (le_abs_self (∫ x, lap φ x * w x)).trans hl
  have hd' := (neg_le_abs (∫ x, drift x)).trans hd
  have hb' := (neg_le_abs (∫ x, φ x * bias x * divergence f x)).trans hbi
  nlinarith only [hl', hd', hb']


private theorem line_deriv {v : (Space n) → ℝ} (hv : Differentiable ℝ v)
    (y w : (Space n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => v (y + s • w)) (fderiv ℝ v (y + t • w) w) t := by
  have h : HasDerivAt (fun s : ℝ => y + s • w) w t := by
    simpa using ((hasDerivAt_id' t).smul_const w).const_add y
  exact (hv _).hasFDerivAt.comp_hasDerivAt t h

private theorem tube_bound {J : (Space n) → ℝ} (hJ : Continuous J) (hc : HasCompactSupport J)
    (hJ₀ : ∀ x, 0 ≤ J x) {K : Set (Space n)} (hK : IsCompact K)
    (v : (Space n)) {T c : ℝ} (hT : 0 ≤ T)
    (hline : ∀ y ∈ K, c ≤ ∫ t in Icc 0 T, J (y + t • v)) :
    c * (volume : Measure (Space n)).real K ≤ T * ∫ x, J x := by
  have hF : Continuous (fun p : (Space n) × ℝ => J (p.1 + p.2 • v)) := by fun_prop
  have hI : Integrable (fun p : (Space n) × ℝ => J (p.1 + p.2 • v))
      ((volume.restrict K).prod (volume.restrict (Icc 0 T))) := by
    rw [Measure.prod_restrict]
    exact hF.continuousOn.integrableOn_compact (hK.prod isCompact_Icc)
  have hlo : (∫ _y in K, c) ≤ ∫ y in K, ∫ t in Icc 0 T, J (y + t • v) := by
    have : IsFiniteMeasure ((volume : Measure (Space n)).restrict K) := ⟨by
      simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
    exact integral_mono_ae (integrable_const _) hI.integral_prod_left
      ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ hline))
  have hhi : (∫ t in Icc 0 T, ∫ y in K, J (y + t • v)) ≤
      ∫ _t in Icc 0 T, ∫ x, J x := by
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc 0 T)) := ⟨by
      simpa only [Measure.restrict_apply_univ] using isCompact_Icc.measure_lt_top (μ := volume)⟩
    apply integral_mono hI.integral_prod_right (integrable_const _)
    intro t
    have hs : Integrable (fun y => J (y + t • v)) :=
      (hJ.comp (by fun_prop)).integrable_of_hasCompactSupport
        (hc.comp_homeomorph (Homeomorph.addRight (t • v)))
    simpa only [integral_add_right_eq_self J (t • v)] using
      integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun y => hJ₀ (y + t • v))) hs
  rw [integral_integral_swap (μ := volume.restrict K)
    (ν := volume.restrict (Icc 0 T)) (f := fun y t => J (y + t • v)) hI] at hlo
  have h := hlo.trans hhi
  simpa [Measure.real, integral_const, Real.volume_Icc, ENNReal.toReal_ofReal hT, mul_comm] using h

-- A regular zero would contribute a uniform positive amount to the energy.
-- Integrate along a family of parallel segments crossing the zero set.
private theorem no_positive_deriv_at_zero {f : (Space n) → (Space n)} {u : (Space n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x, -lap u x = divergence (fun y => u y • f y) x)
    (hint : Integrable u) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (z : (Space n)) (hz : u z = 0) (i : Fin n) (hi : 0 < D i u z) : False := by
  let c := D i u z / 2
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const (D_one hu i).continuous).mem_nhds
      (show c < D i u z by dsimp [c]; linarith))
  have hdr (x : (Space n)) (hx : dist x z < r) : c ≤ D i u x :=
    (show c < D i u x from hball hx).le
  let ℓ : ℝ → ℝ := fun t => u (z + t • e i)
  have hℓ : deriv ℓ 0 = D i u z := by
    simpa only [ℓ, D, zero_smul, add_zero] using
      (line_deriv (hu.differentiable (by norm_num)) z (e i) 0).deriv
  have hsg := eventually_nhdsWithin_sign_eq_of_deriv_pos
    (show 0 < deriv ℓ 0 by rwa [hℓ]) (show ℓ 0 = 0 by simpa [ℓ] using hz)
  have hsg' : ∀ᶠ t : ℝ in 𝓝 0, SignType.sign (ℓ (-t)) = SignType.sign (-t) := by
    have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
    simpa using hneg.eventually hsg
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < t ∧ t < r / 4 ∧ ℓ (-t) < 0 ∧ 0 < ℓ t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds
      (show 0 < r / 4 by positivity)), nhdsWithin_le_nhds hsg,
      nhdsWithin_le_nhds hsg'] with t (ht : 0 < t) ht' hp hn
    refine ⟨ht, ht', ?_, ?_⟩
    · exact sign_eq_neg_one_iff.mp (hn.trans (sign_neg (neg_neg_of_pos ht)))
    · exact sign_eq_one_iff.mp (hp.trans (by simpa using sign_pos ht))
  obtain ⟨s, hs, hsr, hstart, hend⟩ := hev.exists
  let y := z + (-s) • e i
  let T := 2 * s
  have hT : 0 < T := by dsimp [T]; positivity
  have hTy : y + T • e i = z + s • e i := by dsimp [y, T]; module
  have hstart' : u y < 0 := hstart
  have hend' : 0 < u (y + T • e i) := by rw [hTy]; exact hend
  let b := min (-u y) (u (y + T • e i)) / 2
  have hb : 0 < b := div_pos (lt_min (neg_pos.mpr hstart') hend') (by norm_num)
  have hby₀ : u y < -b := by
    have hm := min_le_left (-u y) (u (y + T • e i))
    dsimp [b]
    linarith
  have hby₁ : b < u (y + T • e i) := by
    have hm := min_le_right (-u y) (u (y + T • e i))
    dsimp [b]
    linarith
  obtain ⟨ρ, hρ, hloc⟩ := Metric.mem_nhds_iff.mp
    (((isOpen_lt hu.continuous continuous_const).inter
      (isOpen_lt continuous_const (hu.continuous.comp (by fun_prop : Continuous
        (fun x : (Space n) => x + T • e i))))).mem_nhds
      (show u y < -b ∧ b < u (y + T • e i) from ⟨hby₀, hby₁⟩))
  let R := min (ρ / 2) (r / 2)
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  let K := closedBall y R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hvol : 0 < (volume : Measure (Space n)).real K := by
    apply ENNReal.toReal_pos _ (hK.measure_lt_top (μ := volume)).ne
    exact ((isOpen_ball.measure_pos volume ⟨y, mem_ball_self hR⟩).trans_le
      (measure_mono ball_subset_closedBall)).ne'
  have hloc' (x : (Space n)) (hx : x ∈ K) : u x < -b ∧ b < u (x + T • e i) := by
    apply hloc
    exact closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith)) hx
  have hpath (x : (Space n)) (hx : x ∈ K) (t : ℝ) (ht : t ∈ Icc 0 T) :
      dist (x + t • e i) z < r := by
    have hdist : dist (y + t • e i) z ≤ s := by
      rw [dist_eq_norm, show y + t • e i - z = (t - s) • e i by dsimp [y]; module,
        norm_smul, Real.norm_eq_abs, show ‖e i‖ = 1 by simp [e], mul_one]
      have h₀ : 0 ≤ t := ht.1
      have h₁ : t ≤ 2 * s := ht.2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hx' : dist x y ≤ r / 2 := (mem_closedBall.mp hx).trans (min_le_right _ _)
    calc
      dist (x + t • e i) z ≤ dist (x + t • e i) (y + t • e i) + dist (y + t • e i) z :=
        dist_triangle _ _ _
      _ < r := by rw [dist_add_right]; linarith
  let m := (c * (volume : Measure (Space n)).real K) / T
  have hm : 0 < m := div_pos (mul_pos hc hvol) hT
  let A := (1 + n * C) * ∫ x, |u x|
  obtain ⟨δ, hδ, hδA⟩ := exists_pos_mul_lt (show 0 < m / 2 by positivity) A
  obtain ⟨φ, hφ, hcomp, hφbounds, hφone, hlap, hgrad⟩ := cutoff (n := n) (‖z‖ + r) δ hδ
  let B := ∫ x, φ x * |divergence f x|
  have hB : 0 ≤ B := integral_nonneg (fun x => mul_nonneg (hφbounds x).1 (abs_nonneg _))
  obtain ⟨a', ha', ha'B⟩ := exists_pos_mul_lt (show 0 < m / 2 by positivity) B
  let a := min a' b
  have ha : 0 < a := lt_min ha' hb
  have haB : B * a < m / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hB).trans_lt ha'B
  let J : (Space n) → ℝ := fun x => φ x * energy a u x
  have hJ : Continuous J := hφ.continuous.mul (energy_cont ha hu)
  have hJc : HasCompactSupport J := hcomp.mul_right
  have hJ₀ (x : (Space n)) : 0 ≤ J x := mul_nonneg (hφbounds x).1 (energy_nonneg ha u x)
  have hline (x : (Space n)) (hx : x ∈ K) : c ≤ ∫ t in Icc 0 T, J (x + t • e i) := by
    let P : ℝ → ℝ := fun t => curvature a (u (x + t • e i)) * D i u (x + t • e i)
    have hP : Continuous P := ((curvature_cont ha).comp (hu.continuous.comp (by fun_prop))).mul
      ((D_one hu i).continuous.comp (by fun_prop))
    have hintP : (∫ t in Icc 0 T, P t) =
        slope a (u (x + T • e i)) - slope a (u x) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
      have hDo (t : ℝ) : HasDerivAt (fun s => slope a (u (x + s • e i))) (P t) t :=
        (slope_deriv ha _).comp t (line_deriv (hu.differentiable (by norm_num)) x (e i) t)
      simpa only [zero_smul, add_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDo t)
          (hP.intervalIntegrable 0 T)
    have hslope : 1 ≤ ∫ t in Icc 0 T, P t := by
      rw [hintP]
      exact slope_separated ha (by linarith [(hloc' x hx).1, min_le_right a' b])
        ((min_le_right a' b).trans (hloc' x hx).2.le)
    have hmono : (∫ t in Icc 0 T, c * P t) ≤ ∫ t in Icc 0 T, J (x + t • e i) := by
      apply integral_mono_ae
        ((continuous_const.mul hP).continuousOn.integrableOn_compact isCompact_Icc)
        ((hJ.comp (by fun_prop)).continuousOn.integrableOn_compact isCompact_Icc)
      apply (ae_restrict_iff' measurableSet_Icc).2
      filter_upwards with t ht
      let p := x + t • e i
      have hdist := hpath x hx t ht
      have hdp : c ≤ D i u p := hdr p hdist
      have hφp : φ p = 1 := hφone p (by
        have h := norm_add_le (p - z) z
        rw [sub_add_cancel] at h
        rw [dist_eq_norm] at hdist
        linarith)
      change c * (curvature a (u p) * D i u p) ≤ φ p * energy a u p
      rw [hφp, one_mul, energy]
      have hnon := curvature_nonneg ha (u p)
      calc
        c * (curvature a (u p) * D i u p) = curvature a (u p) * (c * D i u p) := by ring
        _ ≤ curvature a (u p) * (D i u p) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ hnon
          simpa only [pow_two] using mul_le_mul_of_nonneg_right hdp (hc.le.trans hdp)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (D j u p))
            (Finset.mem_univ i)) hnon
    rw [integral_const_mul] at hmono
    exact (by simpa using mul_le_mul_of_nonneg_left hslope hc.le : c ≤ _).trans hmono
  have hlower : m ≤ ∫ x, J x :=
    (div_le_iff₀ hT).2 (by simpa only [mul_comm] using tube_bound hJ hJc hJ₀ hK (e i) hT.le hline)
  have hupper := weighted_energy_le hf hu hpde hint hC hδ.le ha hφ hcomp
    (fun x => (hφbounds x).1) hlap hgrad
  change (∫ x, J x) ≤ (δ * (1 + n * C)) * (∫ x, |u x|) + a * B at hupper
  have heq : (δ * (1 + n * C)) * (∫ x, |u x|) = A * δ := by dsimp [A]; ring
  rw [heq, mul_comm a B] at hupper
  linarith

private theorem fderiv_coordinates (u : (Space n) → ℝ) (x v : (Space n)) :
    fderiv ℝ u x v = ∑ i, D i u x * v i := by
  have hv : ∑ i, v i • e i = v := by
    simpa only [e, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  calc
    fderiv ℝ u x v = fderiv ℝ u x (∑ i, v i • e i) := by rw [hv]
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, D, mul_comm]

private theorem D_sub_scaled (i : Fin n) (c : ℝ) {v w : (Space n) → ℝ} {x : (Space n)}
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    D i (fun y => v y - c * w y) x = D i v x - c * D i w x := by
  have h : HasFDerivAt (fun y => v y - c * w y) (fderiv ℝ v x - c • fderiv ℝ w x) x :=
    hv.hasFDerivAt.sub (hw.hasFDerivAt.const_smul c)
  rw [D, h.fderiv]
  simp [D]

private theorem lap_sub_scaled (c : ℝ) {v w : (Space n) → ℝ}
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (x : (Space n)) :
    lap (fun y => v y - c * w y) x = lap v x - c * lap w x := by
  simp only [lap, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : D i (fun y => v y - c * w y) = fun y => D i v y - c * D i w y :=
    funext fun y => D_sub_scaled i c (diff_two hv y) (diff_two hw y)
  rw [h, D_sub_scaled i c (diff_one (D_one hv i) x) (diff_one (D_one hw i) x)]

private theorem lap_sub_const {v : (Space n) → ℝ} (hv : ContDiff ℝ 2 v) (b : ℝ) (x : (Space n)) :
    lap (fun y => v y - b) x = lap v x := by
  have h (i : Fin n) : D i (fun y => v y - b) = D i v :=
    funext fun y => by rw [D, ((diff_two hv y).hasFDerivAt.sub_const b).fderiv]; rfl
  simp only [lap, h]

private theorem lap_nonneg_at_min {v : (Space n) → ℝ} (hv : ContDiff ℝ 2 v) {x : (Space n)}
    (hmin : IsLocalMin v x) : 0 ≤ lap v x := by
  apply Finset.sum_nonneg
  intro i _
  let ℓ : ℝ → ℝ := fun t => v (x + t • e i)
  have hlmin : IsLocalMin ℓ 0 := by
    have hh : IsLocalMin v (x + (0 : ℝ) • e i) := by simpa only [zero_smul, add_zero] using hmin
    exact hh.comp_continuous (g := fun t : ℝ => x + t • e i) (by fun_prop)
  have hfirst : deriv ℓ = fun t => D i v (x + t • e i) := by
    funext t
    exact (line_deriv (hv.differentiable (by norm_num)) x (e i) t).deriv
  have hsecond : deriv (deriv ℓ) 0 = D i (D i v) x := by
    rw [hfirst]
    simpa only [D, zero_smul, add_zero] using
      (line_deriv ((D_one hv i).differentiable (by norm_num)) x (e i) 0).deriv
  by_contra! hneg
  -- The one-dimensional second derivative test also appears in opg-the-double-cap-conjecture.
  have hmax := isLocalMax_of_deriv_deriv_neg
    (show deriv (deriv ℓ) 0 < 0 by rwa [hsecond]) hlmin.deriv_eq_zero
    (show ContinuousAt ℓ 0 from (hv.continuous.comp (by fun_prop)).continuousAt)
  have hconst : ℓ =ᶠ[𝓝 0] fun _ => ℓ 0 := by
    filter_upwards [hmax, hlmin] with t ht ht'
    exact le_antisymm ht ht'
  have hzero := hconst.deriv.deriv_eq
  simp only [deriv_const', deriv_const, hsecond] at hzero
  linarith

private theorem pde_nondivergence {f : (Space n) → (Space n)} {u : (Space n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x, -lap u x = divergence (fun y => u y • f y) x) (x : (Space n)) :
    lap u x + fderiv ℝ u x (f x) + divergence f x * u x = 0 := by
  have h := hpde x
  rw [div_mul hf (hu.of_le (by norm_num))] at h
  rw [fderiv_coordinates]
  linarith

private noncomputable def gauss (α : ℝ) (y x : (Space n)) : ℝ :=
  Real.exp (-α * ‖x - y‖ ^ 2)

private theorem distSq_diff (y : (Space n)) : ContDiff ℝ 2 (fun x => ‖x - y‖ ^ 2) :=
  (contDiff_norm_sq ℝ).comp (by fun_prop)

private theorem distSq_fderiv (y x : (Space n)) :
    HasFDerivAt (fun z => ‖z - y‖ ^ 2) (2 • innerSL ℝ (x - y)) x := by
  have h : HasFDerivAt (fun z : (Space n) => z - y) (ContinuousLinearMap.id ℝ (Space n)) x :=
    (hasFDerivAt_id x).sub_const y
  simpa only [ContinuousLinearMap.comp_id] using h.norm_sq

private theorem gauss_diff (α : ℝ) (y : (Space n)) : ContDiff ℝ 2 (gauss α y) := by
  exact (contDiff_const.mul (distSq_diff y)).exp

private theorem gauss_fderiv (α : ℝ) (y x : (Space n)) :
    HasFDerivAt (gauss α y) ((-2 * α * gauss α y x) • innerSL ℝ (x - y)) x := by
  have h := ((distSq_fderiv y x).const_smul (-α)).exp
  apply h.congr_fderiv
  ext w
  simp only [smul_apply, Pi.smul_apply, smul_eq_mul, gauss]
  ring

private theorem gauss_lap (α : ℝ) (y x : (Space n)) :
    lap (gauss α y) x =
      gauss α y x * (4 * α ^ 2 * ‖x - y‖ ^ 2 - 2 * α * n) := by
  let q : (Space n) → ℝ := fun z => ‖z - y‖ ^ 2
  have hq : ContDiff ℝ 2 q := distSq_diff y
  have hd (i : Fin n) : D i q = fun z => 2 * (z - y) i := by
    funext z
    rw [D, (distSq_fderiv y z).fderiv]
    simp [e, EuclideanSpace.inner_single_right]
  have hqLap : lap q x = 2 * n := by
    simp only [lap, hd]
    have h₁ (i : Fin n) : D i (fun z : (Space n) => 2 * (z - y) i) x = 2 := by
      have hh := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)).sub_const (y i)
      have hh' : HasFDerivAt (fun z : (Space n) => 2 * (z - y) i)
          ((2 : ℝ) • EuclideanSpace.proj i) x := hh.const_smul (2 : ℝ)
      rw [D, hh'.fderiv]
      simp [e]
    simp only [h₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have h₁ (t : ℝ) :
      HasDerivAt (fun s : ℝ => Real.exp (-α * s)) (-α * Real.exp (-α * t)) t := by
    simpa only [mul_one, mul_comm] using ((hasDerivAt_id' t).const_mul (-α)).exp
  have h₂ (t : ℝ) :
      HasDerivAt (fun s : ℝ => -α * Real.exp (-α * s)) ((-α) ^ 2 * Real.exp (-α * t)) t := by
    apply ((h₁ t).const_mul (-α)).congr_deriv
    ring
  change lap (fun z => Real.exp (-α * q z)) x = _
  rw [lap_chain hq h₁ h₂, hqLap]
  have hs : ∑ i, (D i q x) ^ 2 = 4 * ‖x - y‖ ^ 2 := by
    simp only [hd, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs]
  dsimp [q, gauss]
  ring

private noncomputable def lowerOp (f : (Space n) → (Space n)) (k : ℝ) (v : (Space n) → ℝ) (x : (Space n)) : ℝ :=
  lap v x + fderiv ℝ v x (f x) - k * v x

private theorem lowerOp_sub_scaled (f : (Space n) → (Space n)) (k m : ℝ)
    {v w : (Space n) → ℝ} (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (x : (Space n)) :
    lowerOp f k (fun y => v y - m * w y) x = lowerOp f k v x - m * lowerOp f k w x := by
  have hd : HasFDerivAt (fun y => v y - m * w y) (fderiv ℝ v x - m • fderiv ℝ w x) x :=
    (diff_two hv x).hasFDerivAt.sub ((diff_two hw x).hasFDerivAt.const_smul m)
  simp only [lowerOp, lap_sub_scaled m hv hw, hd.fderiv, sub_apply, smul_apply, smul_eq_mul]
  ring

private noncomputable def barrier (α r : ℝ) (y x : (Space n)) : ℝ :=
  gauss α y x - Real.exp (-α * r ^ 2)

private theorem barrier_diff (α r : ℝ) (y : (Space n)) :
    ContDiff ℝ 2 (barrier α r y) :=
  (gauss_diff α y).sub contDiff_const

private theorem barrier_fderiv (α r : ℝ) (y x : (Space n)) :
    HasFDerivAt (barrier α r y) ((-2 * α * gauss α y x) • innerSL ℝ (x - y)) x :=
  (gauss_fderiv α y x).sub_const _

private theorem barrier_strict {f : (Space n) → (Space n)} {k C α r : ℝ} (hk : 0 ≤ k)
    (hC : ∀ x, ‖f x‖ ≤ C) (hα : 1 < α) (hr : 0 < r)
    (hαr : 2 * (n + C * r) + k < α * r ^ 2)
    (y x : (Space n)) (hlo : r / 2 ≤ ‖x - y‖) (hhi : ‖x - y‖ ≤ r) :
    0 < lowerOp f k (barrier α r y) x := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hi : inner ℝ (x - y) (f x) ≤ C * r := by
    have hh : ‖inner ℝ (x - y) (f x)‖ ≤ ‖x - y‖ * ‖f x‖ := norm_inner_le_norm _ _
    rw [Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans (hh.trans ((mul_le_mul hhi (hC x) (norm_nonneg _) hr.le).trans_eq
      (mul_comm r C)))
  have hs : (r / 2) ^ 2 ≤ ‖x - y‖ ^ 2 :=
    (sq_le_sq₀ (by positivity) (norm_nonneg _)).2 hlo
  have hcoeff : 0 < 4 * α ^ 2 * ‖x - y‖ ^ 2 - 2 * α * n - 2 * α * inner ℝ (x - y) (f x) - k := by
    have h₁ := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * α ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2 * α by positivity)
    have h₃ := mul_lt_mul_of_pos_left hαr hα₀
    have h₄ : k ≤ α * k := by simpa using mul_le_mul_of_nonneg_right hα.le hk
    nlinarith only [h₁, h₂, h₃, h₄]
  have hG : 0 < gauss α y x := Real.exp_pos _
  have hpos := mul_pos hG hcoeff
  unfold lowerOp
  have hL : lap (barrier α r y) x = lap (gauss α y) x := lap_sub_const (gauss_diff α y) _ x
  rw [hL, gauss_lap, (barrier_fderiv α r y x).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, barrier]
  nlinarith only [hpos, mul_nonneg hk (Real.exp_pos (-α * r ^ 2)).le]

-- A positive solution in a ball touching its zero set has a nonzero derivative
-- at the point of contact, by comparison with an exponential barrier on an annulus.
private theorem tangent_ball {f : (Space n) → (Space n)} {u : (Space n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x, -lap u x = divergence (fun y => u y • f y) x)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (y z : (Space n)) {r : ℝ} (hr : 0 < r)
    (hzr : ‖z - y‖ = r) (hz : u z = 0)
    (hpos : ∀ x, ‖x - y‖ < r → 0 < u x) (hnonneg : ∀ x, ‖x - y‖ ≤ r → 0 ≤ u x)
    (hzero : fderiv ℝ u z = 0) : False := by
  have hcompact := isCompact_closedBall y r
  obtain ⟨k₀, hk₀⟩ := hcompact.bddAbove_image (div_cont hf).abs.continuousOn
  let k := max k₀ 0
  have hk : 0 ≤ k := le_max_right _ _
  have hkbound (x : (Space n)) (hx : ‖x - y‖ ≤ r) : |divergence f x| ≤ k :=
    (hk₀ ⟨x, by simpa only [mem_closedBall, dist_eq_norm] using hx, rfl⟩).trans
      (le_max_left _ _)
  obtain ⟨α, hα⟩ := exists_gt (max 1 ((2 * (n + C * r) + k) / r ^ 2))
  have hα₁ : 1 < α := (le_max_left _ _).trans_lt hα
  have hαr : 2 * (n + C * r) + k < α * r ^ 2 :=
    (div_lt_iff₀ (sq_pos_of_pos hr)).1 ((le_max_right _ _).trans_lt hα)
  let w := barrier α r y
  have hw : ContDiff ℝ 2 w := barrier_diff α r y
  obtain ⟨p, hp, hpMin⟩ := (isCompact_closedBall y (r / 2)).exists_isMinOn
    ⟨y, mem_closedBall_self (by positivity)⟩ hu.continuous.continuousOn
  have hpd : ‖p - y‖ ≤ r / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hp
  let m := u p
  have hm : 0 < m := hpos p (by linarith)
  let V : (Space n) → ℝ := fun x => u x - m * w x
  have hV : ContDiff ℝ 2 V := hu.sub (contDiff_const.mul hw)
  let K : Set (Space n) := {x | r / 2 ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ r}
  have hK : IsCompact K := hcompact.of_isClosed_subset
    ((isClosed_le continuous_const (by fun_prop : Continuous (fun x : (Space n) => ‖x - y‖))).inter
      (isClosed_le (by fun_prop : Continuous (fun x : (Space n) => ‖x - y‖)) continuous_const))
    (fun x hx => by simpa only [mem_closedBall, dist_eq_norm] using hx.2)
  have houter (x : (Space n)) (hx : ‖x - y‖ = r) : 0 ≤ V x := by
    simpa [V, w, barrier, gauss, hx] using hnonneg x hx.le
  have hinner (x : (Space n)) (hx : ‖x - y‖ = r / 2) : 0 ≤ V x := by
    have hmin : m ≤ u x := hpMin (by simp [mem_closedBall, dist_eq_norm, hx])
    have hg : gauss α y x ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    have hw₁ : w x ≤ 1 := by
      change gauss α y x - Real.exp (-α * r ^ 2) ≤ 1
      linarith [Real.exp_pos (-α * r ^ 2)]
    have ht := mul_le_mul_of_nonneg_left hw₁ hm.le
    dsimp [V]
    linarith
  have hcompare : ∀ x ∈ K, 0 ≤ V x := by
    intro x hx
    by_contra! hneg
    obtain ⟨b, hbK, hbMin⟩ := hK.exists_isMinOn ⟨x, hx⟩ hV.continuous.continuousOn
    have hbV : V b < 0 := (hbMin hx).trans_lt hneg
    have hbL : r / 2 < ‖b - y‖ := lt_of_le_of_ne hbK.1 fun he =>
      (not_lt_of_ge (hinner b he.symm)) hbV
    have hbR : ‖b - y‖ < r := lt_of_le_of_ne hbK.2 fun he =>
      (not_lt_of_ge (houter b he)) hbV
    have hop : IsOpen {v : (Space n) | r / 2 < ‖v - y‖ ∧ ‖v - y‖ < r} :=
      (isOpen_lt continuous_const (by fun_prop : Continuous (fun v : (Space n) => ‖v - y‖))).inter
        (isOpen_lt (by fun_prop : Continuous (fun v : (Space n) => ‖v - y‖)) continuous_const)
    have hbN : K ∈ 𝓝 b :=
      Filter.mem_of_superset (hop.mem_nhds ⟨hbL, hbR⟩) (fun v hv => ⟨hv.1.le, hv.2.le⟩)
    have hbLoc := hbMin.isLocalMin hbN
    have hLV : 0 ≤ lowerOp f k V b := by
      unfold lowerOp
      rw [hbLoc.fderiv_eq_zero, zero_apply, add_zero]
      exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hk hbV.le).trans (lap_nonneg_at_min hV hbLoc))
    have hLu : lowerOp f k u b ≤ 0 := by
      have hh := pde_nondivergence hf hu hpde b
      have hh' : 0 ≤ divergence f b + k := by
        linarith [neg_le_abs (divergence f b), hkbound b hbK.2]
      have hmul := mul_nonneg hh' (hnonneg b hbK.2)
      unfold lowerOp
      nlinarith only [hh, hmul]
    have hLw : 0 < lowerOp f k w b :=
      barrier_strict hk hC hα₁ hr hαr y b hbK.1 hbK.2
    have he : lowerOp f k V b = lowerOp f k u b - m * lowerOp f k w b :=
      lowerOp_sub_scaled f k m hu hw b
    rw [he] at hLV
    exact (not_lt_of_ge hLV) (sub_neg.mpr (hLu.trans_lt (mul_pos hm hLw)))
  let v := y - z
  let ℓ : ℝ → ℝ := fun t => V (z + t • v)
  have hℓ₀ : ℓ 0 = 0 := by simp [ℓ, V, w, barrier, gauss, hzr, hz]
  have hVdz : HasFDerivAt V
      (fderiv ℝ u z - m • ((-2 * α * gauss α y z) • innerSL ℝ (z - y))) z :=
    (diff_two hu z).hasFDerivAt.sub ((barrier_fderiv α r y z).const_smul m)
  have hℓ' : deriv ℓ 0 < 0 := by
    have h := (line_deriv (hV.differentiable (by norm_num)) z v 0).deriv
    change deriv ℓ 0 = _ at h
    rw [h, zero_smul, add_zero, hVdz.fderiv, hzero]
    have hv : v = -(z - y) := by dsimp [v]; abel
    simp only [zero_sub, neg_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, hv,
      inner_neg_right, real_inner_self_eq_norm_sq, gauss, hzr]
    have hprod := mul_pos (mul_pos (mul_pos hm (zero_lt_one.trans hα₁))
        (Real.exp_pos (-α * r ^ 2))) (sq_pos_of_pos hr)
    nlinarith only [hprod]
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_neg hℓ' hℓ₀
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 / 2 ∧ ℓ t < 0 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      nhdsWithin_le_nhds hsign] with t (ht : 0 < t) ht' hs
    exact ⟨ht, ht', sign_eq_neg_one_iff.mp (hs.trans (sign_neg (by linarith)))⟩
  obtain ⟨t, ht, ht', htn⟩ := hev.exists
  have hdist : ‖z + t • v - y‖ = (1 - t) * r := by
    rw [show z + t • v - y = (1 - t) • (z - y) by dsimp [v]; module,
      norm_smul_of_nonneg (by linarith), hzr]
  have htK : z + t • v ∈ K := by
    change r / 2 ≤ ‖z + t • v - y‖ ∧ ‖z + t • v - y‖ ≤ r
    rw [hdist]
    constructor <;> nlinarith [mul_pos (sub_pos.mpr ht') hr, mul_pos ht hr]
  exact (not_lt_of_ge (hcompare _ htK)) htn

private theorem D_neg (i : Fin n) (u : (Space n) → ℝ) :
    D i (fun x => -u x) = fun x => -D i u x := by
  funext x
  change fderiv ℝ (-u) x (e i) = _
  simp [D, fderiv_neg]

private theorem lap_neg (u : (Space n) → ℝ) (x : (Space n)) :
    lap (fun y => -u y) x = -lap u x := by
  simp only [lap, D_neg, Finset.sum_neg_distrib]

private theorem pde_neg {f : (Space n) → (Space n)} {u : (Space n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hu : ContDiff ℝ 2 u) (hpde : ∀ x, -lap u x = divergence (fun y => u y • f y) x)
    (x : (Space n)) : -lap (fun y => -u y) x = divergence (fun y => (-u y) • f y) x := by
  have h := hpde x
  rw [div_mul hf (hu.of_le (by norm_num))] at h
  have hu' : ContDiff ℝ 1 (fun y => -u y) := hu.neg.of_le (by norm_num)
  rw [lap_neg, div_mul hf hu']
  simp only [D_neg, neg_mul, Finset.sum_neg_distrib]
  linarith

private theorem fderiv_zero_at_zero {f : (Space n) → (Space n)} {u : (Space n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x, -lap u x = divergence (fun y => u y • f y) x)
    (hint : Integrable u) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (z : (Space n)) (hz : u z = 0) : fderiv ℝ u z = 0 := by
  ext v
  rw [zero_apply, fderiv_coordinates]
  apply Finset.sum_eq_zero
  intro i _
  have hn : ¬ 0 < D i u z := no_positive_deriv_at_zero hf hu hpde hint hC z hz i
  have hl : ¬ D i u z < 0 := by
    intro hi
    have hd : 0 < D i (fun x => -u x) z := by rw [D_neg]; exact neg_pos.mpr hi
    exact no_positive_deriv_at_zero hf hu.neg (pde_neg hf hu hpde) hint.neg hC
      z (by simp [hz]) i hd
  rw [le_antisymm (le_of_not_gt hn) (le_of_not_gt hl), zero_mul]

private theorem positive_everywhere {f : (Space n) → (Space n)} {u : (Space n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x, -lap u x = divergence (fun y => u y • f y) x)
    (hint : Integrable u) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (y : (Space n)) (hy : 0 < u y) : ∀ x, 0 < u x := by
  intro x
  by_contra! hx
  let S : Set (Space n) := {p | u p ≤ 0}
  have hS : IsClosed S := isClosed_le hu.continuous continuous_const
  obtain ⟨z, hzS, hzd⟩ := hS.exists_infDist_eq_dist ⟨x, hx⟩ y
  let r := ‖z - y‖
  have hr : 0 < r := by
    apply norm_pos_iff.mpr
    intro he
    have hz : z = y := sub_eq_zero.mp he
    exact (not_le_of_gt hy) (hz ▸ hzS)
  have hSr : infDist y S = r := by rw [hzd, dist_comm]; rfl
  have hpositive (p : (Space n)) (hp : ‖p - y‖ < r) : 0 < u p := by
    by_contra! h
    have hh := Metric.infDist_le_dist_of_mem (x := y) (show p ∈ S from h)
    rw [hSr, dist_comm, dist_eq_norm] at hh
    exact (not_lt_of_ge hh) hp
  have hnonnegative (p : (Space n)) (hp : ‖p - y‖ ≤ r) : 0 ≤ u p := by
    have hb : ball y r ⊆ {q | 0 ≤ u q} := by
      intro q hq
      exact (hpositive q (by simpa only [mem_ball, dist_eq_norm] using hq)).le
    apply closure_minimal hb (isClosed_le continuous_const hu.continuous)
    rwa [closure_ball y hr.ne', mem_closedBall, dist_eq_norm]
  have hz : u z = 0 := le_antisymm hzS (hnonnegative z le_rfl)
  exact tangent_ball hf hu hpde hC y z hr rfl hz hpositive hnonnegative
    (fderiv_zero_at_zero hf hu hpde hint hC z hz)

end OMA.Mo14722

open OMA.Mo14722

theorem OMA.solution : type_of% @OMA.S_mo_14722.main := by
  intro n _ f u hf hbound hu hpde hint
  obtain ⟨C, hC⟩ := hbound
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have huEq (x) : -lap u x = OMA.S_mo_14722.divergence (fun y => u y • f y) x := by
    rw [← lap_eq u hu]
    exact hpde x
  by_cases hp : ∃ y, 0 < u y
  · obtain ⟨y, hy⟩ := hp
    exact Or.inl (positive_everywhere hf₁ hu huEq hint hC y hy)
  by_cases hn : ∃ y, u y < 0
  · obtain ⟨y, hy⟩ := hn
    have H := positive_everywhere hf₁ hu.neg (pde_neg hf₁ hu huEq) hint.neg hC y (neg_pos.mpr hy)
    exact Or.inr (Or.inl (fun x => neg_pos.mp (H x)))
  exact Or.inr (Or.inr (fun x => le_antisymm
    (le_of_not_gt (fun h => hp ⟨x, h⟩)) (le_of_not_gt (fun h => hn ⟨x, h⟩))))
