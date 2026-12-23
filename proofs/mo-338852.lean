import OMAStatements.S_mo_338852
open OMA.S_mo_338852 Filter Set
open scoped Matrix Topology BigOperators NNReal ENat InnerProductSpace ContDiff

namespace OMA.Capped

noncomputable def pt (x y z : ℝ) : Space := WithLp.toLp 2 ![x,y,z]
noncomputable def pl (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
@[simp] lemma pt0 (x y z : ℝ) : pt x y z 0 = x := rfl
@[simp] lemma pt1 (x y z : ℝ) : pt x y z 1 = y := rfl
@[simp] lemma pt2 (x y z : ℝ) : pt x y z 2 = z := rfl
@[simp] lemma pl0 (x y : ℝ) : pl x y 0 = x := rfl
@[simp] lemma pl1 (x y : ℝ) : pl x y 1 = y := rfl
@[simp] lemma pt_zero : pt 0 0 0 = 0 := by ext i; fin_cases i <;> rfl
lemma cd_pt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {x y z : E → ℝ} (hx : ContDiff ℝ n x) (hy : ContDiff ℝ n y) (hz : ContDiff ℝ n z) :
    ContDiff ℝ n (fun u => pt (x u) (y u) (z u)) := by
  apply PiLp.contDiff_toLp.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  exacts [hx, hy, hz]
lemma cd_pl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {x y : E → ℝ} (hx : ContDiff ℝ n x) (hy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun u => pl (x u) (y u)) := by
  apply PiLp.contDiff_toLp.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  exacts [hx, hy]
lemma nat_sm (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by
  change ((n : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)
  exact WithTop.coe_le_coe.mpr le_top
lemma cd_der {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (deriv P) :=
  ContDiff.deriv' (n := ∞) (by simpa using hP)
lemma norm_pl (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
lemma norm_pt (u : Space) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

noncomputable def dot (x y : Space) : ℝ := inner ℝ x y
lemma dot_eq (x y : Space) : dot x y = ∑ i, x i * y i := by
  rw [dot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp [dotProduct]
lemma dot_three (x y : Space) : dot x y = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [dot_eq, Fin.sum_univ_three]
lemma dot_pos {x : Space} (hx : x ≠ 0) : 0 < dot x x := real_inner_self_pos.mpr hx
lemma pair_one (x y : Space) : metricPair 1 x y = dot x y := by
  simp [metricPair, Matrix.toBilin'_apply', dot_eq, dotProduct]

noncomputable def matT (D : Plane →L[ℝ] Space) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of (fun i j => D (EuclideanSpace.single j 1) i)
lemma matT_mul (D : Plane →L[ℝ] Space) (v : Plane) : (matT D).mulVec v.ofLp = (D v).ofLp := by
  have hv : ∑ j : Fin 2, v j • EuclideanSpace.single j (1 : ℝ) = v := by
    simpa using (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
  funext i
  change (∑ j, (D (EuclideanSpace.single j 1) i) * v j) = D v i
  conv_rhs => rw [← hv, map_sum]
  simp [Fin.sum_univ_two, mul_comm]
noncomputable def gram (D : Plane →L[ℝ] Space) : Matrix (Fin 2) (Fin 2) ℝ := (matT D)ᵀ * matT D
lemma gram_apply (D : Plane →L[ℝ] Space) (i j : Fin 2) :
    gram D i j = dot (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1)) := by
  rw [dot_eq, gram, Matrix.mul_apply]
  rfl
lemma gram_unit {D : Plane →L[ℝ] Space} (hD : Function.Injective D) : IsUnit (gram D).det := by
  unfold gram
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  apply isUnit_iff_ne_zero.mpr
  apply (Matrix.PosDef.conjTranspose_mul_self _ ?_).det_pos.ne'
  intro x y hxy
  have hx := matT_mul D (WithLp.toLp 2 x)
  have hy := matT_mul D (WithLp.toLp 2 y)
  rw [hx, hy] at hxy
  exact congrArg WithLp.ofLp (hD (WithLp.ofLp_injective 2 hxy))
noncomputable def tanProj (D : Plane →L[ℝ] Space) (v : Space) : Space :=
  D (WithLp.toLp 2 ((gram D)⁻¹.mulVec ((matT D)ᵀ.mulVec v.ofLp)))
lemma transpose_mul (D : Plane →L[ℝ] Space) (v : Space) (i : Fin 2) :
    (matT D)ᵀ.mulVec v.ofLp i = dot (D (EuclideanSpace.single i 1)) v := by
  rw [dot_eq]
  rfl
lemma proj_formula (D : Plane →L[ℝ] Space) (v : Space) :
    tanProj D v = ∑ i : Fin 2, (∑ j : Fin 2, (gram D)⁻¹ i j *
      dot (D (EuclideanSpace.single j 1)) v) • D (EuclideanSpace.single i 1) := by
  ext k
  change D (WithLp.toLp 2 _) k = _
  have hx := congrFun (matT_mul D (WithLp.toLp 2 ((gram D)⁻¹.mulVec ((matT D)ᵀ.mulVec v.ofLp)))) k
  rw [← hx]
  simp [Matrix.mulVec, dotProduct, matT, dot_eq, Fin.sum_univ_two, mul_comm]
lemma proj_sub (D : Plane →L[ℝ] Space) (u v : Space) : tanProj D (u-v) = tanProj D u - tanProj D v := by
  simp [tanProj, Matrix.mulVec_sub]
lemma proj_smul (D : Plane →L[ℝ] Space) (a : ℝ) (v : Space) : tanProj D (a • v) = a • tanProj D v := by
  simp [tanProj, Matrix.mulVec_smul]
lemma proj_range {D : Plane →L[ℝ] Space} (hD : Function.Injective D) (v : Plane) : tanProj D (D v) = D v := by
  simp only [tanProj, ← matT_mul, Matrix.mulVec_mulVec]
  change D (WithLp.toLp 2 (((gram D)⁻¹ * gram D).mulVec v.ofLp)) = D v
  rw [Matrix.nonsing_inv_mul _ (gram_unit hD), Matrix.one_mulVec]
lemma proj_orth {D : Plane →L[ℝ] Space} {n : Space}
    (h : ∀ i : Fin 2, dot (D (EuclideanSpace.single i 1)) n = 0) : tanProj D n = 0 := by
  have hh : (matT D)ᵀ.mulVec n.ofLp = 0 := funext (fun i => transpose_mul D n i |>.trans (h i))
  simp [tanProj, hh]
lemma range_orth {D : Plane →L[ℝ] Space} {n : Space} (hD : Function.Injective D)
    (hn : n ≠ 0) (h : ∀ i : Fin 2, dot n (D (EuclideanSpace.single i 1)) = 0) :
    LinearMap.range D.toLinearMap = (ℝ ∙ n)ᗮ := by
  have hh (v : Plane) : dot n (D v) = 0 := by
    rw [dot, ← OrthonormalBasis.sum_repr (EuclideanSpace.basisFun (Fin 2) ℝ) v, map_sum, inner_sum]
    apply Finset.sum_eq_zero
    intro i hi
    simp [real_inner_smul_right, (show inner ℝ n (D (EuclideanSpace.single i 1)) = 0 from h i)]
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hh v)
  · letI : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
    rw [LinearMap.finrank_range_of_inj hD, Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 2) hn]
    simp
lemma proj_normal {D : Plane →L[ℝ] Space} {n : Space} (hD : Function.Injective D)
    (hn : n ≠ 0) (h : ∀ i : Fin 2, dot n (D (EuclideanSpace.single i 1)) = 0) (v : Space) :
    v - tanProj D v = (dot n v / dot n n) • n := by
  let c := dot n v / dot n n
  have hh : dot n (v - c • n) = 0 := by
    simp only [dot, inner_sub_right, real_inner_smul_right]
    change dot n v - c * dot n n = 0
    dsimp [c]
    field_simp [(dot_pos hn).ne']
    ring
  have hmem : v - c • n ∈ LinearMap.range D.toLinearMap := by
    rw [range_orth hD hn h]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hh
  obtain ⟨w, hw⟩ := hmem
  have hP := proj_range hD w
  change D w = v - c • n at hw
  rw [hw, proj_sub, proj_smul, proj_orth (fun i => (real_inner_comm _ _).trans (h i)), smul_zero, sub_zero] at hP
  rw [hP]
  abel
lemma proj_diag {D : Plane →L[ℝ] Space} {n : Space} (hD : Function.Injective D)
    (hn : n ≠ 0) (h : ∀ i : Fin 2, dot n (D (EuclideanSpace.single i 1)) = 0) (k : Fin 3) :
    (∑ i : Fin 2, ∑ j : Fin 2, (gram D)⁻¹ i j *
      (D (EuclideanSpace.single i 1) k) * (D (EuclideanSpace.single j 1) k)) = 1 - n k ^ 2 / dot n n := by
  let v : Space := EuclideanSpace.single k 1
  have hp := congrArg (fun w : Space => w k) (proj_normal hD hn h v)
  rw [proj_formula] at hp
  have hv (w : Space) : dot w v = w k := by simp [dot, v, EuclideanSpace.inner_single_right]
  simp [PiLp.sub_apply, PiLp.smul_apply, hv, v] at hp
  simp only [Fin.sum_univ_two]
  linear_combination -hp
lemma gram_trace (D : Plane →L[ℝ] Space) (hunit : IsUnit (gram D).det) :
    (∑ i : Fin 2, ∑ j : Fin 2, (gram D)⁻¹ i j * dot (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))) = 2 := by
  have hh (i : Fin 2) : (∑ j : Fin 2, (gram D)⁻¹ i j * dot (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))) = 1 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A i i) (Matrix.nonsing_inv_mul (gram D) hunit)
    change ((gram D)⁻¹ * gram D) i i = (1 : Matrix (Fin 2) (Fin 2) ℝ) i i at h
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simpa only [gram_apply, dot, real_inner_comm (D (EuclideanSpace.single i 1))] using h
  simp_rw [hh]
  norm_num

noncomputable def level (P : ℝ → ℝ) (p : Space) : ℝ := p 0 ^ 2 + p 1 ^ 2 - P (p 2)
noncomputable def normal (P : ℝ → ℝ) (p : Space) : Space := pt (2*p 0) (2*p 1) (-deriv P (p 2))
noncomputable def hes (P : ℝ → ℝ) (p v w : Space) : ℝ :=
  2*(v 0*w 0) + 2*(v 1*w 1) - deriv (deriv P) (p 2)*(v 2*w 2)
noncomputable def dd (P : ℝ → ℝ) (p : Space) : ℝ := 4*(p 0^2+p 1^2) + deriv P (p 2)^2 + level P p^2
noncomputable def coeff (P : ℝ → ℝ) (p : Space) : ℝ :=
  -(4*P (p 2) - 2*deriv (deriv P) (p 2)*P (p 2) + 2*deriv P (p 2)^2) / dd P p ^ 2
noncomputable def conform (φ : Space → ℝ) (p : Space) : MetricMatrix := Real.exp (2*φ p) • 1
noncomputable def bend (P : ℝ → ℝ) (p : Space) : ℝ := coeff P p * level P p
lemma dd_pos {P : ℝ → ℝ} (hP : ∀ z, P z = 0 → deriv P z ≠ 0) (p : Space) : 0 < dd P p := by
  by_contra! h
  dsimp [dd] at h
  have hx : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (deriv P (p 2)), sq_nonneg (level P p)]
  have hy : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (deriv P (p 2)), sq_nonneg (level P p)]
  have hd : deriv P (p 2) = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (deriv P (p 2)), sq_nonneg (level P p)]
  have hl : level P p = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (deriv P (p 2)), sq_nonneg (level P p)]
  have hp : P (p 2) = 0 := by simpa [level, hx, hy] using hl
  exact hP _ hp hd
lemma dd_on {P : ℝ → ℝ} {p : Space} (hp : level P p = 0) : dd P p = dot (normal P p) (normal P p) := by
  rw [dot_three]; simp [dd, normal, hp]; ring
lemma normal_ne {P : ℝ → ℝ} {p : Space} (hp : level P p = 0) (hd : 0 < dd P p) : normal P p ≠ 0 := by
  intro hn
  rw [dd_on hp, hn, dot, inner_zero_left] at hd
  exact lt_irrefl _ hd
lemma coeff_cd {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (h : ∀ p, 0 < dd P p) : ContDiff ℝ ∞ (coeff P) := by
  have h1 := cd_der hP
  have h2 := cd_der h1
  have hl : ContDiff ℝ ∞ (level P) := by unfold level; fun_prop
  have hd : ContDiff ℝ ∞ (dd P) := by unfold dd; fun_prop
  unfold coeff
  exact ContDiff.div (by fun_prop) (hd.pow 2) (fun p => pow_ne_zero 2 (h p).ne')
lemma bend_cd {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (h : ∀ p, 0 < dd P p) : ContDiff ℝ ∞ (bend P) := by
  apply (coeff_cd hP h).mul
  unfold level
  fun_prop
lemma conform_entry (φ : Space → ℝ) (a b : Fin 3) :
    (fun p => conform φ p a b) = fun p => Real.exp (2*φ p) * (1 : MetricMatrix) a b := rfl
lemma conform_smooth {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (U : Set Space) : SmoothMetricOn (conform φ) U := by
  constructor
  · intro p hp
    exact Matrix.PosDef.smul Matrix.PosDef.one (Real.exp_pos _)
  · intro a b n
    rw [conform_entry]
    have h : ContDiff ℝ ∞ (fun p => Real.exp (2*φ p) * (1 : MetricMatrix) a b) := by fun_prop
    exact (h.of_le (nat_sm n)).contDiffOn
lemma fcoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {f : E → EuclideanSpace ℝ (Fin m)} {u : E} (hf : DifferentiableAt ℝ f u)
    (j : Fin m) (w : E) : fderiv ℝ (fun v => f v j) u w = fderiv ℝ f u w j := by
  have h := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (f u) j).comp u hf.hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] ℝ => L w) h.fderiv
lemma fderiv_level {P : ℝ → ℝ} {p : Space} (hP : DifferentiableAt ℝ P (p 2)) (v : Space) :
    fderiv ℝ (level P) p v = dot (normal P p) v := by
  have h0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p 0
  have h1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p 1
  have h2 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p 2
  have hc := hP.hasDerivAt.comp_hasFDerivAt p h2
  have h := ((h0.pow 2).add (h1.pow 2)).sub hc
  have hh := congrArg (fun L : Space →L[ℝ] ℝ => L v) h.fderiv
  change fderiv ℝ (level P) p v = _ at hh
  rw [hh, dot_three]
  simp [normal] <;> ring
lemma lev_tan {P : ℝ → ℝ} {f : Plane → Space} (hP : Differentiable ℝ P) (hf : Differentiable ℝ f)
    (h : ∀ u, level P (f u) = 0) (u : Plane) (i : Fin 2) : dot (normal P (f u)) (tangent f u i) = 0 := by
  have hl : DifferentiableAt ℝ (level P) (f u) := by unfold level; fun_prop
  have heq : level P ∘ f = Function.const Plane 0 := funext h
  have hh := (hl.hasFDerivAt.comp u (hf u).hasFDerivAt).fderiv
  rw [heq, fderiv_const] at hh
  have hv := congrArg (fun L : Plane →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hh
  change 0 = fderiv ℝ (level P) (f u) (tangent f u i) at hv
  rw [fderiv_level (hP _)] at hv
  exact hv.symm
lemma fderiv_bend {P : ℝ → ℝ} {p v : Space} (hP : ContDiff ℝ ∞ P)
    (hc : ∀ q, 0 < dd P q) (hp : level P p = 0) :
    fderiv ℝ (bend P) p v = coeff P p * dot (normal P p) v := by
  have hdP : Differentiable ℝ P := hP.differentiable (by simp)
  have hl : Differentiable ℝ (level P) := by unfold level; fun_prop
  have hco : DifferentiableAt ℝ (coeff P) p := (coeff_cd hP hc).differentiable (by simp) p
  change fderiv ℝ (coeff P * level P) p v = _
  rw [fderiv_mul hco (hl p)]
  simp [hp, fderiv_level (hdP _)]
lemma christ_conform {φ : Space → ℝ} {p : Space} (hφ : DifferentiableAt ℝ φ p) (hp : φ p = 0)
    (i j k : Fin 3) : christoffel (conform φ) p i j k =
      (1 : MetricMatrix) k i * fderiv ℝ φ p (EuclideanSpace.single j 1) +
      (1 : MetricMatrix) j i * fderiv ℝ φ p (EuclideanSpace.single k 1) -
      (1 : MetricMatrix) j k * fderiv ℝ φ p (EuclideanSpace.single i 1) := by
  have hh : conform φ p = 1 := by simp [conform, hp]
  have hdiff (a b : Fin 3) : fderiv ℝ (fun p => conform φ p a b) p = (2 * (1 : MetricMatrix) a b) • fderiv ℝ φ p := by
    have h1 := hφ.hasFDerivAt.const_mul 2
    have h2 := (Real.hasDerivAt_exp (2*φ p)).comp_hasFDerivAt p h1
    have he := (h2.mul_const ((1 : MetricMatrix) a b)).fderiv
    change fderiv ℝ (fun q => conform φ q a b) p = _ at he
    rw [he]
    simp only [hp, mul_zero, Real.exp_zero, smul_smul, one_mul, mul_one, mul_comm ((1 : MetricMatrix) a b) 2]
  unfold christoffel
  simp only [hh, inv_one, hdiff, smul_apply, smul_eq_mul, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  have hsum (F : Fin 3 → ℝ) : (∑ x : Fin 3, if i = x then F x else 0) = F i := by
    rw [Finset.sum_eq_single i] <;> simp_all [eq_comm]
  rw [hsum]
  split_ifs <;> ring
set_option maxHeartbeats 1000000 in
lemma christ_vec {φ : Space → ℝ} {p n : Space} {K : ℝ} (hφ : DifferentiableAt ℝ φ p) (hp : φ p = 0)
    (hd : ∀ i : Fin 3, fderiv ℝ φ p (EuclideanSpace.single i 1) = K * n i) (v w : Space) :
    WithLp.toLp 2 (fun c : Fin 3 => ∑ j : Fin 3, ∑ k : Fin 3, christoffel (conform φ) p c j k * v j * w k) =
    (K * dot n v) • w + (K * dot n w) • v - (K * dot v w) • n := by
  ext a
  fin_cases a <;> simp [christ_conform hφ hp, hd, dot_three, Matrix.one_apply, Fin.sum_univ_three] <;> ring
lemma tan_cd {f : Plane → Space} (hf : ContDiff ℝ ∞ f) (j : Fin 2) : ContDiff ℝ ∞ (fun u => tangent f u j) := by
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
lemma lev_hes {P : ℝ → ℝ} {f : Plane → Space} (hP : ContDiff ℝ ∞ P) (hf : ContDiff ℝ ∞ f)
    (h : ∀ u, level P (f u) = 0) (u : Plane) (i j : Fin 2) :
    dot (normal P (f u)) (fderiv ℝ (fun v => tangent f v j) u (EuclideanSpace.single i 1)) =
    -hes P (f u) (tangent f u i) (tangent f u j) := by
  let F := fun v => dot (normal P (f v)) (tangent f v j)
  let e : Plane := EuclideanSpace.single i 1
  have h0 : F = Function.const Plane 0 := funext (fun v => lev_tan (hP.differentiable (by simp)) (hf.differentiable (by simp)) h v j)
  have hD : fderiv ℝ F u e = 0 := by rw [h0, fderiv_const]; rfl
  have h1 := (hf.differentiable (by simp) u)
  have h2 := (tan_cd hf j).differentiable (by simp) u
  have hP' := (cd_der hP).differentiable (by simp) (f u 2)
  have h0f (k : Fin 3) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (f u) k).comp u h1.hasFDerivAt
  have h0t (k : Fin 3) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (tangent f u j) k).comp u h2.hasFDerivAt
  have hx := ((h0f 0).const_mul 2).mul (h0t 0)
  have hy := ((h0f 1).const_mul 2).mul (h0t 1)
  have hz := ((hP'.hasDerivAt.comp_hasFDerivAt u (h0f 2)).neg).mul (h0t 2)
  have h' := congrArg (fun L : Plane →L[ℝ] ℝ => L e) ((hx.add hy).add hz).fderiv
  have hh : F = fun v => 2 * f v 0 * tangent f v j 0 + 2 * f v 1 * tangent f v j 1 +
      (-deriv P (f v 2)) * tangent f v j 2 := by funext v; simp [F, dot_three, normal]
  change fderiv ℝ (fun v => 2 * f v 0 * tangent f v j 0 + 2 * f v 1 * tangent f v j 1 +
      (-deriv P (f v 2)) * tangent f v j 2) u e = _ at h'
  rw [← hh, hD] at h'
  simp [dot_three, normal, hes, tangent, e] at h' ⊢
  linear_combination -h'
lemma bend_value {P : ℝ → ℝ} {p : Space} (hp : level P p = 0) : conform (bend P) p = 1 := by simp [conform, bend, hp]
lemma metric_gram {P : ℝ → ℝ} {f : Plane → Space} {u : Plane} (hp : level P (f u) = 0) :
    inducedMetric (conform (bend P)) f u = gram (fderiv ℝ f u) := by
  ext i j
  change metricPair (conform (bend P) (f u)) (tangent f u i) (tangent f u j) = _
  rw [bend_value hp, pair_one, gram_apply]
  rfl
lemma bendA {P : ℝ → ℝ} {f : Plane → Space} (hP : ContDiff ℝ ∞ P) (hdd : ∀ p, 0 < dd P p)
    (hf : ContDiff ℝ ∞ f) (hl : ∀ u, level P (f u) = 0) (u : Plane)
    (hinj : Function.Injective (fderiv ℝ f u)) (i j : Fin 2) :
    secondFundamental (conform (bend P)) f u i j =
      (-hes P (f u) (tangent f u i) (tangent f u j) / dd P (f u) - coeff P (f u) * dot (tangent f u i) (tangent f u j)) • normal P (f u) := by
  let n := normal P (f u)
  let W := fderiv ℝ (fun v => tangent f v j) u (EuclideanSpace.single i 1) +
    -((coeff P (f u) * dot (tangent f u i) (tangent f u j)) • n)
  have hp := hl u
  have hdn : dd P (f u) = dot n n := dd_on hp
  have hn : n ≠ 0 := normal_ne hp (hdd _)
  have htan (k : Fin 2) := lev_tan (hP.differentiable (by simp)) (hf.differentiable (by simp)) hl u k
  have hv (k : Fin 3) : fderiv ℝ (bend P) (f u) (EuclideanSpace.single k 1) = coeff P (f u) * n k := by
    rw [fderiv_bend hP hdd hp]
    simp [dot, n, EuclideanSpace.inner_single_right]
  have hc := christ_vec ((bend_cd hP hdd).differentiable (by simp) (f u)) (show bend P (f u) = 0 by simp [bend, hp]) hv (tangent f u i) (tangent f u j)
  have ht (k : Fin 2) : dot n (tangent f u k) = 0 := htan k
  simp only [ht, mul_zero, zero_smul, add_zero, zero_sub] at hc
  unfold secondFundamental
  dsimp only
  rw [metric_gram hp, bend_value hp, hc]
  change W - (∑ k : Fin 2, (∑ l : Fin 2, (gram (fderiv ℝ f u))⁻¹ k l * metricPair 1 (tangent f u l) W) • tangent f u k) = _
  simp only [pair_one]
  have hproj := proj_formula (fderiv ℝ f u) W
  change tanProj (fderiv ℝ f u) W = ∑ k : Fin 2, (∑ l : Fin 2, (gram (fderiv ℝ f u))⁻¹ k l * dot (tangent f u l) W) • tangent f u k at hproj
  rw [← hproj, proj_normal hinj hn htan W, ← hdn]
  congr 1
  have hwp : dot n W = -hes P (f u) (tangent f u i) (tangent f u j) - (coeff P (f u) * dot (tangent f u i) (tangent f u j)) * dd P (f u) := by
    dsimp only [W]
    rw [dot, inner_add_right, inner_neg_right, real_inner_smul_right]
    change dot n _ + -(_ * dot n n) = _
    rw [← hdn, ← sub_eq_add_neg, lev_hes hP hf hl]
  rw [hwp]
  field_simp [(hdd (f u)).ne']
lemma tens_tr {P : ℝ → ℝ} {p : Space} (hp : level P p = 0) (hp' : 0 < dd P p)
    (H : Matrix (Fin 2) (Fin 2) ℝ) (t : Fin 2 → Space)
    (hd : ∀ k : Fin 3, (∑ i : Fin 2, ∑ j : Fin 2, H i j * t i k * t j k) = 1 - normal P p k^2 / dd P p) :
    (∑ i : Fin 2, ∑ j : Fin 2, H i j * hes P p (t i) (t j)) = -2 * coeff P p * dd P p := by
  have h₀ := hd 0
  have h₁ := hd 1
  have h₂ := hd 2
  simp only [Fin.sum_univ_two, hes, normal, pt0, pt1, pt2] at h₀ h₁ h₂ ⊢
  unfold coeff
  have he : (2 * (1 - (2*p 0)^2 / dd P p) + 2 * (1 - (2*p 1)^2 / dd P p) -
      deriv (deriv P) (p 2) * (1 - (-deriv P (p 2))^2 / dd P p)) =
      -2 * (-(4 * P (p 2) - 2 * deriv (deriv P) (p 2) * P (p 2) + 2 * deriv P (p 2)^2) / dd P p^2) * dd P p := by
    field_simp [hp'.ne']
    have hEq : dd P p = 4*P (p 2) + deriv P (p 2)^2 := by
      unfold dd
      have hh := hp
      unfold level at hh
      rw [hp]
      linarith
    rw [hEq]
    unfold level at hp
    rw [← sub_eq_zero.mp hp]
    ring
  linear_combination 2*h₀ + 2*h₁ - deriv (deriv P) (p 2)*h₂ + he
lemma bend_minimal {P : ℝ → ℝ} {f : Plane → Space} (hP : ContDiff ℝ ∞ P) (hdd : ∀ p, 0 < dd P p)
    (hf : ContDiff ℝ ∞ f) (hl : ∀ u, level P (f u) = 0)
    (hinj : ∀ u, Function.Injective (fderiv ℝ f u)) : MinimalDisk (conform (bend P)) f := by
  intro u hu
  rw [metric_gram (hl u)]
  let D := fderiv ℝ f u
  let H := (gram D)⁻¹
  have hHG : ∑ i : Fin 2, ∑ j : Fin 2, H i j * dot (tangent f u i) (tangent f u j) = 2 := gram_trace D (gram_unit (hinj u))
  have hd (k : Fin 3) : (∑ i : Fin 2, ∑ j : Fin 2, H i j * tangent f u i k * tangent f u j k) = 1 - normal P (f u) k^2 / dd P (f u) := by
    rw [dd_on (hl u)]
    exact proj_diag (hinj u) (normal_ne (hl u) (hdd _))
      (lev_tan (hP.differentiable (by simp)) (hf.differentiable (by simp)) hl u) k
  have h := tens_tr (hl u) (hdd _) H (tangent f u) hd
  change (∑ i : Fin 2, ∑ j : Fin 2, H i j • _) = 0
  simp only [bendA hP hdd hf hl u (hinj u), smul_smul, ← Finset.sum_smul]
  suffices hh : (∑ i : Fin 2, ∑ j : Fin 2, H i j * (-hes P (f u) (tangent f u i) (tangent f u j) / dd P (f u) - coeff P (f u) * dot (tangent f u i) (tangent f u j))) = 0 by rw [hh, zero_smul]
  simp only [Fin.sum_univ_two] at h hHG ⊢
  linear_combination (norm := (field_simp [(hdd (f u)).ne']; ring)) -h / dd P (f u) - coeff P (f u) * hHG

noncomputable def cat (a z : ℝ) : ℝ := (a * Real.cosh (z/a))^2
lemma cat_der {a : ℝ} (ha : 0 < a) (z : ℝ) : HasDerivAt (cat a) (2*a*Real.cosh (z/a)*Real.sinh (z/a)) z := by
  have h0 := (hasDerivAt_id z).div_const a
  have h1 := (Real.hasDerivAt_cosh (z/a)).comp z h0
  convert (h1.const_mul a).pow 2 using 1 <;> try rfl
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, one_div, Function.comp_apply, id_eq]
  field_simp
  <;> ring
lemma cat_jet2 {a : ℝ} (ha : 0 < a) (z : ℝ) : HasDerivAt (deriv (cat a))
    (2*(Real.cosh (z/a)^2 + Real.sinh (z/a)^2)) z := by
  have hc : deriv (cat a) = fun z => 2*a*Real.cosh (z/a)*Real.sinh (z/a) := funext (fun z => (cat_der ha z).deriv)
  rw [hc]
  have h0 := (hasDerivAt_id z).div_const a
  have h1 := (Real.hasDerivAt_cosh (z/a)).comp z h0
  have h2 := (Real.hasDerivAt_sinh (z/a)).comp z h0
  convert (h1.const_mul (2*a)).mul h2 using 1 <;> try rfl
  simp only [Function.comp_apply, id_eq, one_div]
  field_simp
  ring
lemma jets {P : ℝ → ℝ} {a b z : ℝ} (ha : 0 < a) (hz : z < b) (h : ∀ t < b, P t = cat a t) :
    P z = cat a z ∧ deriv P z = 2*a*Real.cosh (z/a)*Real.sinh (z/a) ∧
    deriv (deriv P) z = 2*(Real.cosh (z/a)^2 + Real.sinh (z/a)^2) := by
  have he : EqOn P (cat a) (Iio b) := fun t ht => h t ht
  exact ⟨h z hz, (he.deriv isOpen_Iio hz).trans (cat_der ha z).deriv,
    ((he.deriv isOpen_Iio).deriv isOpen_Iio hz).trans (cat_jet2 ha z).deriv⟩
lemma cat_zero {P : ℝ → ℝ} {a b z : ℝ} (ha : 0 < a) (hz : z < b) (h : ∀ t < b, P t = cat a t) :
    4*P z - 2*deriv (deriv P) z*P z + 2*deriv P z^2 = 0 := by
  obtain ⟨h0,h1,h2⟩ := jets ha hz h
  rw [h0,h1,h2]
  unfold cat
  linear_combination -4*a^2*(Real.cosh (z/a))^2 * Real.cosh_sq_sub_sinh_sq (z/a)
noncomputable def clamp (b z : ℝ) : ℝ :=
  let t := Real.smoothTransition (2 * (z - b) / b)
  (1-t) * (2*b - z) + t*b
lemma clamp_leq {b z : ℝ} (hb : 0 < b) (hz : z ≤ b) : clamp b z = 2*b-z := by
  unfold clamp
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)]
  ring
lemma clamp_pos {b : ℝ} (hb : 0 < b) (z : ℝ) : 0 < clamp b z := by
  by_cases h : z < 3*b/2
  · dsimp [clamp]
    have ht := Real.smoothTransition.nonneg (2 * (z - b) / b)
    have ht' := Real.smoothTransition.le_one (2 * (z - b) / b)
    by_cases hzero : Real.smoothTransition (2 * (z - b) / b) = 0
    · rw [hzero]; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith))
        (mul_pos (lt_of_le_of_ne ht (Ne.symm hzero)) hb)
  · unfold clamp
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hb).mpr (by linarith))]
    simpa using hb
lemma clamp_ge {b : ℝ} (hb : 0 < b) (z : ℝ) : 2*b-z ≤ clamp b z := by
  by_cases hz : z ≤ b
  · rw [clamp_leq hb hz]
  · have hh := mul_nonneg (Real.smoothTransition.nonneg (2 * (z-b)/b)) (by linarith : 0 ≤ z-b)
    unfold clamp
    linarith
lemma clamp_cd (b : ℝ) : ContDiff ℝ ∞ (clamp b) := by
  have h : ContDiff ℝ ∞ (fun z : ℝ => Real.smoothTransition (2 * (z - b) / b)) :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp (show ContDiff ℝ ∞ (fun z : ℝ => 2 * (z - b) / b) by fun_prop)
  exact ((contDiff_const.sub h).mul (by fun_prop)).add (h.mul contDiff_const)
noncomputable def scale (a b z : ℝ) : ℝ := a * Real.cosh (z/a) * Real.sqrt (5*b / clamp b z)
noncomputable def alt (b : ℝ) (u : Plane) : ℝ := 2*b - 5*b*(u 0 ^ 2 + u 1 ^ 2)
noncomputable def profile (a b z : ℝ) : ℝ := (2*b-z) * cat a z / clamp b z
noncomputable def disk (a b : ℝ) (u : Plane) : Space := pt (scale a b (alt b u) * u 0) (scale a b (alt b u) * u 1) (alt b u)
noncomputable def back (a b : ℝ) (p : Space) : Plane := pl (p 0 / scale a b (p 2)) (p 1 / scale a b (p 2))
lemma scale_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℝ) : 0 < scale a b z := by
  unfold scale
  have := clamp_pos hb z
  positivity
lemma prof_cd {a b : ℝ} (hb : 0 < b) : ContDiff ℝ ∞ (profile a b) := by
  unfold profile cat
  apply ContDiff.div _ (clamp_cd b) (fun z => (clamp_pos hb z).ne')
  fun_prop
lemma prof_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℝ) (hz : profile a b z = 0) : deriv (profile a b) z ≠ 0 := by
  have hc (t : ℝ) : 0 < cat a t / clamp b t := by unfold cat; have := clamp_pos hb t; positivity
  have he : profile a b = (fun t => 2*b-t) * (fun t => cat a t / clamp b t) := by funext t; simp [profile, mul_div_assoc]
  have hz' : 2*b-z = 0 := by
    rw [he, Pi.mul_apply, mul_eq_zero] at hz
    exact hz.resolve_right (hc z).ne'
  have hd : DifferentiableAt ℝ (fun t => cat a t / clamp b t) z :=
    (cat_der ha z).differentiableAt.div ((clamp_cd b).differentiable (by simp) z) (clamp_pos hb z).ne'
  have hlin : HasDerivAt (fun t : ℝ => 2*b-t) (-1) z := (hasDerivAt_id z).const_sub (2*b)
  rw [he, (hlin.mul hd.hasDerivAt).deriv]
  simpa [hz'] using (hc z).ne'
lemma scale_cd {a b : ℝ} (hb : 0 < b) : ContDiff ℝ ∞ (scale a b) := by
  unfold scale
  apply ContDiff.mul
  · fun_prop
  · apply ContDiff.sqrt
    · exact contDiff_const.div (clamp_cd b) (fun z => (clamp_pos hb z).ne')
    · intro z
      exact (div_pos (by positivity) (clamp_pos hb z)).ne'
lemma disk_cd {a b : ℝ} (hb : 0 < b) : ContDiff ℝ ∞ (disk a b) := by
  have h : ContDiff ℝ ∞ (alt b) := by unfold alt; fun_prop
  have h' := (scale_cd (a := a) hb).comp h
  exact cd_pt (h'.mul (by fun_prop)) (h'.mul (by fun_prop)) h
lemma back_cd {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ContDiff ℝ ∞ (back a b) := by
  have h : ContDiff ℝ ∞ (fun p : Space => scale a b (p 2)) := (scale_cd hb).comp (by fun_prop)
  exact cd_pl ((show ContDiff ℝ ∞ (fun p : Space => p 0) by fun_prop).div h (fun p => (scale_pos ha hb _).ne'))
    ((show ContDiff ℝ ∞ (fun p : Space => p 1) by fun_prop).div h (fun p => (scale_pos ha hb _).ne'))
lemma disk_leftInv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Function.LeftInverse (back a b) (disk a b) := by
  intro u
  ext i
  fin_cases i <;> simp [back, disk, (scale_pos ha hb (alt b u)).ne']
lemma disk_inj_deriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : Plane) : Function.Injective (fderiv ℝ (disk a b) u) := by
  have h1 := (disk_cd hb (a := a)).differentiable (by simp) u
  have h2 := (back_cd ha hb).differentiable (by simp) (disk a b u)
  have h := (h2.hasFDerivAt.comp u h1.hasFDerivAt).fderiv
  have hident : back a b ∘ disk a b = id := funext (disk_leftInv ha hb)
  rw [hident, fderiv_id] at h
  intro x y he
  have hxy := congrArg (fderiv ℝ (back a b) (disk a b u)) he
  exact (congrArg (fun f : Plane →L[ℝ] Plane => f x) h).trans hxy |>.trans (congrArg (fun f : Plane →L[ℝ] Plane => f y) h).symm
lemma disk_level {a b : ℝ} (hb : 0 < b) (u : Plane) :
    disk a b u 0 ^ 2 + disk a b u 1 ^ 2 = profile a b (disk a b u 2) := by
  have h : 0 ≤ 5*b / clamp b (alt b u) := by have := clamp_pos hb (alt b u); positivity
  simp only [disk, pt0, pt1, pt2, profile, cat, scale, mul_pow, Real.sq_sqrt h]
  unfold alt
  ring
lemma disk_level_zero {a b : ℝ} (hb : 0 < b) (u : Plane) : level (profile a b) (disk a b u) = 0 :=
  sub_eq_zero.mpr (disk_level hb u)
lemma profile_cat {a b z : ℝ} (hb : 0 < b) (hz : z ≤ b) : profile a b z = cat a z := by
  unfold profile
  rw [clamp_leq hb hz]
  have h : 2*b-z ≠ 0 := by linarith
  field_simp
lemma disk_gap {a b : ℝ} (ha : 0 < a) (hb : 2 ≤ b) (u : Plane) :
    ¬ (1 < disk a b u 2 ∧ disk a b u 2 < 2 ∧ disk a b u 0 ^ 2 + disk a b u 1 ^ 2 < 1) := by
  intro ⟨hl, hu, hh⟩
  have hb' : 0 < b := by linarith
  rw [disk_level hb', profile_cat hb' (hu.le.trans hb), cat] at hh
  have hc : disk a b u 2 < a * Real.cosh (disk a b u 2 / a) := by
    rw [mul_comm a, ← div_lt_iff₀ ha]
    exact (Real.self_le_sinh_iff.mpr (by positivity)).trans_lt (Real.sinh_lt_cosh _)
  nlinarith
noncomputable def radius (a b : ℝ) : ℝ := Real.sqrt (cat a (-3*b) + (-3*b)^2)
lemma radius_sq (a b : ℝ) : radius a b ^ 2 = cat a (-3*b) + (-3*b)^2 := Real.sq_sqrt (by unfold cat; positivity)
lemma radius_ge {a b : ℝ} (hb : 0 < b) : 3*b ≤ radius a b := by
  have h := radius_sq a b
  have h' : 0 ≤ radius a b := Real.sqrt_nonneg _
  unfold cat at h
  nlinarith [sq_nonneg (a * Real.cosh (-3*b/a))]
lemma disk_embed {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : EmbeddedDiskIn (disk a b) (radius a b) := by
  refine ⟨fun n => ((disk_cd hb).of_le (nat_sm n)).contDiffOn, (disk_leftInv ha hb).injective.injOn, ?_, ?_, ?_⟩
  · intro u hu
    have hun : UniqueDiffOn ℝ ClosedDisk := by
      apply uniqueDiffOn_convex (convex_closedBall _ _)
      rw [interior_closedBall _ (by norm_num : (1:ℝ) ≠ 0)]
      exact ⟨0, Metric.mem_ball_self (by norm_num)⟩
    rw [fderivWithin_eq_fderiv (hun u hu) ((disk_cd hb).differentiable (by simp) u)]
    exact disk_inj_deriv ha hb u
  · intro u hu
    have hnu : ‖u‖ < 1 := by simpa [OpenDisk, dist_zero_right] using hu
    let z := alt b u
    have hz₁ : -3*b < z := by
      have hsq : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
      unfold z alt
      rw [← norm_pl]
      nlinarith [mul_pos hb (sub_pos.mpr hsq)]
    have hz₂ : z ≤ 2*b := by unfold z alt; exact sub_le_self _ (by positivity)
    have hzabs : |z| ≤ |(-3:ℝ)*b| := by rw [abs_of_neg (show (-3:ℝ)*b < 0 by linarith)]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hc : Real.cosh (z/a) ≤ Real.cosh ((-3*b)/a) := by
      apply Real.cosh_le_cosh.mpr
      rw [abs_div, abs_div]
      gcongr
    have hp : profile a b z ≤ cat a z := by
      unfold profile
      apply (div_le_iff₀ (clamp_pos hb _)).mpr
      have := clamp_ge hb z
      nlinarith [mul_nonneg (sub_nonneg.mpr this) (show 0 ≤ cat a z by unfold cat; positivity)]
    have hsq : cat a z ≤ cat a (-3*b) := by unfold cat; gcongr
    have hzsq : z ^ 2 < (-3*b)^2 := by
      have h₁ : 0 < z + 3*b := by linarith
      have h₂ : 0 < 3*b - z := by linarith
      nlinarith [mul_pos h₁ h₂]
    have heq : ‖disk a b u‖ ^ 2 = profile a b z + z^2 := by
      rw [norm_pt, disk_level hb]
      rfl
    have hh : ‖disk a b u‖ ^ 2 < radius a b ^ 2 := by rw [heq, radius_sq]; linarith
    change dist (disk a b u) 0 < radius a b
    rw [dist_zero_right]
    nlinarith [norm_nonneg (disk a b u), radius_ge (a := a) hb]
  · intro u hu
    have hnu : ‖u‖ = 1 := by simpa [dist_zero_right] using hu
    have hz : disk a b u 2 = -3*b := by simp [disk, alt, ← norm_pl, hnu]; ring
    have hh : ‖disk a b u‖ ^ 2 = radius a b ^ 2 := by
      rw [norm_pt, disk_level hb, hz, profile_cat hb (by linarith), radius_sq]
    change dist (disk a b u) 0 = radius a b
    rw [dist_zero_right]
    nlinarith [norm_nonneg (disk a b u), radius_ge (a := a) hb]

noncomputable def waist : Plane := pl (Real.sqrt (2/5)) 0
lemma waistsq : (Real.sqrt (2/5))^2 = (2/5:ℝ) := Real.sq_sqrt (by norm_num)
lemma waist_alt (b : ℝ) : alt b waist = 0 := by
  simp only [alt, waist, pl0, pl1, waistsq]
  ring
lemma waist_inside : waist ∈ OpenDisk := by
  change dist waist 0 < 1
  rw [dist_zero_right]
  have h : ‖waist‖ ^ 2 = 2/5 := by
    rw [norm_pl]
    simp only [waist, pl0, pl1, waistsq, zero_pow (by decide : 2 ≠ 0), add_zero]
  nlinarith [norm_nonneg waist]
lemma waist_components {a b : ℝ} (hb : 0 < b) : tangent (disk a b) waist 0 1 = 0 ∧ tangent (disk a b) waist 1 2 = 0 := by
  have hf := (disk_cd (a := a) hb).differentiable (by simp) waist
  have hc' := (scale_cd (a := a) hb).differentiable (by simp)
  have hc : DifferentiableAt ℝ (fun u => scale a b (alt b u)) waist := by unfold alt; fun_prop
  constructor
  · unfold tangent
    rw [← fcoord hf]
    change fderiv ℝ ((fun u : Plane => scale a b (alt b u)) * (fun u => u 1)) waist (EuclideanSpace.single 0 1) = 0
    rw [fderiv_mul hc (by fun_prop : DifferentiableAt ℝ (fun u : Plane => u 1) waist), (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 waist 1).fderiv]
    simp [waist]
  · unfold tangent
    rw [← fcoord hf]
    change fderiv ℝ (alt b) waist (EuclideanSpace.single 1 1) = 0
    have h0 := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 waist 0).pow 2
    have h1 := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 waist 1).pow 2
    have hD := (((h0.add h1).const_mul (5*b)).const_sub (2*b)).fderiv
    change fderiv ℝ (alt b) waist = _ at hD
    rw [hD]
    simp [waist]
lemma waist_val {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : disk a b waist = pt a 0 0 := by
  have hz : disk a b waist 2 = 0 := waist_alt b
  have hy : disk a b waist 1 = 0 := by simp [disk, waist]
  have hx : 0 < disk a b waist 0 := by
    simp only [disk, pt0, waist, pl0]
    exact mul_pos (scale_pos ha hb _) (Real.sqrt_pos.2 (by norm_num))
  have hh := disk_level (a := a) hb waist
  rw [hy, hz, profile_cat hb hb.le, cat] at hh
  simp at hh
  have he : (disk a b waist 0 - a) * (disk a b waist 0 + a) = 0 := by nlinarith only [hh]
  ext i
  fin_cases i
  · exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (add_pos hx ha).ne')
  · exact hy
  · exact hz
lemma curv_at {g : Space → MetricMatrix} {f : Plane → Space} {u : Plane} {a v w : ℝ}
    (ha : 0 < a) (hv : v ≠ 0) (hw : w ≠ 0) (hmetric : g (f u) = 1)
    (hT0 : tangent f u 0 = pt 0 0 v) (hT1 : tangent f u 1 = pt 0 w 0)
    (hA00 : secondFundamental g f u 0 0 = pt (v^2/a) 0 0)
    (hA01 : secondFundamental g f u 0 1 = 0) (hA10 : secondFundamental g f u 1 0 = 0)
    (hA11 : secondFundamental g f u 1 1 = pt (-w^2/a) 0 0) : curvatureSq g f u = 2 / a^2 := by
  have hI : inducedMetric g f u = Matrix.diagonal ![v^2,w^2] := by
    ext i j
    change metricPair (g (f u)) (tangent f u i) (tangent f u j) = _
    fin_cases i <;> fin_cases j <;> simp [hmetric, pair_one, dot_three, hT0, hT1, pow_two]
  have hi : (Matrix.diagonal ![v^2,w^2])⁻¹ = Matrix.diagonal ![(v^2)⁻¹,(w^2)⁻¹] := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hv, hw]
  simp [curvatureSq, hmetric, hI, hA00, hA01, hA10, hA11, hi, Fin.sum_univ_two, pair_one, dot_three, Matrix.diagonal_apply]
  field_simp
  <;> ring
noncomputable def metric (a b : ℝ) : Space → MetricMatrix := conform (bend (profile a b))
lemma metric_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p : Space} (hp : p 2 < b) : metric a b p = 1 := by
  have hh : coeff (profile a b) p = 0 := by
    unfold coeff
    rw [cat_zero ha hp (fun _ ht => profile_cat hb ht.le)]
    simp
  simp [metric, conform, bend, hh]
lemma disk_curv {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) :
    ENNReal.ofReal (2/a^2) ≤ unitBallCurvatureSup (metric a b) (disk a b) := by
  let f := disk a b
  let P := profile a b
  have hf : ContDiff ℝ ∞ f := disk_cd hb
  have hP : ContDiff ℝ ∞ P := prof_cd hb
  have hl : ∀ u, level P (f u) = 0 := disk_level_zero hb
  have hd : ∀ p, 0 < dd P p := dd_pos (prof_zero ha hb)
  have hval : f waist = pt a 0 0 := waist_val ha hb
  have hz' : f waist 2 = 0 := by rw [hval, pt2]
  obtain ⟨_,hy,hz⟩ := jets ha hb (fun _ ht => profile_cat hb ht.le (a := a))
  have h1 : deriv P 0 = 0 := by simpa [P] using hy
  have h2 : deriv (deriv P) 0 = 2 := by simpa [P] using hz
  have hn' : normal P (f waist) = pt (2*a) 0 0 := by simp [normal, hval, h1]
  have hdn : dd P (f waist) = 4*a^2 := by rw [dd_on (hl waist), hn', dot_three]; simp; ring
  have hk : coeff P (f waist) = 0 := by unfold coeff; rw [hz', h1, h2]; ring
  have htan := lev_tan (hP.differentiable (by simp)) (hf.differentiable (by simp)) hl waist
  have hx (i : Fin 2) : tangent f waist i 0 = 0 := by
    have hh := htan i
    rw [hn', dot_three] at hh
    simp at hh
    exact hh.resolve_left ha.ne'
  obtain ⟨hy, hz⟩ := waist_components (a := a) hb
  let v := tangent f waist 0 2
  let w := tangent f waist 1 1
  have ht₀ : tangent f waist 0 = pt 0 0 v := by ext k; fin_cases k <;> first | exact hx _ | exact hy | rfl
  have ht₁ : tangent f waist 1 = pt 0 w 0 := by ext k; fin_cases k <;> first | exact hx _ | exact hz | rfl
  have hinj := disk_inj_deriv ha hb waist
  have hn (k : Fin 2) : tangent f waist k ≠ 0 := by
    intro h
    have h' : fderiv ℝ f waist (EuclideanSpace.single k 1) = fderiv ℝ f waist 0 := by simpa [tangent] using h
    have h'' := congrArg (fun u : Plane => u k) (hinj h')
    simpa using h''
  have hv : v ≠ 0 := by intro h; apply hn 0; rw [ht₀, h, pt_zero]
  have hw : w ≠ 0 := by intro h; apply hn 1; rw [ht₁, h, pt_zero]
  have hA (i j : Fin 2) : secondFundamental (metric a b) f waist i j =
      (-hes P (f waist) (tangent f waist i) (tangent f waist j) / (4*a^2)) • pt (2*a) 0 0 := by
    change secondFundamental (conform (bend P)) f waist i j = _
    rw [bendA hP hd hf hl waist hinj, hk, hdn, hn']; simp
  have h00 : secondFundamental (metric a b) f waist 0 0 = pt (v^2/a) 0 0 := by
    rw [hA, ht₀]
    ext k
    fin_cases k <;> simp [PiLp.smul_apply, hes, hz', h2] <;> field_simp <;> ring
  have h11 : secondFundamental (metric a b) f waist 1 1 = pt (-w^2/a) 0 0 := by
    rw [hA, ht₁]
    ext k
    fin_cases k <;> simp [PiLp.smul_apply, hes, hz', h2] <;> field_simp <;> ring
  have h01 : secondFundamental (metric a b) f waist 0 1 = 0 := by rw [hA, ht₀, ht₁]; simp [hes]
  have h10 : secondFundamental (metric a b) f waist 1 0 = 0 := by rw [hA, ht₀, ht₁]; simp [hes]
  have hm : metric a b (f waist) = 1 := bend_value (hl waist)
  rw [← curv_at ha hv hw hm ht₀ ht₁ h00 h01 h10 h11]
  apply le_sSup
  refine ⟨waist, ⟨waist_inside, ?_⟩, rfl⟩
  change dist (f waist) 0 < 1
  rw [hval, dist_zero_right]
  have hs : ‖pt a 0 0‖^2 = a^2 := by rw [norm_pt]; simp
  nlinarith [norm_nonneg (pt a 0 0)]

lemma local_metric {g : ℕ → Space → MetricMatrix}
    (h : ∀ (i : ℕ) (p : Space), p 2 < (i : ℝ) + 2 → g i p = 1) : ConvergesLocallySmoothlyToEuclidean g := by
  intro K hK a b n
  have hcn : Continuous (fun p : Space => p 2) := by fun_prop
  obtain ⟨M,hM⟩ := (hK.image hcn).bddAbove
  have hi : ∀ᶠ i : ℕ in atTop, M < (i : ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop M
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hi] with i hi p hp
  have hh : p 2 ≤ M := hM ⟨p,hp,rfl⟩
  have hopen : IsOpen {q : Space | q 2 < (i : ℝ) + 2} := isOpen_lt hcn continuous_const
  have hloc : (fun q => g i q a b) =ᶠ[𝓝 p] fun _ => (1 : MetricMatrix) a b := by
    have he : ∀ᶠ q in 𝓝 p, q 2 < (i : ℝ) + 2 := hopen.mem_nhds (show p 2 < (i : ℝ) + 2 by linarith)
    exact he.mono (fun q hq => congrArg (fun M : MetricMatrix => M a b) (h i q hq))
  rw [(hloc.iteratedFDeriv ℝ n).eq_of_nhds, dist_self]
  exact hε
lemma curvature_limit {g : ℕ → Space → MetricMatrix} {f : ℕ → Plane → Space}
    (h : ∀ i : ℕ, ENNReal.ofReal ((i : ℝ) + 1) ≤ unitBallCurvatureSup (g i) (f i)) :
    Tendsto (fun i => unitBallCurvatureSup (g i) (f i)) atTop (𝓝 ⊤) := by
  apply tendsto_order.2
  refine ⟨?_, fun x hx => (not_lt_of_ge le_top hx).elim⟩
  intro x hx
  have hx' : ∀ᶠ i : ℕ in atTop, x.toReal < (i : ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop x.toReal
  filter_upwards [hx'] with i hi
  apply lt_of_lt_of_le _ (h i)
  rw [← ENNReal.ofReal_toReal hx.ne]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
lemma charts_hit {surf : ℕ → Set Space} {S : Set Space} {α : NNReal}
    (h : ConvergesToHorizontalFoliationOff surf S α) {p : Space} (hp : p ∉ S)
    {W : Set Space} (hW : IsOpen W) (hpW : p ∈ W) : ∀ᶠ j in atTop, (surf j ∩ W).Nonempty := by
  obtain ⟨r, hr, hU, e, heights, he, huni, hholder, hdense⟩ := h p hp
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.mp hW p hpW
  have hun := Metric.tendstoUniformlyOn_iff.mp huni (δ / 2) (by positivity)
  have hd := hdense (min r (δ / 2)) (lt_min hr (by positivity))
  filter_upwards [he, hun, hd] with i hi hui hdi
  obtain ⟨t, ht, ht'⟩ := hdi (p 2) (Metric.mem_ball_self hr)
  let q := pt (p 0) (p 1) t
  have hq : ∀ a : Fin 3, dist (q a) (p a) < r := by
    have := lt_of_lt_of_le (dist_comm (p 2) t ▸ ht') (min_le_left r (δ / 2))
    intro a
    fin_cases a <;> simp [q, *]
  have hq' : dist q p < δ / 2 := by
    have hh : q - p = EuclideanSpace.single 2 (t - p 2) := by
      ext a
      fin_cases a <;> simp [q]
    rw [dist_eq_norm, hh, EuclideanSpace.norm_single, Real.norm_eq_abs, ← Real.dist_eq, dist_comm t (p 2)]
    exact lt_of_lt_of_le ht' (min_le_right _ _)
  refine ⟨e i q, (hi.2.2.2 q hq).2 ht, hδW ?_⟩
  have hh : dist (e i q) q < δ / 2 := by simpa only [id_eq, dist_comm] using hui q hq
  exact (dist_triangle _ q _).trans_lt (by linarith)
lemma curve_dense_compl {S : ℝ → Space} {L : NNReal} (h : LipschitzWith L S) : Dense (Set.range S)ᶜ := by
  apply dense_compl_of_dimH_lt_finrank
  have hh := h.dimH_range_le
  rw [Real.dimH_univ] at hh
  refine hh.trans_lt ?_
  simp
lemma rotate_comp (A B : MetricMatrix) (x : Space) : rotate A (rotate B x) = rotate (A * B) x := by
  ext a
  exact congrFun (Matrix.mulVec_mulVec (fun a => x a) A B) a
lemma rotate_one (x : Space) : rotate 1 x = x := by
  ext a
  exact congrFun (Matrix.one_mulVec (fun a => x a)) a
lemma rotate_cont (Q : MetricMatrix) : Continuous (rotate Q) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi ?_)
  intro a
  change Continuous (fun x : Space => ∑ b, Q a b * x b)
  fun_prop
lemma excludes_charts (f : ℕ → Plane → Space) (V : Set Space) (hop : IsOpen V)
    (hne : V.Nonempty) (hgap : ∀ᶠ i in atTop, Disjoint (f i '' ClosedDisk) V)
    (j : ℕ → ℕ) (hj : StrictMono j) (Q : MetricMatrix) (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (S : ℝ → Space) (L : NNReal) (hS : LipschitzWith L S) (α : NNReal) :
    ¬ ConvergesToHorizontalFoliationOff (fun k => rotate Q '' (f (j k) '' ClosedDisk)) (Set.range S) α := by
  intro hc
  have inv₂ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1 hQ
  have inv₁ : Qᵀ * Q = 1 := mul_eq_one_comm.mp inv₂
  let W := rotate Qᵀ ⁻¹' V
  have hW : IsOpen W := hop.preimage (rotate_cont _)
  have hnon : W.Nonempty := by
    rcases hne with ⟨p, hp⟩
    exact ⟨rotate Q p, by simpa [W, rotate_comp, inv₁, rotate_one] using hp⟩
  obtain ⟨p, hpW, hp⟩ := (dense_iff_inter_open.mp (curve_dense_compl hS)) W hW hnon
  have hh := charts_hit hc hp hW hpW
  have hd := hj.tendsto_atTop.eventually hgap
  obtain ⟨i, hi, hi'⟩ := (hh.and hd).exists
  obtain ⟨x, ⟨y, hy, rfl⟩, hx⟩ := hi
  have hmem : y ∈ V := by simpa [W, rotate_comp, inv₁, rotate_one] using hx
  exact Set.disjoint_left.mp hi' hy hmem

end OMA.Capped

open OMA.Capped

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338852.main) := by
  intro h
  let b (i : ℕ) : ℝ := (i : ℝ) + 2
  let a (i : ℕ) : ℝ := 1 / b i
  let R (i : ℕ) := radius (a i) (b i)
  let f (i : ℕ) := disk (a i) (b i)
  let g (i : ℕ) := metric (a i) (b i)
  have hbb (i : ℕ) : 2 ≤ b i := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hb (i : ℕ) : 0 < b i := by dsimp [b]; positivity
  have ha (i : ℕ) : 0 < a i := one_div_pos.mpr (hb i)
  have ha' (i : ℕ) : a i < 1 := by exact (div_lt_iff₀ (hb i)).mpr (by linarith [hbb i])
  have hR : Tendsto R atTop atTop := by
    apply tendsto_atTop.2
    intro M
    have he : ∀ᶠ (i : ℕ) in atTop, M ≤ (i : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop M
    filter_upwards [he] with i hi
    exact hi.trans ((show (i : ℝ) ≤ 3*b i by dsimp [b]; nlinarith [Nat.cast_nonneg (α := ℝ) i]).trans (radius_ge (hb i)))
  have hf (i : ℕ) : EmbeddedDiskIn (f i) (R i) := disk_embed (ha i) (hb i)
  have hd (i : ℕ) := dd_pos (prof_zero (ha i) (hb i))
  have hg (i : ℕ) : SmoothMetricOn (g i) (Metric.ball 0 (R i)) := conform_smooth (bend_cd (prof_cd (hb i)) (hd i)) _
  have hm (i : ℕ) : MinimalDisk (g i) (f i) := bend_minimal (prof_cd (hb i)) (hd i) (disk_cd (hb i)) (disk_level_zero (hb i)) (disk_inj_deriv (ha i) (hb i))
  have hl : ConvergesLocallySmoothlyToEuclidean g := local_metric (fun i p hp => metric_eq (ha i) (hb i) hp)
  have hcurv : Tendsto (fun i => unitBallCurvatureSup (g i) (f i)) atTop (𝓝 ⊤) := by
    apply curvature_limit
    intro i
    apply le_trans (ENNReal.ofReal_le_ofReal _) (disk_curv (ha i) (ha' i) (hb i))
    have he : 2 / (a i)^2 = 2 * (b i)^2 := by dsimp only [a]; field_simp
    rw [he]
    dsimp [b]
    nlinarith [Nat.cast_nonneg (α := ℝ) i, sq_nonneg (i : ℝ)]
  obtain ⟨j,Q,S,L,hj,hQ,_,hS,hc⟩ := h R f g hR hf hg hm hl hcurv
  let V : Set Space := {x | 1 < x 2 ∧ x 2 < 2 ∧ x 0^2 + x 1^2 < 1}
  have hV : IsOpen V := by
    exact (isOpen_lt continuous_const (by fun_prop : Continuous (fun x : Space => x 2))).inter
      ((isOpen_lt (by fun_prop : Continuous (fun x : Space => x 2)) continuous_const).inter
       (isOpen_lt (by fun_prop : Continuous (fun x : Space => x 0^2 + x 1^2)) continuous_const))
  have hn : V.Nonempty := ⟨pt 0 0 (3/2), by norm_num [V]⟩
  have hgap : ∀ᶠ i in atTop, Disjoint (f i '' ClosedDisk) V := by
    apply Eventually.of_forall
    intro i
    rw [Set.disjoint_left]
    rintro _ ⟨u,hu,rfl⟩ hv
    exact disk_gap (ha i) (hbb i) u hv
  exact excludes_charts f V hV hn hgap j hj Q hQ S L hS _ (hc (1/2) (by norm_num) (by norm_num))