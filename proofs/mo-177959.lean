import OMAStatements.S_mo_177959
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Disproof of MathOverflow 177959

We take `S = {(x, y, z) ∈ ℝ³ : x² / 4 + y² + z² = 1}`, a compact connected `C^∞` prolate
ellipsoid of revolution in `ℝ³`, and its interior focal endpoint `p = (3 / 2, 0, 0)`.

1. `p` lies in the bounded connected component `{(x, y, z) : x² / 4 + y² + z² < 1}` of `ℝ³ \ S`,
   yet `p ∉ InteriorMedialAxis S`: for every `q = (x, y, z) ∈ S`,
   `dist(p, q)² = 1 / 4 + (3 / 4) (x - 2)²`, so `(2, 0, 0)` is the unique closest point on `S`
   to `p`.
2. For every `ε ∈ (0, 1 / 4)` and every `w = p + ε • u ∈ ∂B_ε(p)` off the `x`-axis, the distance
   function `T(w) = dist(w, S)` has a unique closest point `q_*(w) ∈ S` and is differentiable at
   `w` (proved directly by sandwiching `T` between an outer and an inner tangent sphere along the
   same normal ray), with exact outward normal component
   `⟨∇T(w), N(w)⟩ = (-x_*(u) u₀ - 4 s_*(u) ρ(u)) / √(16 - 3 x_*(u)²)`,
   where `s_* = √(1 - x_*² / 4)` and `(4 (3 / 2 + ε u₀) - 3 x_*) s_* = ε ρ(u) x_*`.
3. Under reflection `u₀ ↦ -u₀`, monotonicity of `x_*` makes the first term integrate to a
   non-positive value over `S²`, while the second term is non-positive everywhere and satisfies
   `s_*(u) ≥ (1 / 2) ε^(1 / 3)` on the positive-measure southern belt
   `{u ∈ S² : u₀ < 0 ∧ 1 / 2 < ρ(u)}`. Scaling `μH[2]` by `ε²` and `Vol(B_ε(p))` by `ε³` yields
   `normalizedBoundaryFlux S p ε ≤ -C ε^(-2 / 3) → -∞` as `ε → 0⁺`, refuting `main`.
-/

namespace Mo177959

open Filter MeasureTheory Metric Set OMA.S_mo_177959

/-! ### Coordinates and elementary geometry in `E3` -/

noncomputable def e3 (a b c : ℝ) : E3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a, b, c]

lemma e3_zero (a b c : ℝ) : e3 a b c 0 = a := rfl
lemma e3_one (a b c : ℝ) : e3 a b c 1 = b := rfl
lemma e3_two (a b c : ℝ) : e3 a b c 2 = c := rfl

lemma e3_ext {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma norm_sq_eq (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

lemma dist_sq_eq (x y : E3) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  rfl

lemma inner_eq (x y : E3) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

noncomputable def coordCLM (i : Fin 3) : E3 →L[ℝ] ℝ :=
  EuclideanSpace.proj i

lemma coordCLM_apply (i : Fin 3) (x : E3) : coordCLM i x = x i := rfl

lemma continuous_e3 {α : Type*} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun t => e3 (f t) (g t) (h t)) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

/-! ### The prolate ellipsoid `x² / 4 + y² + z² = 1` and focal point `(3 / 2, 0, 0)` -/

noncomputable def ellipsoidFun (x : E3) : ℝ :=
  x 0 ^ 2 / 4 + x 1 ^ 2 + x 2 ^ 2 - 1

def ellipsoid : Set E3 :=
  {x : E3 | ellipsoidFun x = 0}

noncomputable def focalPt : E3 := e3 (3 / 2) 0 0
noncomputable def apexPt : E3 := e3 2 0 0

lemma mem_ellipsoid_iff (x : E3) :
    x ∈ ellipsoid ↔ x 0 ^ 2 / 4 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  change ellipsoidFun x = 0 ↔ _
  simp only [ellipsoidFun, sub_eq_zero]

lemma apexPt_mem_ellipsoid : apexPt ∈ ellipsoid := by
  rw [mem_ellipsoid_iff]
  change (2 : ℝ) ^ 2 / 4 + 0 ^ 2 + 0 ^ 2 = 1
  norm_num

lemma contDiff_ellipsoidFun : ContDiff ℝ (⊤ : ℕ∞) ellipsoidFun := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E3 => x 0) := (coordCLM 0).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E3 => x 1) := (coordCLM 1).contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E3 => x 2) := (coordCLM 2).contDiff
  have hsq : ∀ {f : E3 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) (fun x => f x ^ 2) :=
    fun hf => by simpa only [sq] using hf.mul hf
  have hdiv4 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E3 => x 0 ^ 2 / 4) := by
    simpa only [div_eq_mul_inv] using (hsq h0).mul contDiff_const
  exact ((hdiv4.add (hsq h1)).add (hsq h2)).sub contDiff_const

lemma fderiv_ellipsoidFun_ne_zero {q : E3} (hq : q ∈ ellipsoid) :
    fderiv ℝ ellipsoidFun q ≠ 0 := by
  have hsq : ∀ i : Fin 3, HasFDerivAt (fun x : E3 => x i ^ 2) ((2 * q i) • coordCLM i) q :=
    fun i => by
      have hm := (coordCLM i).hasFDerivAt (x := q) |>.mul ((coordCLM i).hasFDerivAt (x := q))
      have heq : q i • coordCLM i + q i • coordCLM i = (2 * q i) • coordCLM i := by
        rw [← add_smul, two_mul]
      have hfn : (fun x : E3 => x i ^ 2) = ((coordCLM i) * (coordCLM i)) := by
        ext x; simp [coordCLM_apply, sq]
      rw [hfn]; simpa only [coordCLM_apply, heq] using hm
  have hd0 : HasFDerivAt (fun x : E3 => x 0 ^ 2 / 4) ((2 * q 0 / 4) • coordCLM 0) q := by
    simpa [div_eq_mul_inv, smul_smul, mul_comm] using (hsq 0).mul_const (4 : ℝ)⁻¹
  have hd1 := hsq 1
  have hd2 := hsq 2
  have hd : HasFDerivAt ellipsoidFun
      (((2 * q 0 / 4) • coordCLM 0 + (2 * q 1) • coordCLM 1 + (2 * q 2) • coordCLM 2) - 0) q :=
    ((hd0.add hd1).add hd2).sub (hasFDerivAt_const (1 : ℝ) q)
  intro hzero
  have happ : fderiv ℝ ellipsoidFun q q = 0 := by rw [hzero]; rfl
  rw [hd.fderiv] at happ
  simp only [sub_zero, add_apply, smul_apply,
    coordCLM_apply, smul_eq_mul] at happ
  have hq' := (mem_ellipsoid_iff q).mp hq
  linarith

lemma isCompact_ellipsoid : IsCompact ellipsoid := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq contDiff_ellipsoidFun.continuous continuous_const) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨2, fun x hx => ?_⟩
  have hx' := (mem_ellipsoid_iff x).mp hx
  have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
    rw [norm_sq_eq]
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  nlinarith [norm_nonneg x]

lemma isConnected_ellipsoid : IsConnected ellipsoid := by
  have hrank : 1 < Module.rank ℝ E3 := by
    have hfr : Module.finrank ℝ E3 = 3 := by simp [E3]
    rw [← Module.finrank_eq_rank, hfr]
    norm_num
  have hsph : IsConnected (Metric.sphere (0 : E3) 1) :=
    isConnected_sphere hrank (0 : E3) zero_le_one
  let f : E3 → E3 := fun u => e3 (2 * u 0) (u 1) (u 2)
  have hf : Continuous f :=
    continuous_e3 (continuous_const.mul (coordCLM 0).continuous)
      (coordCLM 1).continuous (coordCLM 2).continuous
  have himg : f '' Metric.sphere (0 : E3) 1 = ellipsoid := by
    ext x; constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : ‖u‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.mp hu, one_pow]
      rw [norm_sq_eq] at hu'
      rw [mem_ellipsoid_iff]
      change (2 * u 0) ^ 2 / 4 + u 1 ^ 2 + u 2 ^ 2 = 1
      linarith
    · intro hx
      have hx' := (mem_ellipsoid_iff x).mp hx
      refine ⟨e3 (x 0 / 2) (x 1) (x 2), ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm]
        have hsq : ‖e3 (x 0 / 2) (x 1) (x 2)‖ ^ 2 = 1 := by
          rw [norm_sq_eq]; change (x 0 / 2) ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1; linarith
        nlinarith [norm_nonneg (e3 (x 0 / 2) (x 1) (x 2))]
      · exact e3_ext (by change 2 * (x 0 / 2) = x 0; ring) rfl rfl
  rw [← himg]
  exact hsph.image f hf.continuousOn

lemma isSmoothClosedSurface_ellipsoid : IsSmoothClosedSurface ellipsoid :=
  ⟨⟨apexPt, apexPt_mem_ellipsoid⟩, isCompact_ellipsoid, isConnected_ellipsoid,
    fun q hq => ⟨Set.univ, isOpen_univ, trivial, ellipsoidFun, contDiff_ellipsoidFun,
      by ext x; simp [ellipsoid], fderiv_ellipsoidFun_ne_zero hq⟩⟩

lemma focalPt_inBoundedComponent : InBoundedComplementComponent ellipsoid focalPt := by
  have hfp : ellipsoidFun focalPt < 0 := by
    change (3 / 2 : ℝ) ^ 2 / 4 + 0 ^ 2 + 0 ^ 2 - 1 < 0; norm_num
  have hmem : focalPt ∈ ellipsoidᶜ := fun h => hfp.ne h
  refine ⟨hmem, ?_⟩
  let U : Set E3 := {x | ellipsoidFun x < 0}
  have hUo : IsOpen U := isOpen_lt contDiff_ellipsoidFun.continuous continuous_const

  have hsub : connectedComponentIn ellipsoidᶜ focalPt ⊆ U := by
    intro y hy
    have hconn : IsPreconnected (connectedComponentIn ellipsoidᶜ focalPt) :=
      isPreconnected_connectedComponentIn
    let V : Set E3 := {x | 0 < ellipsoidFun x}
    have hVo : IsOpen V := isOpen_lt continuous_const contDiff_ellipsoidFun.continuous
    have hcov : connectedComponentIn ellipsoidᶜ focalPt ⊆ U ∪ V := fun z hz => by
      have hne : ellipsoidFun z ≠ 0 := connectedComponentIn_subset ellipsoidᶜ focalPt hz
      exact lt_or_gt_of_ne hne
    have hdisj : ¬ (connectedComponentIn ellipsoidᶜ focalPt ∩ (U ∩ V)).Nonempty := by
      rintro ⟨z, _, hzU, hzV⟩
      exact lt_asymm (show ellipsoidFun z < 0 from hzU) (show 0 < ellipsoidFun z from hzV)
    have hUhit : (connectedComponentIn ellipsoidᶜ focalPt ∩ U).Nonempty :=
      ⟨focalPt, mem_connectedComponentIn hmem, hfp⟩
    by_contra hyU
    have hyV : y ∈ V := (hcov hy).resolve_left hyU
    rcases hconn U V hUo hVo hcov hUhit ⟨y, hy, hyV⟩ with ⟨z, hz, hzU, hzV⟩
    exact hdisj ⟨z, hz, hzU, hzV⟩
  refine Bornology.IsBounded.subset ?_ hsub
  rw [isBounded_iff_forall_norm_le]
  refine ⟨2, fun x hx => ?_⟩
  have hx' : x 0 ^ 2 / 4 + x 1 ^ 2 + x 2 ^ 2 < 1 := by
    change ellipsoidFun x < 0 at hx; simp only [ellipsoidFun] at hx; linarith
  have hsq : ‖x‖ ^ 2 ≤ 4 := by rw [norm_sq_eq]; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  nlinarith [norm_nonneg x]

lemma focalPt_not_mem_medialAxis : focalPt ∉ InteriorMedialAxis ellipsoid := by
  rintro ⟨_, q₁, q₂, hne, h₁, h₂⟩
  have huniq : ∀ q : E3, IsClosestPoint ellipsoid focalPt q → q = apexPt := by
    intro q ⟨hqS, hqle⟩
    have hq' := (mem_ellipsoid_iff q).mp hqS
    have hda : dist focalPt apexPt ^ 2 = 1 / 4 := by
      rw [dist_sq_eq]; change (3 / 2 - (2 : ℝ)) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = 1 / 4; norm_num
    have hdq : dist focalPt q ^ 2 = 1 / 4 + 3 / 4 * (q 0 - 2) ^ 2 := by
      rw [dist_sq_eq]
      change (3 / 2 - q 0) ^ 2 + (0 - q 1) ^ 2 + (0 - q 2) ^ 2 = _
      linarith
    have hle : dist focalPt q ^ 2 ≤ dist focalPt apexPt ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (hqle apexPt apexPt_mem_ellipsoid) 2
    have hq0 : q 0 = 2 := by nlinarith [sq_nonneg (q 0 - 2)]
    rw [hq0] at hq'
    have hq1 : q 1 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
    have hq2 : q 2 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
    exact e3_ext hq0 hq1 hq2
  exact hne ((huniq q₁ h₁).trans (huniq q₂ h₂).symm)

/-! ### Exact closest point and critical coordinate `critX a ρ` off the `x`-axis -/

noncomputable def ellS (x : ℝ) : ℝ :=
  Real.sqrt (1 - x ^ 2 / 4)

lemma ellS_pos {x : ℝ} (hx : |x| < 2) : 0 < ellS x :=
  Real.sqrt_pos.mpr (by nlinarith [sq_abs x, abs_nonneg x])

lemma ellS_sq {x : ℝ} (hx : |x| ≤ 2) : ellS x ^ 2 = 1 - x ^ 2 / 4 :=
  Real.sq_sqrt (by nlinarith [sq_abs x, abs_nonneg x])

noncomputable def critPsi (a ρ x : ℝ) : ℝ :=
  3 / 2 * x + ρ * x / (2 * ellS x) - 2 * a

lemma critPsi_strictMono {a ρ : ℝ} (hρ : 0 < ρ) :
    StrictMonoOn (critPsi a ρ) (Ico 0 2) := by
  intro x hx y hy hxy
  have hxs : 0 < ellS x := ellS_pos (by rw [abs_of_nonneg hx.1]; exact hx.2)
  have hys : 0 < ellS y := ellS_pos (by rw [abs_of_nonneg hy.1]; exact hy.2)
  have hsle : ellS y ≤ ellS x :=
    Real.sqrt_le_sqrt (by nlinarith [hx.1, hy.1, hx.2, hy.2])
  have hfrac : ρ * x / (2 * ellS x) ≤ ρ * y / (2 * ellS y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ρ * x * (2 * ellS y) ≤ ρ * y * (2 * ellS y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy.le hρ.le) (by positivity)
    have h2 : ρ * y * (2 * ellS y) ≤ ρ * y * (2 * ellS x) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hρ.le hy.1)
    exact h1.trans h2
  simp only [critPsi]
  linarith

lemma continuousOn_critPsi (a ρ : ℝ) : ContinuousOn (critPsi a ρ) (Ioo (-2) 2) := by
  have hs : ContinuousOn ellS (Ioo (-2) 2) :=
    (continuous_const.sub ((continuous_pow 2).div_const 4)).continuousOn.sqrt
  have hne : ∀ x ∈ Ioo (-2 : ℝ) 2, 2 * ellS x ≠ 0 := fun x hx =>
    mul_ne_zero two_ne_zero (ellS_pos (abs_lt.mpr hx)).ne'
  exact (((continuous_const.mul continuous_id).continuousOn).add
    ((continuous_const.mul continuous_id).continuousOn.div
      (continuous_const.continuousOn.mul hs) hne)).sub continuous_const.continuousOn

lemma exists_critX {a ρ : ℝ} (ha : a ∈ Ioo (5 / 4 : ℝ) (7 / 4)) (hρ : ρ ∈ Ioo (0 : ℝ) (1 / 4)) :
    ∃ x ∈ Ioo a 2, critPsi a ρ x = 0 := by
  have has : 1 / 3 < ellS a := by
    have h1 : (1 / 3 : ℝ) ^ 2 < 1 - a ^ 2 / 4 := by nlinarith [ha.1, ha.2]
    exact (Real.lt_sqrt (by norm_num)).mpr h1
  have hneg : critPsi a ρ a < 0 := by
    have hdiv : ρ * a / (2 * ellS a) < a / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [ha.1, hρ.1, hρ.2, has]
    simp only [critPsi]; linarith
  let x₁ : ℝ := 2 * Real.sqrt (1 - (ρ / 4) ^ 2)
  have hx₁_gt : 7 / 4 < x₁ := by
    have h1 : (7 / 8 : ℝ) ^ 2 < 1 - (ρ / 4) ^ 2 := by nlinarith [hρ.1, hρ.2]
    have h2 : (7 / 8 : ℝ) < Real.sqrt (1 - (ρ / 4) ^ 2) := (Real.lt_sqrt (by norm_num)).mpr h1
    linarith
  have hx₁_lt : x₁ < 2 := by
    have h1 : Real.sqrt (1 - (ρ / 4) ^ 2) < Real.sqrt 1 :=
      Real.sqrt_lt_sqrt (by nlinarith [hρ.1, hρ.2]) (by nlinarith [hρ.1, hρ.2])
    rw [Real.sqrt_one] at h1; linarith
  have hs₁ : ellS x₁ = ρ / 4 := by
    simp only [ellS, x₁]
    have hsq : (2 * Real.sqrt (1 - (ρ / 4) ^ 2)) ^ 2 / 4 = 1 - (ρ / 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])]; ring
    rw [hsq, show 1 - (1 - (ρ / 4) ^ 2) = (ρ / 4) ^ 2 by ring,
      Real.sqrt_sq (by linarith [hρ.1])]
  have hpos : 0 < critPsi a ρ x₁ := by
    simp only [critPsi, hs₁]
    have hfrac : ρ * x₁ / (2 * (ρ / 4)) = 2 * x₁ := by field_simp [hρ.1.ne']; ring
    rw [hfrac]; linarith [ha.2, hx₁_gt]
  have hax₁ : a < x₁ := ha.2.trans hx₁_gt
  have hsub : Icc a x₁ ⊆ Ioo (-2) 2 := fun z hz =>
    ⟨by linarith [ha.1, hz.1], hz.2.trans_lt hx₁_lt⟩
  have hmem0 : (0 : ℝ) ∈ Icc (critPsi a ρ a) (critPsi a ρ x₁) := ⟨hneg.le, hpos.le⟩
  rcases intermediate_value_Icc hax₁.le ((continuousOn_critPsi a ρ).mono hsub) hmem0 with
    ⟨x, hxI, hx0⟩
  have hxa : a < x := lt_of_le_of_ne hxI.1 (fun h => hneg.ne (h ▸ hx0))
  exact ⟨x, ⟨hxa, hxI.2.trans_lt hx₁_lt⟩, hx0⟩

noncomputable def critX (a ρ : ℝ) : ℝ :=
  if h : a ∈ Ioo (5 / 4 : ℝ) (7 / 4) ∧ ρ ∈ Ioo (0 : ℝ) (1 / 4) then
    (exists_critX h.1 h.2).choose
  else 0

lemma critX_spec {a ρ : ℝ} (ha : a ∈ Ioo (5 / 4 : ℝ) (7 / 4)) (hρ : ρ ∈ Ioo (0 : ℝ) (1 / 4)) :
    critX a ρ ∈ Ioo a 2 ∧ critPsi a ρ (critX a ρ) = 0 := by
  have h : a ∈ Ioo (5 / 4 : ℝ) (7 / 4) ∧ ρ ∈ Ioo (0 : ℝ) (1 / 4) := ⟨ha, hρ⟩
  simp only [critX, dif_pos h]
  exact (exists_critX ha hρ).choose_spec

lemma critX_eq_of_zero {a ρ x : ℝ} (ha : a ∈ Ioo (5 / 4 : ℝ) (7 / 4))
    (hρ : ρ ∈ Ioo (0 : ℝ) (1 / 4)) (hx : x ∈ Ico 0 2) (h0 : critPsi a ρ x = 0) :
    x = critX a ρ := by
  rcases critX_spec ha hρ with ⟨hc, hc0⟩
  have hc' : critX a ρ ∈ Ico 0 2 := ⟨by linarith [ha.1, hc.1], hc.2⟩
  exact (critPsi_strictMono hρ.1).injOn hx hc' (h0.trans hc0.symm)

lemma critX_mono_a {a₁ a₂ ρ : ℝ} (ha₁ : a₁ ∈ Ioo (5 / 4 : ℝ) (7 / 4))
    (ha₂ : a₂ ∈ Ioo (5 / 4 : ℝ) (7 / 4)) (hρ : ρ ∈ Ioo (0 : ℝ) (1 / 4)) (hle : a₁ ≤ a₂) :
    critX a₁ ρ ≤ critX a₂ ρ := by
  rcases critX_spec ha₁ hρ with ⟨h₁, h₁0⟩
  rcases critX_spec ha₂ hρ with ⟨h₂, h₂0⟩
  by_contra hgt
  push Not at hgt
  have hlt := critPsi_strictMono (a := a₁) hρ.1 ⟨by linarith [ha₂.1, h₂.1], h₂.2⟩
    ⟨by linarith [ha₁.1, h₁.1], h₁.2⟩ hgt
  simp only [critPsi] at h₁0 h₂0 hlt
  linarith

lemma continuousOn_critX :
    ContinuousOn (fun p : ℝ × ℝ => critX p.1 p.2)
      (Ioo (5 / 4 : ℝ) (7 / 4) ×ˢ Ioo (0 : ℝ) (1 / 4)) := by
  rintro ⟨a, ρ⟩ ⟨ha, hρ⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  rcases critX_spec ha hρ with ⟨hx, hx0⟩
  let x₀ := critX a ρ
  have hx₀_eq : critX a ρ = x₀ := rfl
  let η : ℝ := min (δ / 2) (min (x₀ - 1) ((2 - x₀) / 2))
  have hη : 0 < η := lt_min (half_pos hδ) (lt_min (by linarith [ha.1, hx.1]) (by linarith [hx.2]))
  let xm := x₀ - η
  let xp := x₀ + η
  have hη1 : η ≤ x₀ - 1 :=
    (min_le_right (δ / 2) _).trans (min_le_left (x₀ - 1) ((2 - x₀) / 2))
  have hη2 : η ≤ (2 - x₀) / 2 :=
    (min_le_right (δ / 2) _).trans (min_le_right (x₀ - 1) ((2 - x₀) / 2))
  have hxm : xm ∈ Ico 0 2 := ⟨by simp only [xm]; linarith, by simp only [xm]; linarith [hx.2]⟩
  have hxp : xp ∈ Ico 0 2 := ⟨by simp only [xp]; linarith [hxm.1], by simp only [xp]; linarith⟩
  have hneg : critPsi a ρ xm < 0 := by
    rw [← hx0]; exact critPsi_strictMono hρ.1 hxm ⟨by linarith [ha.1, hx.1], hx.2⟩ (by linarith)
  have hpos : 0 < critPsi a ρ xp := by
    rw [← hx0]; exact critPsi_strictMono hρ.1 ⟨by linarith [ha.1, hx.1], hx.2⟩ hxp (by linarith)
  have hcm : Continuous (fun p : ℝ × ℝ => critPsi p.1 p.2 xm) := by
    simp only [critPsi]
    exact ((continuous_const.add ((continuous_snd.mul continuous_const).div_const _)).sub
      (continuous_const.mul continuous_fst))
  have hcp : Continuous (fun p : ℝ × ℝ => critPsi p.1 p.2 xp) := by
    simp only [critPsi]
    exact ((continuous_const.add ((continuous_snd.mul continuous_const).div_const _)).sub
      (continuous_const.mul continuous_fst))
  have hevm : ∀ᶠ p : ℝ × ℝ in nhds (a, ρ), critPsi p.1 p.2 xm < 0 :=
    hcm.continuousAt.eventually (gt_mem_nhds hneg)
  have hevp : ∀ᶠ p : ℝ × ℝ in nhds (a, ρ), 0 < critPsi p.1 p.2 xp :=
    hcp.continuousAt.eventually (lt_mem_nhds hpos)
  rcases Metric.eventually_nhds_iff.mp (hevm.and hevp) with ⟨r, hr, hrspec⟩
  refine ⟨r, hr, fun p hp hpr => ?_⟩
  rcases hrspec hpr with ⟨hpm, hpp⟩
  rcases critX_spec hp.1 hp.2 with ⟨hpx, hpx0⟩
  have hpx' : critX p.1 p.2 ∈ Ico 0 2 := ⟨by linarith [hp.1.1, hpx.1], hpx.2⟩
  have hgt : xm < critX p.1 p.2 := by
    by_contra hle; push Not at hle
    have : critPsi p.1 p.2 (critX p.1 p.2) ≤ critPsi p.1 p.2 xm :=
      (critPsi_strictMono hp.2.1).monotoneOn hpx' hxm hle
    linarith
  have hlt : critX p.1 p.2 < xp := by
    by_contra hge; push Not at hge
    have : critPsi p.1 p.2 xp ≤ critPsi p.1 p.2 (critX p.1 p.2) :=
      (critPsi_strictMono hp.2.1).monotoneOn hxp hpx' hge
    linarith
  rw [Real.dist_eq, abs_lt]
  have hηδ : η ≤ δ / 2 := min_le_left _ _
  constructor <;> linarith

lemma ellS_critX_lower {a ρ ε : ℝ} (ha : a ∈ Ioo (5 / 4 : ℝ) (7 / 4))
    (hρ : ρ ∈ Ioo (0 : ℝ) (1 / 4)) (hale : a ≤ 3 / 2) (hε : 0 < ε) (hρε : ε / 2 ≤ ρ) :
    (1 / 2 : ℝ) * ε ^ ((1 : ℝ) / 3) ≤ ellS (critX a ρ) := by
  rcases critX_spec ha hρ with ⟨hx, hx0⟩
  set x := critX a ρ
  have hx1 : 1 < x := by linarith [ha.1, hx.1]
  have hs_pos : 0 < ellS x := ellS_pos (by rw [abs_of_pos (by linarith)]; exact hx.2)
  have hssq : ellS x ^ 2 = 1 - x ^ 2 / 4 :=
    ellS_sq (by rw [abs_of_pos (by linarith)]; exact hx.2.le)
  have hrel : (4 * a - 3 * x) * ellS x = ρ * x := by
    have h2 : (2 * ellS x) ≠ 0 := (mul_pos zero_lt_two hs_pos).ne'
    have : critPsi a ρ x * (2 * ellS x) = 0 := by rw [hx0, zero_mul]
    simp only [critPsi] at this
    have hmul : (3 / 2 * x + ρ * x / (2 * ellS x) - 2 * a) * (2 * ellS x) =
        3 * x * ellS x + ρ * x - 4 * a * ellS x := by
      rw [sub_mul, add_mul, div_mul_cancel₀ _ h2]; ring
    linarith
  have hcube : ε / 8 ≤ ellS x ^ 3 := by
    have h1 : ε / 2 ≤ ρ * x := by nlinarith [hρ.1]
    have h2 : (4 * a - 3 * x) * ellS x ≤ 3 * (2 - x) * ellS x := by nlinarith [hs_pos]
    have h3 : (2 - x) * (2 + x) = 4 * ellS x ^ 2 := by linarith
    have h4 : 3 * (2 - x) ≤ 4 * ellS x ^ 2 := by nlinarith [sq_nonneg (ellS x)]
    have h5 : 3 * (2 - x) * ellS x ≤ 4 * ellS x ^ 3 := by nlinarith [hs_pos]
    linarith
  have hlhs_nn : 0 ≤ (1 / 2 : ℝ) * ε ^ ((1 : ℝ) / 3) := by positivity
  have hlhs_cube : ((1 / 2 : ℝ) * ε ^ ((1 : ℝ) / 3)) ^ 3 = ε / 8 := by
    rw [mul_pow, ← Real.rpow_natCast (ε ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hε.le]
    norm_num; ring
  by_contra hlt
  push Not at hlt
  have : ellS x ^ 3 < ((1 / 2 : ℝ) * ε ^ ((1 : ℝ) / 3)) ^ 3 :=
    pow_lt_pow_left₀ hlt hs_pos.le (by norm_num)
  linarith

lemma ellS_le_tangent {x t : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) (ht : |t| ≤ 2) :
    ellS t ≤ (4 - x * t) / (4 * ellS x) := by
  have hs_pos : 0 < ellS x := ellS_pos (by rw [abs_of_pos hx.1]; exact hx.2)
  have hssq : ellS x ^ 2 = 1 - x ^ 2 / 4 := ellS_sq (by rw [abs_of_pos hx.1]; exact hx.2.le)
  have hnum_pos : 0 < 4 - x * t := by
    rcases abs_le.mp ht with ⟨h1, h2⟩; nlinarith [hx.1, hx.2]
  have hge : ellS t ^ 2 ≤ ((4 - x * t) / (4 * ellS x)) ^ 2 := by
    rw [ellS_sq ht, div_pow, le_div_iff₀ (pow_pos (mul_pos (by norm_num) hs_pos) 2)]
    have hmul : (1 - t ^ 2 / 4) * (4 * ellS x) ^ 2 =
        (4 - x * t) ^ 2 - 4 * (t - x) ^ 2 := by
      rw [mul_pow, hssq]; ring
    nlinarith [sq_nonneg (t - x)]
  by_contra hlt; push Not at hlt
  exact not_lt_of_ge hge
    (pow_lt_pow_left₀ hlt (div_pos hnum_pos (by positivity)).le (by norm_num))

lemma closest_of_crit {x a ρ c₁ c₂ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) (hρ : 0 < ρ)
    (hc : c₁ ^ 2 + c₂ ^ 2 = 1) (hcrit : 3 / 2 * x + ρ * x / (2 * ellS x) = 2 * a) :
    let z := e3 a (ρ * c₁) (ρ * c₂)
    let q := e3 x (ellS x * c₁) (ellS x * c₂)
    q ∈ ellipsoid ∧ ∀ y ∈ ellipsoid, dist z q ≤ dist z y := by
  intro z q
  have hs_pos : 0 < ellS x := ellS_pos (by rw [abs_of_pos hx.1]; exact hx.2)
  have hssq : ellS x ^ 2 = 1 - x ^ 2 / 4 := ellS_sq (by rw [abs_of_pos hx.1]; exact hx.2.le)
  have hqS : q ∈ ellipsoid := by
    rw [mem_ellipsoid_iff]
    change x ^ 2 / 4 + (ellS x * c₁) ^ 2 + (ellS x * c₂) ^ 2 = 1
    calc x ^ 2 / 4 + (ellS x * c₁) ^ 2 + (ellS x * c₂) ^ 2
        = x ^ 2 / 4 + ellS x ^ 2 * (c₁ ^ 2 + c₂ ^ 2) := by ring
      _ = 1 := by rw [hc, mul_one, hssq]; ring
  refine ⟨hqS, fun y hy => ?_⟩
  have hy' := (mem_ellipsoid_iff y).mp hy
  have hy_abs : |y 0| ≤ 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)],
      by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]⟩
  have hys_sq : ellS (y 0) ^ 2 = y 1 ^ 2 + y 2 ^ 2 := by rw [ellS_sq hy_abs]; linarith
  have hcs : y 1 * c₁ + y 2 * c₂ ≤ ellS (y 0) := by
    have hsq : (y 1 * c₁ + y 2 * c₂) ^ 2 ≤ ellS (y 0) ^ 2 := by
      rw [hys_sq]
      have : (y 1 ^ 2 + y 2 ^ 2) * (c₁ ^ 2 + c₂ ^ 2) - (y 1 * c₁ + y 2 * c₂) ^ 2 =
          (y 1 * c₂ - y 2 * c₁) ^ 2 := by ring
      nlinarith [sq_nonneg (y 1 * c₂ - y 2 * c₁)]
    by_cases hnn : 0 ≤ y 1 * c₁ + y 2 * c₂
    · nlinarith [show 0 ≤ ellS (y 0) from Real.sqrt_nonneg _]
    · linarith [show 0 ≤ ellS (y 0) from Real.sqrt_nonneg _]
  have hdq : dist z q ^ 2 =
      3 / 4 * x ^ 2 - 2 * a * x - 2 * ρ * ellS x + a ^ 2 + 1 + ρ ^ 2 := by
    rw [dist_sq_eq]
    change (a - x) ^ 2 + (ρ * c₁ - ellS x * c₁) ^ 2 + (ρ * c₂ - ellS x * c₂) ^ 2 = _
    calc (a - x) ^ 2 + (ρ * c₁ - ellS x * c₁) ^ 2 + (ρ * c₂ - ellS x * c₂) ^ 2
        = (a - x) ^ 2 + (ρ - ellS x) ^ 2 * (c₁ ^ 2 + c₂ ^ 2) := by ring
      _ = (a - x) ^ 2 + (ρ - ellS x) ^ 2 := by rw [hc, mul_one]
      _ = _ := by nlinarith [hssq]
  have hdy : 3 / 4 * y 0 ^ 2 - 2 * a * y 0 - 2 * ρ * ellS (y 0) + a ^ 2 + 1 + ρ ^ 2 ≤
      dist z y ^ 2 := by
    rw [dist_sq_eq]
    change _ ≤ (a - y 0) ^ 2 + (ρ * c₁ - y 1) ^ 2 + (ρ * c₂ - y 2) ^ 2
    have hexp : (a - y 0) ^ 2 + (ρ * c₁ - y 1) ^ 2 + (ρ * c₂ - y 2) ^ 2 =
        3 / 4 * y 0 ^ 2 - 2 * a * y 0 - 2 * ρ * (y 1 * c₁ + y 2 * c₂) + a ^ 2 + 1 + ρ ^ 2 := by
      have : ρ ^ 2 * (c₁ ^ 2 + c₂ ^ 2) = ρ ^ 2 := by rw [hc, mul_one]
      linarith
    rw [hexp]; nlinarith
  have hconc : ellS (y 0) ≤ (4 - x * y 0) / (4 * ellS x) := ellS_le_tangent hx hy_abs
  have hsub : ellS x - x * (y 0 - x) / (4 * ellS x) = (4 - x * y 0) / (4 * ellS x) := by
    have hne : (4 * ellS x) ≠ 0 := by positivity
    field_simp [hne]; nlinarith [hssq]
  have hg : dist z q ^ 2 ≤ dist z y ^ 2 := by
    have hgd : (3 / 4 * y 0 ^ 2 - 2 * a * y 0 - 2 * ρ * ellS (y 0)) -
        (3 / 4 * x ^ 2 - 2 * a * x - 2 * ρ * ellS x) =
        3 / 4 * (y 0 - x) ^ 2 +
          2 * ρ * ((4 - x * y 0) / (4 * ellS x) - ellS (y 0)) := by
      have h2s : (2 * ellS x) ≠ 0 := (mul_pos zero_lt_two hs_pos).ne'
      have h4s : (4 * ellS x) ≠ 0 := by positivity
      have ha_eq : 2 * a * (y 0 - x) =
          3 / 2 * x * (y 0 - x) + 2 * ρ * (x * (y 0 - x) / (4 * ellS x)) := by
        rw [← hcrit, add_mul]; congr 1
        apply mul_right_cancel₀ h4s
        calc ρ * x / (2 * ellS x) * (y 0 - x) * (4 * ellS x)
            = ρ * x / (2 * ellS x) * (2 * ellS x) * (2 * (y 0 - x)) := by ring
          _ = 2 * ρ * (x * (y 0 - x)) := by rw [div_mul_cancel₀ _ h2s]; ring
          _ = 2 * ρ * (x * (y 0 - x) / (4 * ellS x) * (4 * ellS x)) := by
              rw [div_mul_cancel₀ _ h4s]
          _ = 2 * ρ * (x * (y 0 - x) / (4 * ellS x)) * (4 * ellS x) := by ring
      rw [← hsub]; linarith
    have : 0 ≤ 3 / 4 * (y 0 - x) ^ 2 +
        2 * ρ * ((4 - x * y 0) / (4 * ellS x) - ellS (y 0)) :=
      add_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr hconc))
    linarith
  by_contra hlt; push Not at hlt
  exact not_lt_of_ge hg (pow_lt_pow_left₀ hlt dist_nonneg (by norm_num))

lemma distToSurface_eq_of_closest {S : Set E3} {z q : E3} (hq : q ∈ S)
    (hmin : ∀ y ∈ S, dist z q ≤ dist z y) : distToSurface S z = dist z q :=
  le_antisymm (Metric.infDist_le_dist_of_mem hq)
    ((Metric.le_infDist ⟨q, hq⟩).mpr hmin)

/-! ### Direct gradient formula for `distToSurface ellipsoid` off the `x`-axis -/

lemma hasGradientAt_dist_point (q w : E3) (hne : w ≠ q) :
    HasGradientAt (fun y : E3 => dist y q) ((dist w q)⁻¹ • (w - q)) w := by
  set d := dist w q
  have hd : 0 < d := dist_pos.mpr hne
  set ν : E3 := d⁻¹ • (w - q)
  have hν_norm : ‖ν‖ = 1 := by
    simp only [ν, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), ← dist_eq_norm]
    exact inv_mul_cancel₀ hd.ne'
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds w (lt_min (half_pos hd) (mul_pos hc hd))] with y hy
  have hyw : ‖y - w‖ < min (d / 2) (c * d) := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have hyw1 : ‖y - w‖ < d / 2 := hyw.trans_le (min_le_left _ _)
  have hyw2 : ‖y - w‖ ≤ c * d := (hyw.trans_le (min_le_right _ _)).le
  have hcs : |inner ℝ ν (y - w)| ≤ ‖y - w‖ := by
    calc |inner ℝ ν (y - w)| ≤ ‖ν‖ * ‖y - w‖ := abs_real_inner_le_norm ν (y - w)
      _ = ‖y - w‖ := by rw [hν_norm, one_mul]
  have hsum_ge : d ≤ dist y q + (d + inner ℝ ν (y - w)) := by
    have h1 : 0 ≤ dist y q := dist_nonneg
    have h2 : -(d / 2) ≤ inner ℝ ν (y - w) := by linarith [(abs_le.mp hcs).1]
    have h3 : d / 2 ≤ dist y q := by
      have htr := dist_triangle_left w q y
      have hwy : dist y w = ‖y - w‖ := dist_eq_norm y w
      linarith
    linarith
  have hnum : dist y q ^ 2 - (d + inner ℝ ν (y - w)) ^ 2 =
      ‖y - w‖ ^ 2 - inner ℝ ν (y - w) ^ 2 := by
    have hexp : dist y q ^ 2 = d ^ 2 + 2 * inner ℝ (w - q) (y - w) + ‖y - w‖ ^ 2 := by
      have hsub : y - q = (w - q) + (y - w) := by abel
      rw [dist_eq_norm, hsub, norm_add_sq_real, ← dist_eq_norm]
    have hdin : d * inner ℝ ν (y - w) = inner ℝ (w - q) (y - w) := by
      simp only [ν, inner_smul_left, conj_trivial]
      rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
    calc dist y q ^ 2 - (d + inner ℝ ν (y - w)) ^ 2
        = dist y q ^ 2 - (d ^ 2 + 2 * (d * inner ℝ ν (y - w)) + inner ℝ ν (y - w) ^ 2) := by ring
      _ = ‖y - w‖ ^ 2 - inner ℝ ν (y - w) ^ 2 := by rw [hexp, hdin]; ring
  have hrem : dist y q - d - inner ℝ ν (y - w) =
      (‖y - w‖ ^ 2 - inner ℝ ν (y - w) ^ 2) / (dist y q + (d + inner ℝ ν (y - w))) := by
    have hden_pos : 0 < dist y q + (d + inner ℝ ν (y - w)) := by linarith
    rw [eq_div_iff hden_pos.ne', ← hnum]; ring
  have hnn : 0 ≤ ‖y - w‖ ^ 2 - inner ℝ ν (y - w) ^ 2 := by
    have : inner ℝ ν (y - w) ^ 2 ≤ ‖y - w‖ ^ 2 := by
      rw [← sq_abs (inner ℝ ν (y - w))]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    linarith
  have hden_pos : 0 < dist y q + (d + inner ℝ ν (y - w)) := by linarith
  rw [Real.norm_eq_abs, show dist y q - dist w q - inner ℝ ν (y - w) =
      dist y q - d - inner ℝ ν (y - w) from rfl, hrem,
    abs_of_nonneg (div_nonneg hnn hden_pos.le), div_le_iff₀ hden_pos]
  calc ‖y - w‖ ^ 2 - inner ℝ ν (y - w) ^ 2
      ≤ ‖y - w‖ ^ 2 := by linarith [sq_nonneg (inner ℝ ν (y - w))]
    _ = ‖y - w‖ * ‖y - w‖ := sq _
    _ ≤ (c * d) * ‖y - w‖ := mul_le_mul_of_nonneg_right hyw2 (norm_nonneg _)
    _ = c * ‖y - w‖ * d := by ring
    _ ≤ c * ‖y - w‖ * (dist y q + (d + inner ℝ ν (y - w))) :=
        mul_le_mul_of_nonneg_left hsum_ge (by positivity)

lemma hasGradientAt_of_sandwich {lo f hi : E3 → ℝ} {g w : E3}
    (hle : ∀ y, lo y ≤ f y ∧ f y ≤ hi y) (heq : lo w = hi w)
    (hlo : HasGradientAt lo g w) (hhi : HasGradientAt hi g w) :
    HasGradientAt f g w := by
  have hfw : f w = lo w := le_antisymm ((hle w).2.trans_eq heq.symm) (hle w).1
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have elo := (hasGradientAt_iff_isLittleO.mp hlo).bound hc
  have ehi := (hasGradientAt_iff_isLittleO.mp hhi).bound hc
  filter_upwards [elo, ehi] with y hylo hyhi
  rw [Real.norm_eq_abs] at hylo hyhi ⊢
  rw [abs_le]
  constructor
  · have := (abs_le.mp hylo).1
    linarith [(hle y).1, hfw]
  · have := (abs_le.mp hyhi).2
    linarith [(hle y).2, hfw, heq]

noncomputable def rhoU (u : E3) : ℝ :=
  Real.sqrt (u 1 ^ 2 + u 2 ^ 2)

lemma gradient_inner_normal_ellipsoid {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 4))
    {u : E3} (hu : u ∈ Metric.sphere (0 : E3) 1) (hρu : 0 < rhoU u) :
    let x := critX (3 / 2 + ε * u 0) (ε * rhoU u)
    inner ℝ (gradient (distToSurface ellipsoid) (focalPt + ε • u))
      (sphereOutwardNormal focalPt ε (focalPt + ε • u)) =
      (-x * u 0 - 4 * ellS x * rhoU u) / Real.sqrt (16 - 3 * x ^ 2) := by
  have hunorm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have husq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have := norm_sq_eq u; rw [hunorm, one_pow] at this; exact this.symm
  have hu0_abs : |u 0| ≤ 1 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)],
      by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]⟩
  have hρu_le : rhoU u ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u 0)])
  set a := 3 / 2 + ε * u 0
  set ρ := ε * rhoU u
  have ha : a ∈ Ioo (5 / 4 : ℝ) (7 / 4) := by
    rcases abs_le.mp hu0_abs with ⟨h1, h2⟩
    exact ⟨by simp only [a]; nlinarith [hε.1, hε.2], by simp only [a]; nlinarith [hε.1, hε.2]⟩
  have hρ : ρ ∈ Ioo (0 : ℝ) (1 / 4) :=
    ⟨mul_pos hε.1 hρu, by simp only [ρ]; nlinarith [hε.1, hε.2, hρu, hρu_le]⟩
  rcases critX_spec ha hρ with ⟨hx, hx0⟩
  set x := critX a ρ
  set s := ellS x
  have hx_pos : 0 < x := by linarith [ha.1, hx.1]
  have hs_pos : 0 < s := ellS_pos (by rw [abs_of_pos hx_pos]; exact hx.2)
  have hssq : s ^ 2 = 1 - x ^ 2 / 4 := ellS_sq (by rw [abs_of_pos hx_pos]; exact hx.2.le)
  have hcrit : 3 / 2 * x + ρ * x / (2 * s) = 2 * a := by
    have h0 : 3 / 2 * x + ρ * x / (2 * s) - 2 * a = 0 := hx0
    linarith
  have hax : a - x = (ρ / s - 1) * (x / 4) := by
    have hsne : s ≠ 0 := hs_pos.ne'
    have h2 : 3 * x * s + ρ * x = 4 * a * s := by
      have : (3 / 2 * x + ρ * x / (2 * s)) * (2 * s) = 2 * a * (2 * s) :=
        congr_arg (· * (2 * s)) hcrit
      rw [add_mul, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hsne)] at this
      linarith
    field_simp [hsne]; linarith
  have hρ_lt_s : ρ < s := by
    have : (ρ / s - 1) * (x / 4) < 0 := by rw [← hax]; linarith [hx.1]
    have hlt : ρ / s < 1 := by nlinarith
    rwa [div_lt_one hs_pos] at hlt
  let c₁ := u 1 / rhoU u
  let c₂ := u 2 / rhoU u
  have hc : c₁ ^ 2 + c₂ ^ 2 = 1 := by
    simp only [c₁, c₂, div_pow, ← add_div]
    rw [div_eq_one_iff_eq (pow_pos hρu 2).ne']
    exact (Real.sq_sqrt (by positivity)).symm
  set w := focalPt + ε • u
  have hw : w = e3 a (ρ * c₁) (ρ * c₂) := by
    refine e3_ext rfl ?_ ?_
    · change 0 + ε * u 1 = ε * rhoU u * (u 1 / rhoU u)
      rw [zero_add, mul_assoc, mul_div_cancel₀ _ hρu.ne']
    · change 0 + ε * u 2 = ε * rhoU u * (u 2 / rhoU u)
      rw [zero_add, mul_assoc, mul_div_cancel₀ _ hρu.ne']
  let q := e3 x (s * c₁) (s * c₂)
  have hcl_w := closest_of_crit ⟨hx_pos, hx.2⟩ hρ.1 hc hcrit
  rw [← hw] at hcl_w
  let a_z := a - ρ * x / (8 * s)
  let ρ_z := ρ / 2
  have hcrit_z : 3 / 2 * x + ρ_z * x / (2 * s) = 2 * a_z := by
    have hhalf : ρ_z * x / (2 * s) = (ρ * x / (2 * s)) / 2 := by
      simp only [ρ_z, div_eq_mul_inv]; ring
    have hquarter : 2 * (ρ * x / (8 * s)) = (ρ * x / (2 * s)) / 2 := by
      simp only [div_eq_mul_inv]; ring
    simp only [a_z]; linarith
  let z := e3 a_z (ρ_z * c₁) (ρ_z * c₂)
  have hcl_z := closest_of_crit ⟨hx_pos, hx.2⟩ (half_pos hρ.1) hc hcrit_z
  set D := Real.sqrt (16 - 3 * x ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by nlinarith [hx_pos, hx.2])
  have hD_sq : D ^ 2 = 16 - 3 * x ^ 2 := Real.sq_sqrt (by nlinarith [hx_pos, hx.2])
  let ν : E3 := e3 (-x / D) (-4 * s * c₁ / D) (-4 * s * c₂ / D)
  have hvec : ∀ (t : ℝ) (y : E3),
      y 0 - q 0 = -t * (x / 4) →
      y 1 - q 1 = -t * (s * c₁) →
      y 2 - q 2 = -t * (s * c₂) →
      y - q = (t * D / 4) • ν := by
    intro t y h0 h1 h2
    have hDne : D ≠ 0 := hD_pos.ne'
    refine e3_ext ?_ ?_ ?_
    · change y 0 - q 0 = t * D / 4 * (-x / D)
      rw [h0, div_eq_mul_inv (t * D), div_eq_mul_inv (-x)]
      calc -t * (x / 4) = -(t * x / 4) * (D * D⁻¹) := by rw [mul_inv_cancel₀ hDne]; ring
        _ = t * D * 4⁻¹ * (-x * D⁻¹) := by ring
    · change y 1 - q 1 = t * D / 4 * (-4 * s * c₁ / D)
      rw [h1, div_eq_mul_inv (t * D), div_eq_mul_inv (-4 * s * c₁)]
      calc -t * (s * c₁) = -(t * s * c₁) * (D * D⁻¹) := by rw [mul_inv_cancel₀ hDne]; ring
        _ = t * D * 4⁻¹ * (-4 * s * c₁ * D⁻¹) := by ring
    · change y 2 - q 2 = t * D / 4 * (-4 * s * c₂ / D)
      rw [h2, div_eq_mul_inv (t * D), div_eq_mul_inv (-4 * s * c₂)]
      calc -t * (s * c₂) = -(t * s * c₂) * (D * D⁻¹) := by rw [mul_inv_cancel₀ hDne]; ring
        _ = t * D * 4⁻¹ * (-4 * s * c₂ * D⁻¹) := by ring
  have hν_norm : ‖ν‖ = 1 := by
    have hsq : ‖ν‖ ^ 2 = 1 := by
      rw [norm_sq_eq]
      change (-x / D) ^ 2 + (-4 * s * c₁ / D) ^ 2 + (-4 * s * c₂ / D) ^ 2 = 1
      have hDne : D ^ 2 ≠ 0 := (pow_pos hD_pos 2).ne'
      have hnum : x ^ 2 + 16 * s ^ 2 * (c₁ ^ 2 + c₂ ^ 2) = D ^ 2 := by
        rw [hc, mul_one, hssq, hD_sq]; ring
      field_simp [hDne]; linarith
    nlinarith [norm_nonneg ν]
  let tw := 1 - ρ / s
  have htw_pos : 0 < tw := sub_pos.mpr ((div_lt_one hs_pos).mpr hρ_lt_s)
  have hwq : w - q = (tw * D / 4) • ν := by
    refine hvec tw w ?_ ?_ ?_
    · rw [hw]; change a - x = -tw * (x / 4); rw [hax]; simp only [tw]; ring
    · rw [hw]; change ρ * c₁ - s * c₁ = -tw * (s * c₁)
      simp only [tw]; field_simp [hs_pos.ne']; ring
    · rw [hw]; change ρ * c₂ - s * c₂ = -tw * (s * c₂)
      simp only [tw]; field_simp [hs_pos.ne']; ring
  let tz := 1 - ρ / (2 * s)
  have htz_gt : tw < tz := by
    simp only [tw, tz]
    have : ρ / (2 * s) < ρ / s := by
      rw [div_lt_div_iff₀ (by positivity) hs_pos]; nlinarith [hρ.1, hs_pos]
    linarith
  have hzq : z - q = (tz * D / 4) • ν := by
    refine hvec tz z ?_ ?_ ?_
    · change a_z - x = -tz * (x / 4)
      simp only [a_z, tz]; have : a - x = (ρ / s - 1) * (x / 4) := hax
      field_simp [hs_pos.ne'] at this ⊢; linarith
    · change ρ_z * c₁ - s * c₁ = -tz * (s * c₁)
      simp only [ρ_z, tz]; field_simp [hs_pos.ne']; ring
    · change ρ_z * c₂ - s * c₂ = -tz * (s * c₂)
      simp only [ρ_z, tz]; field_simp [hs_pos.ne']; ring
  have hdwq : dist w q = tw * D / 4 := by
    rw [dist_eq_norm, hwq, norm_smul, hν_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hdzq : dist z q = tz * D / 4 := by
    have htzp : 0 < tz * D / 4 := mul_pos (mul_pos (htw_pos.trans htz_gt) hD_pos) (by norm_num)
    rw [dist_eq_norm, hzq, norm_smul, hν_norm, mul_one, Real.norm_eq_abs, abs_of_pos htzp]
  have hwz : w - z = (-((tz - tw) * D / 4)) • ν := by
    calc w - z = (w - q) - (z - q) := by abel
      _ = (tw * D / 4 - tz * D / 4) • ν := by rw [hwq, hzq, sub_smul]
      _ = (-((tz - tw) * D / 4)) • ν := by congr 1; ring
  have hdwz : dist w z = (tz - tw) * D / 4 := by
    have hpos : 0 < (tz - tw) * D / 4 :=
    mul_pos (mul_pos (sub_pos.mpr htz_gt) hD_pos) (by norm_num)
    rw [dist_eq_norm, hwz, norm_smul, hν_norm, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_pos hpos]
  have hhi : HasGradientAt (fun y : E3 => dist y q) ν w := by
    have hne : w ≠ q := dist_pos.mp (by rw [hdwq]; positivity)
    have h := hasGradientAt_dist_point q w hne
    have hsc : (dist w q)⁻¹ • (w - q) = ν := by
      rw [hwq, hdwq, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rwa [hsc] at h
  have hlo : HasGradientAt (fun y : E3 => dist z q - dist y z) ν w := by
    have hpos : 0 < (tz - tw) * D / 4 :=
    mul_pos (mul_pos (sub_pos.mpr htz_gt) hD_pos) (by norm_num)
    have hne : w ≠ z := dist_pos.mp (by rw [hdwz]; exact hpos)
    have hsub_g : HasGradientAt (fun y : E3 => -dist y z) (-((dist w z)⁻¹ • (w - z))) w := by
      rw [hasGradientAt_iff_hasFDerivAt, map_neg]
      exact (hasGradientAt_dist_point z w hne).hasFDerivAt.neg
    have h : HasGradientAt (fun y : E3 => dist z q - dist y z) (-((dist w z)⁻¹ • (w - z))) w := by
      rw [hasGradientAt_iff_isLittleO] at hsub_g ⊢
      have heq_fn : (fun y : E3 => dist z q - dist y z - (dist z q - dist w z) -
          inner ℝ (-((dist w z)⁻¹ • (w - z))) (y - w)) =
          (fun y : E3 => -dist y z - -dist w z -
          inner ℝ (-((dist w z)⁻¹ • (w - z))) (y - w)) := funext fun _ => by ring
      rwa [heq_fn]
    have hsc : -((dist w z)⁻¹ • (w - z)) = ν := by
      rw [hwz, hdwz, smul_smul]
      have hmul : ((tz - tw) * D / 4)⁻¹ * -((tz - tw) * D / 4) = -1 := by
        rw [mul_neg, inv_mul_cancel₀ hpos.ne']
      rw [hmul, neg_one_smul, neg_neg]
    rwa [hsc] at h
  have hsand : ∀ y : E3, dist z q - dist y z ≤ distToSurface ellipsoid y ∧
      distToSurface ellipsoid y ≤ dist y q := fun y => by
    refine ⟨?_, Metric.infDist_le_dist_of_mem hcl_w.1⟩
    rw [distToSurface, Metric.le_infDist ⟨q, hcl_w.1⟩]
    intro r hr
    have h1 : dist z q ≤ dist z r := hcl_z.2 r hr
    have h2 : dist z r ≤ dist z y + dist y r := dist_triangle z y r
    rw [dist_comm y z]; linarith
  have heq : dist z q - dist w z = dist w q := by rw [hdzq, hdwz, hdwq]; ring
  have hgrad : gradient (distToSurface ellipsoid) w = ν :=
    (hasGradientAt_of_sandwich hsand heq hlo hhi).gradient
  have hnorm_u : sphereOutwardNormal focalPt ε w = u := by
    simp only [sphereOutwardNormal, w, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hε.1.ne', one_smul]
  rw [hgrad, hnorm_u, inner_eq]
  change -x / D * u 0 + -4 * s * c₁ / D * u 1 + -4 * s * c₂ / D * u 2 =
    (-x * u 0 - 4 * s * rhoU u) / D
  have hsum : c₁ * u 1 + c₂ * u 2 = rhoU u := by
    simp only [c₁, c₂]
    have : u 1 / rhoU u * u 1 + u 2 / rhoU u * u 2 = (u 1 ^ 2 + u 2 ^ 2) / rhoU u := by ring
    rw [this, div_eq_iff hρu.ne', ← sq]
    exact (Real.sq_sqrt (by positivity)).symm
  calc -x / D * u 0 + -4 * s * c₁ / D * u 1 + -4 * s * c₂ / D * u 2
      = (-x * u 0 - 4 * s * (c₁ * u 1 + c₂ * u 2)) / D := by ring
    _ = (-x * u 0 - 4 * s * rhoU u) / D := by rw [hsum]

/-! ### Surface-area measure `μH[2]` bounds on the unit sphere in `E3` -/

noncomputable abbrev mu2 : Measure E3 := Measure.hausdorffMeasure 2

noncomputable def reflectX : E3 ≃ᵢ E3 where
  toFun u := e3 (-u 0) (u 1) (u 2)
  invFun u := e3 (-u 0) (u 1) (u 2)
  left_inv u := e3_ext (neg_neg _) rfl rfl
  right_inv u := e3_ext (neg_neg _) rfl rfl
  isometry_toFun := isometry_iff_dist_eq.mpr fun u v => by
    have hsq : dist (e3 (-u 0) (u 1) (u 2)) (e3 (-v 0) (v 1) (v 2)) ^ 2 = dist u v ^ 2 := by
      rw [dist_sq_eq, dist_sq_eq]
      change (-u 0 - -v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 = _; ring
    nlinarith [dist_nonneg (x := e3 (-u 0) (u 1) (u 2)) (y := e3 (-v 0) (v 1) (v 2)),
      dist_nonneg (x := u) (y := v)]

lemma setIntegral_sphere_reflectX (g : E3 → ℝ) :
    ∫ u in Metric.sphere (0 : E3) 1, g (reflectX u) ∂mu2 =
      ∫ u in Metric.sphere (0 : E3) 1, g u ∂mu2 := by
  have hmp : MeasurePreserving reflectX mu2 mu2 :=
    ⟨reflectX.continuous.measurable, Measure.ext fun s _ => by
      rw [Measure.map_apply reflectX.continuous.measurable ‹_›,
        reflectX.hausdorffMeasure_preimage]⟩
  have hpre : reflectX ⁻¹' Metric.sphere (0 : E3) 1 = Metric.sphere (0 : E3) 1 := by
    ext u
    simp only [mem_preimage, mem_sphere_zero_iff_norm]
    have : ‖reflectX u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_eq, norm_sq_eq]
      change (-u 0) ^ 2 + u 1 ^ 2 + u 2 ^ 2 = _; ring
    exact ⟨fun h => by nlinarith [norm_nonneg u],
      fun h => by nlinarith [norm_nonneg (reflectX u)]⟩
  have hemb : MeasurableEmbedding reflectX :=
    reflectX.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have h :=
    MeasurableEmbedding.setIntegral_map (μ := mu2) (s := Metric.sphere (0 : E3) 1) hemb g
  rw [hmp.map_eq, hpre] at h
  exact h.symm

noncomputable def transIso (p : E3) : E3 ≃ᵢ E3 where
  toFun y := p + y
  invFun y := -p + y
  left_inv := neg_add_cancel_left p
  right_inv := add_neg_cancel_left p
  isometry_toFun := isometry_iff_dist_eq.mpr fun a b => by simp [dist_eq_norm]

lemma setIntegral_sphere_rescale (p : E3) {ε : ℝ} (hε : 0 < ε) (g : E3 → ℝ) :
    ∫ x in Metric.sphere p ε, g x ∂mu2 =
      ε ^ 2 * ∫ u in Metric.sphere (0 : E3) 1, g (p + ε • u) ∂mu2 := by
  let tr : E3 ≃ᵢ E3 := transIso p
  have hmp_tr : MeasurePreserving tr mu2 mu2 :=
    ⟨tr.continuous.measurable, Measure.ext fun s hs => by
      rw [Measure.map_apply tr.continuous.measurable hs, tr.hausdorffMeasure_preimage]⟩
  have htr_pre : tr ⁻¹' Metric.sphere p ε = Metric.sphere (0 : E3) ε := by
    ext y; change dist (p + y) p = ε ↔ dist y 0 = ε
    simp only [dist_eq_norm, add_sub_cancel_left, sub_zero]
  have h1 : ∫ x in Metric.sphere p ε, g x ∂mu2 =
      ∫ y in Metric.sphere (0 : E3) ε, g (p + y) ∂mu2 := by
    have hemb : MeasurableEmbedding tr := tr.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have h := MeasurableEmbedding.setIntegral_map (μ := mu2) (s := Metric.sphere p ε) hemb g
    rw [hmp_tr.map_eq, htr_pre] at h
    exact h
  let sc : E3 ≃ₜ E3 :=
    { toFun u := ε • u
      invFun y := ε⁻¹ • y
      left_inv u := by dsimp only; rw [smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
      right_inv y := by dsimp only; rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
      continuous_toFun := continuous_id.const_smul ε
      continuous_invFun := continuous_id.const_smul ε⁻¹ }
  have hmap_sc : Measure.map sc mu2 = (‖ε⁻¹‖₊ ^ (2 : ℝ)) • mu2 := by
    ext s hs
    rw [Measure.map_apply sc.continuous.measurable hs, Measure.smul_apply]
    have hpre : sc ⁻¹' s = (fun y : E3 => ε⁻¹ • y) '' s := by
      ext u; change ε • u ∈ s ↔ ∃ y ∈ s, ε⁻¹ • y = u
      exact ⟨fun hu => ⟨ε • u, hu, by rw [smul_smul, inv_mul_cancel₀ hε.ne', one_smul]⟩,
        by rintro ⟨y, hy, rfl⟩; rwa [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]⟩
    have hsmul_le : ∀ (r : ℝ) (t : Set E3),
        mu2 ((fun y : E3 => r • y) '' t) ≤ (‖r‖₊ ^ (2 : ℝ)) • mu2 t := fun r t => by
      have hlip : LipschitzWith ‖r‖₊ (fun y : E3 => r • y) :=
        LipschitzWith.of_dist_le_mul fun a b => by
          rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnnorm]
      rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_rpow_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 2)]
      exact hlip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) t
    rw [hpre]
    refine le_antisymm (hsmul_le ε⁻¹ s) ?_
    have himg2 : (fun y : E3 => ε • y) '' ((fun y : E3 => ε⁻¹ • y) '' s) = s := by
      ext y; simp only [mem_image]
      exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
                rwa [smul_smul, mul_inv_cancel₀ hε.ne', one_smul],
        fun hy => ⟨ε⁻¹ • y, ⟨y, hy, rfl⟩, by rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]⟩⟩
    have hback := hsmul_le ε ((fun y : E3 => ε⁻¹ • y) '' s)
    rw [himg2] at hback
    have hmul1 : (‖ε⁻¹‖₊ ^ (2 : ℝ)) * (‖ε‖₊ ^ (2 : ℝ)) = 1 := by
      rw [← NNReal.mul_rpow, nnnorm_inv, inv_mul_cancel₀ (nnnorm_ne_zero_iff.mpr hε.ne'),
        NNReal.one_rpow]
    calc (‖ε⁻¹‖₊ ^ (2 : ℝ)) • mu2 s
        ≤ (‖ε⁻¹‖₊ ^ (2 : ℝ)) • ((‖ε‖₊ ^ (2 : ℝ)) • mu2 ((fun y : E3 => ε⁻¹ • y) '' s)) :=
          by rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
             exact mul_le_mul_right hback _
      _ = mu2 ((fun y : E3 => ε⁻¹ • y) '' s) := by rw [smul_smul, hmul1, one_smul]
  have hsc_pre : sc ⁻¹' Metric.sphere (0 : E3) ε = Metric.sphere (0 : E3) 1 := by
    ext u; change dist (ε • u) 0 = ε ↔ dist u 0 = 1
    simp only [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact ⟨fun h => mul_left_cancel₀ hε.ne' (h.trans (mul_one ε).symm),
      fun h => by rw [h, mul_one]⟩
  have hemb_sc : MeasurableEmbedding sc := sc.toMeasurableEquiv.measurableEmbedding
  have h2 := MeasurableEmbedding.setIntegral_map (μ := mu2) (s := Metric.sphere (0 : E3) ε)
    hemb_sc (fun y => g (p + y))
  have hcoeff : ((‖ε⁻¹‖₊ ^ (2 : ℝ) : NNReal) : ℝ) = (ε ^ 2)⁻¹ := by
    rw [NNReal.coe_rpow, Real.rpow_two, coe_nnnorm, Real.norm_eq_abs, abs_inv,
      abs_of_pos hε, inv_pow]
  rw [hmap_sc, Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def,
    smul_eq_mul, hcoeff, hsc_pre] at h2
  have h2' : (ε ^ 2)⁻¹ * ∫ y in Metric.sphere (0 : E3) ε, g (p + y) ∂mu2 =
      ∫ u in Metric.sphere (0 : E3) 1, g (p + ε • u) ∂mu2 := h2
  rw [h1, ← h2', ← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hε).ne', one_mul]

noncomputable def poles : Set E3 := {e3 1 0 0, e3 (-1) 0 0}

lemma mu2_pi2_eq_volume : (Measure.hausdorffMeasure 2 : Measure (Fin 2 → ℝ)) = volume := by
  have h := MeasureTheory.hausdorffMeasure_pi_real (ι := Fin 2)
  have hc : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  rwa [hc] at h

lemma mu2_poles : mu2 poles = 0 := by
  have hs : ∀ a : E3, mu2 {a} = 0 := fun a => by
    let c : (Fin 2 → ℝ) → E3 := fun _ => a
    have hlip : LipschitzWith 1 c := (LipschitzWith.const a).weaken zero_le_one
    have himg : c '' ({0} : Set (Fin 2 → ℝ)) = {a} := by ext x; simp [c]
    have hle := hlip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) ({0} : Set (Fin 2 → ℝ))
    have hvol0 : (volume : Measure (Fin 2 → ℝ)) {0} = 0 := by
      have hpi0 : ({0} : Set (Fin 2 → ℝ)) = Set.univ.pi fun _ : Fin 2 => ({0} : Set ℝ) := by
        ext v; simp [funext_iff]
      have hvp : (volume : Measure (Fin 2 → ℝ)) = Measure.pi fun _ : Fin 2 => volume := rfl
      rw [hpi0, hvp, Measure.pi_pi]; simp
    rw [himg, mu2_pi2_eq_volume, hvol0, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  rw [poles, Set.insert_eq, measure_union_null (hs _) (hs _)]

lemma mu2_unitSphere_lt_top : mu2 (Metric.sphere (0 : E3) 1) < ⊤ := by
  let D : Set (Fin 2 → ℝ) := {v | v 0 ^ 2 + v 1 ^ 2 ≤ 4 / 5}
  have hD_fin : (Measure.hausdorffMeasure 2 : Measure (Fin 2 → ℝ)) D < ⊤ := by
    rw [mu2_pi2_eq_volume]
    refine lt_of_le_of_lt (measure_mono (s := D) (t := Metric.closedBall (0 : Fin 2 → ℝ) 1) ?_)
      (ProperSpace.isCompact_closedBall (0 : Fin 2 → ℝ) 1).measure_lt_top
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    have hv' : v 0 ^ 2 + v 1 ^ 2 ≤ 4 / 5 := hv
    have hb0 : |v 0| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (v 1)], by nlinarith [sq_nonneg (v 1)]⟩
    have hb1 : |v 1| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (v 0)], by nlinarith [sq_nonneg (v 0)]⟩
    intro i; rw [Real.norm_eq_abs]; fin_cases i
    · exact hb0
    · exact hb1
  let cap : (Fin 2 → ℝ) → ℝ := fun v => Real.sqrt (max (1 / 5) (1 - v 0 ^ 2 - v 1 ^ 2))
  have himg_fin : ∀ f : (Fin 2 → ℝ) → E3, LipschitzWith 10 f → mu2 (f '' D) < ⊤ := fun f hf => by
    refine lt_of_le_of_lt (hf.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) D) ?_
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top)
      hD_fin
  have hmk_lip : ∀ f : (Fin 2 → ℝ) → E3,
      (∀ v w : Fin 2 → ℝ, dist (f v) (f w) ≤ 10 * dist v w) → LipschitzWith 10 f :=
    fun f h => LipschitzWith.of_dist_le_mul fun v w => by simpa using h v w
  have hcap8 : ∀ v w : Fin 2 → ℝ, (cap v - cap w) ^ 2 ≤ 64 * dist v w ^ 2 := fun v w => by
    have h8 : |cap v - cap w| ≤ 8 * dist v w := by
      by_cases hvw : 1 ≤ dist v w
      · have hb : ∀ z : Fin 2 → ℝ, 0 ≤ cap z ∧ cap z ≤ 1 := fun z =>
          ⟨Real.sqrt_nonneg _, by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (max_le (by norm_num)
              (by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]))⟩
        have : |cap v - cap w| ≤ 1 :=
          abs_le.mpr ⟨by linarith [(hb v).1, (hb w).2], by linarith [(hb w).1, (hb v).2]⟩
        linarith
      · push Not at hvw
        set a := max (1 / 5 : ℝ) (1 - v 0 ^ 2 - v 1 ^ 2)
        set b := max (1 / 5 : ℝ) (1 - w 0 ^ 2 - w 1 ^ 2)
        have hsr : 2 / 5 ≤ Real.sqrt a :=
          (Real.le_sqrt (by norm_num)
            (by linarith [le_max_left (1 / 5 : ℝ) (1 - v 0 ^ 2 - v 1 ^ 2)])).mpr
            (by nlinarith [le_max_left (1 / 5 : ℝ) (1 - v 0 ^ 2 - v 1 ^ 2)])
        have hsr' : 2 / 5 ≤ Real.sqrt b :=
          (Real.le_sqrt (by norm_num)
            (by linarith [le_max_left (1 / 5 : ℝ) (1 - w 0 ^ 2 - w 1 ^ 2)])).mpr
            (by nlinarith [le_max_left (1 / 5 : ℝ) (1 - w 0 ^ 2 - w 1 ^ 2)])
        have hmax_le : |a - b| ≤ |(1 - v 0 ^ 2 - v 1 ^ 2) - (1 - w 0 ^ 2 - w 1 ^ 2)| := by
          have hm : ∀ r s : ℝ, |max (1 / 5) r - max (1 / 5) s| ≤ |r - s| := fun r s => by
            simp only [max_def]; split_ifs <;>
              (rw [abs_le]; constructor <;> linarith [le_abs_self (r - s), neg_le_abs (r - s)])
          exact hm _ _
        have hd0 : |v 0 - w 0| ≤ dist v w := dist_le_pi_dist v w 0
        have hd1 : |v 1 - w 1| ≤ dist v w := dist_le_pi_dist v w 1
        have hab6 : |a - b| ≤ 6 * dist v w := by
          by_cases hboth : 1 - v 0 ^ 2 - v 1 ^ 2 ≤ 1 / 5 ∧ 1 - w 0 ^ 2 - w 1 ^ 2 ≤ 1 / 5
          · rw [show a = 1 / 5 from max_eq_left hboth.1,
              show b = 1 / 5 from max_eq_left hboth.2, sub_self, abs_zero]; positivity
          · have hs : |v 0 + w 0| ≤ 3 ∧ |v 1 + w 1| ≤ 3 := by
              rcases not_and_or.mp hboth with hv' | hw'
              · have hv0 : |v 0| ≤ 1 := abs_le.mpr
                  ⟨by nlinarith [sq_nonneg (v 1)], by nlinarith [sq_nonneg (v 1)]⟩
                have hv1 : |v 1| ≤ 1 := abs_le.mpr
                  ⟨by nlinarith [sq_nonneg (v 0)], by nlinarith [sq_nonneg (v 0)]⟩
                rw [abs_le] at hv0 hv1 hd0 hd1
                exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
                  abs_le.mpr ⟨by linarith, by linarith⟩⟩
              · have hw0 : |w 0| ≤ 1 := abs_le.mpr
                  ⟨by nlinarith [sq_nonneg (w 1)], by nlinarith [sq_nonneg (w 1)]⟩
                have hw1 : |w 1| ≤ 1 := abs_le.mpr
                  ⟨by nlinarith [sq_nonneg (w 0)], by nlinarith [sq_nonneg (w 0)]⟩
                rw [abs_le] at hw0 hw1 hd0 hd1
                exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
                  abs_le.mpr ⟨by linarith, by linarith⟩⟩
            have htri : |(1 - v 0 ^ 2 - v 1 ^ 2) - (1 - w 0 ^ 2 - w 1 ^ 2)| ≤
                |v 0 + w 0| * |v 0 - w 0| + |v 1 + w 1| * |v 1 - w 1| := by
              rw [show (1 - v 0 ^ 2 - v 1 ^ 2) - (1 - w 0 ^ 2 - w 1 ^ 2) =
                -((v 0 + w 0) * (v 0 - w 0) + (v 1 + w 1) * (v 1 - w 1)) by ring, abs_neg]
              exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
            nlinarith [abs_nonneg (v 0 - w 0), abs_nonneg (v 1 - w 1),
              dist_nonneg (x := v) (y := w), hs.1, hs.2]
        have hdiff_eq : Real.sqrt a - Real.sqrt b = (a - b) / (Real.sqrt a + Real.sqrt b) := by
          rw [eq_div_iff (by linarith)]
          have ha0 : 0 ≤ a := by linarith [le_max_left (1 / 5 : ℝ) (1 - v 0 ^ 2 - v 1 ^ 2)]
          have hb0 : 0 ≤ b := by linarith [le_max_left (1 / 5 : ℝ) (1 - w 0 ^ 2 - w 1 ^ 2)]
          nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt hb0]
        calc |cap v - cap w| = |a - b| / (Real.sqrt a + Real.sqrt b) := by
              change |Real.sqrt a - Real.sqrt b| = _
              have hsp : 0 < Real.sqrt a + Real.sqrt b := by linarith
              rw [hdiff_eq, abs_div, abs_of_pos hsp]
          _ ≤ (6 * dist v w) / (4 / 5) :=
              div_le_div₀ (by positivity) hab6 (by norm_num) (by linarith)
          _ ≤ 8 * dist v w := by linarith [dist_nonneg (x := v) (y := w)]
    rw [← sq_abs (cap v - cap w)]
    calc |cap v - cap w| ^ 2 ≤ (8 * dist v w) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h8 2
      _ = 64 * dist v w ^ 2 := by ring
  let g0p : (Fin 2 → ℝ) → E3 := fun v => e3 (cap v) (v 0) (v 1)
  let g0m : (Fin 2 → ℝ) → E3 := fun v => e3 (-cap v) (v 0) (v 1)
  let g1p : (Fin 2 → ℝ) → E3 := fun v => e3 (v 0) (cap v) (v 1)
  let g1m : (Fin 2 → ℝ) → E3 := fun v => e3 (v 0) (-cap v) (v 1)
  let g2p : (Fin 2 → ℝ) → E3 := fun v => e3 (v 0) (v 1) (cap v)
  let g2m : (Fin 2 → ℝ) → E3 := fun v => e3 (v 0) (v 1) (-cap v)
  have hsq10 : ∀ v w : Fin 2 → ℝ,
      (cap v - cap w) ^ 2 + (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 ≤ (10 * dist v w) ^ 2 := by
    intro v w
    have h0 : (v 0 - w 0) ^ 2 ≤ dist v w ^ 2 := by
      rw [← sq_abs (v 0 - w 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) (dist_le_pi_dist v w 0) 2
    have h1 : (v 1 - w 1) ^ 2 ≤ dist v w ^ 2 := by
      rw [← sq_abs (v 1 - w 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) (dist_le_pi_dist v w 1) 2
    have hc := hcap8 v w
    nlinarith [sq_nonneg (dist v w)]
  have hlip_of : ∀ f : (Fin 2 → ℝ) → E3,
      (∀ v w, dist (f v) (f w) ^ 2 =
        (cap v - cap w) ^ 2 + (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2) → mu2 (f '' D) < ⊤ := by
    intro f hfeq
    refine himg_fin f (hmk_lip f fun v w => ?_)
    have := (hfeq v w).trans_le (hsq10 v w)
    nlinarith [dist_nonneg (x := f v) (y := f w), dist_nonneg (x := v) (y := w)]
  have hf0p : mu2 (g0p '' D) < ⊤ := hlip_of g0p fun v w => by rw [dist_sq_eq]; rfl
  have hf0m : mu2 (g0m '' D) < ⊤ := hlip_of g0m fun v w => by
    rw [dist_sq_eq]; change (-cap v - -cap w) ^ 2 + (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 = _; ring
  have hf1p : mu2 (g1p '' D) < ⊤ := hlip_of g1p fun v w => by
    rw [dist_sq_eq]; change (v 0 - w 0) ^ 2 + (cap v - cap w) ^ 2 + (v 1 - w 1) ^ 2 = _; ring
  have hf1m : mu2 (g1m '' D) < ⊤ := hlip_of g1m fun v w => by
    rw [dist_sq_eq]; change (v 0 - w 0) ^ 2 + (-cap v - -cap w) ^ 2 + (v 1 - w 1) ^ 2 = _; ring
  have hf2p : mu2 (g2p '' D) < ⊤ := hlip_of g2p fun v w => by
    rw [dist_sq_eq]; change (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 + (cap v - cap w) ^ 2 = _; ring
  have hf2m : mu2 (g2m '' D) < ⊤ := hlip_of g2m fun v w => by
    rw [dist_sq_eq]; change (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 + (-cap v - -cap w) ^ 2 = _; ring
  have hcov : Metric.sphere (0 : E3) 1 ⊆
      g0p '' D ∪ g0m '' D ∪ g1p '' D ∪ g1m '' D ∪ g2p '' D ∪ g2m '' D := by
    intro u hu
    have husq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
      have := norm_sq_eq u; rw [mem_sphere_zero_iff_norm.mp hu, one_pow] at this; exact this.symm
    have hbig : 1 / 5 ≤ u 0 ^ 2 ∨ 1 / 5 ≤ u 1 ^ 2 ∨ 1 / 5 ≤ u 2 ^ 2 := by
      by_contra h; push Not at h; linarith
    have hcap_eq : ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 1 → 1 / 5 ≤ a ^ 2 →
        (![b, c] : Fin 2 → ℝ) ∈ D ∧ cap ![b, c] = |a| := fun a b c hs ha => by
      refine ⟨by change b ^ 2 + c ^ 2 ≤ 4 / 5; linarith, ?_⟩
      change Real.sqrt (max (1 / 5) (1 - b ^ 2 - c ^ 2)) = |a|
      rw [show 1 - b ^ 2 - c ^ 2 = a ^ 2 by linarith, max_eq_right ha, Real.sqrt_sq_eq_abs]
    rcases hbig with h0 | h1 | h2
    · rcases hcap_eq (u 0) (u 1) (u 2) husq h0 with ⟨hm, hc⟩
      rcases le_total 0 (u 0) with hs | hs
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          ⟨![u 1, u 2], hm, e3_ext (hc.trans (abs_of_nonneg hs)) rfl rfl⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          ⟨![u 1, u 2], hm, e3_ext
            (by change -cap ![u 1, u 2] = u 0; rw [hc, abs_of_nonpos hs, neg_neg]) rfl rfl⟩))))
    · rcases hcap_eq (u 1) (u 0) (u 2) (by linarith) h1 with ⟨hm, hc⟩
      rcases le_total 0 (u 1) with hs | hs
      · exact Or.inl (Or.inl (Or.inl (Or.inr
          ⟨![u 0, u 2], hm, e3_ext rfl (hc.trans (abs_of_nonneg hs)) rfl⟩)))
      · exact Or.inl (Or.inl (Or.inr
          ⟨![u 0, u 2], hm, e3_ext rfl
            (by change -cap ![u 0, u 2] = u 1; rw [hc, abs_of_nonpos hs, neg_neg]) rfl⟩))
    · rcases hcap_eq (u 2) (u 0) (u 1) (by linarith) h2 with ⟨hm, hc⟩
      rcases le_total 0 (u 2) with hs | hs
      · exact Or.inl (Or.inr
          ⟨![u 0, u 1], hm, e3_ext rfl rfl (hc.trans (abs_of_nonneg hs))⟩)
      · exact Or.inr
          ⟨![u 0, u 1], hm, e3_ext rfl rfl
            (by change -cap ![u 0, u 1] = u 2; rw [hc, abs_of_nonpos hs, neg_neg])⟩
  refine lt_of_le_of_lt (measure_mono hcov) ?_
  exact measure_union_lt_top (measure_union_lt_top (measure_union_lt_top
    (measure_union_lt_top (measure_union_lt_top hf0p hf0m) hf1p) hf1m) hf2p) hf2m

def southBelt : Set E3 :=
  {u ∈ Metric.sphere (0 : E3) 1 | u 0 < 0 ∧ 1 / 2 < rhoU u}

lemma measurableSet_southBelt : MeasurableSet southBelt := by
  have ho : IsOpen {u : E3 | u 0 < 0 ∧ 1 / 2 < rhoU u} :=
    (isOpen_lt (coordCLM 0).continuous continuous_const).inter
      (isOpen_lt continuous_const
        (((coordCLM 1).continuous.pow 2).add ((coordCLM 2).continuous.pow 2)).sqrt)
  exact isClosed_sphere.measurableSet.inter ho.measurableSet

lemma mu2_southBelt_pos : 0 < (mu2 southBelt).toReal := by
  refine ENNReal.toReal_pos ?_
    (lt_of_le_of_lt (measure_mono fun _ h => h.1) mu2_unitSphere_lt_top).ne
  let proj : E3 → (Fin 2 → ℝ) := fun u => ![u 1, u 2]
  have hlip : LipschitzWith 1 proj := LipschitzWith.of_dist_le_mul fun u v => by
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro i
    have hsq : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 :=
      dist_sq_eq u v
    fin_cases i
    · change |u 1 - v 1| ≤ dist u v
      have : |u 1 - v 1| ^ 2 ≤ dist u v ^ 2 := by
        rw [sq_abs, hsq]; nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 2 - v 2)]
      nlinarith [dist_nonneg (x := u) (y := v), abs_nonneg (u 1 - v 1)]
    · change |u 2 - v 2| ≤ dist u v
      have : |u 2 - v 2| ^ 2 ≤ dist u v ^ 2 := by
        rw [sq_abs, hsq]; nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]
      nlinarith [dist_nonneg (x := u) (y := v), abs_nonneg (u 2 - v 2)]
  have himg_le : (Measure.hausdorffMeasure 2 : Measure (Fin 2 → ℝ)) (proj '' southBelt) ≤
      mu2 southBelt := by
    simpa using hlip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) southBelt
  let B : Set (Fin 2 → ℝ) := Metric.ball (![3 / 4, 0] : Fin 2 → ℝ) (1 / 10)
  have hsub : B ⊆ proj '' southBelt := by
    intro v hv
    have hv0 : |v 0 - 3 / 4| < 1 / 10 :=
      (dist_le_pi_dist v ![3 / 4, 0] 0).trans_lt (Metric.mem_ball.mp hv)
    have hv1 : |v 1| < 1 / 10 := by
      simpa using (dist_le_pi_dist v ![3 / 4, 0] 1).trans_lt (Metric.mem_ball.mp hv)
    rw [abs_lt] at hv0 hv1
    have hlo : 1 / 4 < v 0 ^ 2 + v 1 ^ 2 := by nlinarith [sq_nonneg (v 1)]
    have hhi : v 0 ^ 2 + v 1 ^ 2 < 1 := by nlinarith
    let u := e3 (-Real.sqrt (1 - v 0 ^ 2 - v 1 ^ 2)) (v 0) (v 1)
    refine ⟨u, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm]
      have : ‖u‖ ^ 2 = 1 := by
        rw [norm_sq_eq]
        change (-Real.sqrt (1 - v 0 ^ 2 - v 1 ^ 2)) ^ 2 + v 0 ^ 2 + v 1 ^ 2 = 1
        rw [neg_sq, Real.sq_sqrt (by linarith)]; ring
      nlinarith [norm_nonneg u]
    · change -Real.sqrt (1 - v 0 ^ 2 - v 1 ^ 2) < 0
      linarith [Real.sqrt_pos.mpr (show 0 < 1 - v 0 ^ 2 - v 1 ^ 2 by linarith)]
    · change 1 / 2 < Real.sqrt (v 0 ^ 2 + v 1 ^ 2)
      exact (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
    · ext i; fin_cases i <;> rfl
  have hBpos : 0 < (Measure.hausdorffMeasure 2 : Measure (Fin 2 → ℝ)) B := by
    rw [mu2_pi2_eq_volume]; exact Metric.measure_ball_pos volume _ (by norm_num)
  exact (hBpos.trans_le ((measure_mono hsub).trans himg_le)).ne'

/-! ### Normalized flux divergence to `-∞` at `focalPt` -/

noncomputable def term1 (ε : ℝ) (u : E3) : ℝ :=
  if 0 < rhoU u then
    -critX (3 / 2 + ε * u 0) (ε * rhoU u) * u 0 /
      Real.sqrt (16 - 3 * critX (3 / 2 + ε * u 0) (ε * rhoU u) ^ 2)
  else 0

noncomputable def term2 (ε : ℝ) (u : E3) : ℝ :=
  if 0 < rhoU u then
    -4 * ellS (critX (3 / 2 + ε * u 0) (ε * rhoU u)) * rhoU u /
      Real.sqrt (16 - 3 * critX (3 / 2 + ε * u 0) (ε * rhoU u) ^ 2)
  else 0

lemma sphere_rhoU_pos_iff {u : E3} (hu : u ∈ Metric.sphere (0 : E3) 1) :
    0 < rhoU u ↔ u ∉ poles := by
  have husq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have := norm_sq_eq u; rw [mem_sphere_zero_iff_norm.mp hu, one_pow] at this; exact this.symm
  constructor
  · rintro hpos (rfl | rfl) <;>
      (simp only [rhoU, e3_one, e3_two] at hpos; norm_num at hpos)
  · intro hnot
    refine Real.sqrt_pos.mpr ?_
    by_contra hle; push Not at hle
    have h1 : u 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)])
    have h2 : u 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)])
    have h0sq : u 0 ^ 2 = 1 := by rw [h1, h2] at husq; linarith
    rcases sq_eq_one_iff.mp h0sq with h0 | h0
    · exact hnot (Or.inl (e3_ext h0 h1 h2))
    · exact hnot (Or.inr (e3_ext h0 h1 h2))

lemma integrableOn_terms {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 4)) :
    IntegrableOn (term1 ε) (Metric.sphere (0 : E3) 1) mu2 ∧
    IntegrableOn (term2 ε) (Metric.sphere (0 : E3) 1) mu2 := by
  let U : Set E3 := Metric.sphere (0 : E3) 1 \ poles
  have hU_meas : MeasurableSet U :=
    isClosed_sphere.measurableSet.diff
      (show IsClosed poles from
        ((Set.finite_singleton (e3 (-1) 0 0)).insert (e3 1 0 0)).isClosed).measurableSet
  have hae_U : U =ᵐ[mu2] (Metric.sphere (0 : E3) 1 : Set E3) := by
    have hdiff : (Metric.sphere (0 : E3) 1 \ U : Set E3) ⊆ poles := fun x hx =>
      Classical.not_not.mp fun h => hx.2 ⟨hx.1, h⟩
    exact ae_eq_set.mpr ⟨measure_mono_null (fun x hx => absurd hx.1.1 hx.2) measure_empty,
      measure_mono_null hdiff mu2_poles⟩
  have hcont_x : ContinuousOn (fun u : E3 => critX (3 / 2 + ε * u 0) (ε * rhoU u)) U := by
    let pair : E3 → ℝ × ℝ := fun u => (3 / 2 + ε * u 0, ε * rhoU u)
    have hcp : Continuous pair :=
      (continuous_const.add (continuous_const.mul (coordCLM 0).continuous)).prodMk
        (continuous_const.mul
          (((coordCLM 1).continuous.pow 2).add ((coordCLM 2).continuous.pow 2)).sqrt)
    have hmaps : MapsTo pair U (Ioo (5 / 4 : ℝ) (7 / 4) ×ˢ Ioo (0 : ℝ) (1 / 4)) := by
      intro u ⟨hu, hnp⟩
      have hρu : 0 < rhoU u := (sphere_rhoU_pos_iff hu).mpr hnp
      have husq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
        have := norm_sq_eq u; rw [mem_sphere_zero_iff_norm.mp hu, one_pow] at this; exact this.symm
      have hu0 : -1 ≤ u 0 ∧ u 0 ≤ 1 :=
        ⟨by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)],
         by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]⟩
      have hρ1 : rhoU u ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u 0)])
      have ha1 : 5 / 4 < 3 / 2 + ε * u 0 := by nlinarith [hε.1, hε.2, hu0.1]
      have ha2 : 3 / 2 + ε * u 0 < 7 / 4 := by nlinarith [hε.1, hε.2, hu0.2]
      have hr2 : ε * rhoU u < 1 / 4 := by nlinarith [hε.1, hε.2, hρu, hρ1]
      exact ⟨⟨ha1, ha2⟩, ⟨mul_pos hε.1 hρu, hr2⟩⟩
    exact continuousOn_critX.comp hcp.continuousOn hmaps
  have hxb : ∀ u ∈ U, critX (3 / 2 + ε * u 0) (ε * rhoU u) ∈ Ioo (1 : ℝ) 2 := by
    intro u ⟨hu, hnp⟩
    have hρu : 0 < rhoU u := (sphere_rhoU_pos_iff hu).mpr hnp
    have husq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
      have := norm_sq_eq u; rw [mem_sphere_zero_iff_norm.mp hu, one_pow] at this; exact this.symm
    have ha : 3 / 2 + ε * u 0 ∈ Ioo (5 / 4 : ℝ) (7 / 4) :=
      ⟨by nlinarith [hε.1, hε.2, sq_nonneg (u 0 + 1), sq_nonneg (u 1), sq_nonneg (u 2)],
       by nlinarith [hε.1, hε.2, sq_nonneg (u 0 - 1), sq_nonneg (u 1), sq_nonneg (u 2)]⟩
    have hρ1 : rhoU u ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u 0)])
    have hρ : ε * rhoU u ∈ Ioo (0 : ℝ) (1 / 4) := ⟨mul_pos hε.1 hρu, by nlinarith [hε.1, hε.2]⟩
    rcases critX_spec ha hρ with ⟨hx, _⟩
    exact ⟨by linarith [ha.1, hx.1], hx.2⟩
  have hden_ne : ∀ u ∈ U,
      Real.sqrt (16 - 3 * critX (3 / 2 + ε * u 0) (ε * rhoU u) ^ 2) ≠ 0 := fun u hu =>
    (Real.sqrt_pos.mpr (by have := hxb u hu; nlinarith [this.1, this.2])).ne'
  have hcont_den : ContinuousOn
      (fun u : E3 => Real.sqrt (16 - 3 * critX (3 / 2 + ε * u 0) (ε * rhoU u) ^ 2)) U :=
    (continuousOn_const.sub (continuousOn_const.mul (hcont_x.pow 2))).sqrt
  have hint_of : ∀ (f g : E3 → ℝ), ContinuousOn g U → (∀ u ∈ U, f u = g u) →
      (∀ u ∈ Metric.sphere (0 : E3) 1, ‖f u‖ ≤ 2) →
      IntegrableOn f (Metric.sphere (0 : E3) 1) mu2 := by
    intro f g hcg hfg hbd
    have hintU : IntegrableOn f U mu2 := by
      have hasm : AEStronglyMeasurable f (mu2.restrict U) :=
        (hcg.aestronglyMeasurable hU_meas).congr
          ((ae_restrict_mem hU_meas).mono fun u hu => (hfg u hu).symm)
      have hfin : Fact (mu2 U < ⊤) :=
        ⟨lt_of_le_of_lt (measure_mono Set.sdiff_subset) mu2_unitSphere_lt_top⟩
      have _ : IsFiniteMeasure (mu2.restrict U) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hfin.out⟩
      exact Integrable.mono' (integrable_const (2 : ℝ)) hasm
        ((ae_restrict_mem hU_meas).mono fun u hu => hbd u hu.1)
    exact hintU.congr_set_ae hae_U.symm
  have hcrho : Continuous rhoU :=
    (((coordCLM 1).continuous.pow 2).add ((coordCLM 2).continuous.pow 2)).sqrt
  constructor
  · refine hint_of (term1 ε)
      (fun u => -critX (3 / 2 + ε * u 0) (ε * rhoU u) * u 0 /
        Real.sqrt (16 - 3 * critX (3 / 2 + ε * u 0) (ε * rhoU u) ^ 2))
      ((hcont_x.neg.mul (coordCLM 0).continuous.continuousOn).div hcont_den hden_ne)
      (fun u hu => if_pos ((sphere_rhoU_pos_iff hu.1).mpr hu.2)) ?_
    intro u hu
    simp only [term1]
    split_ifs with hpos
    · have hnp : u ∉ poles := (sphere_rhoU_pos_iff hu).mp hpos
      have hx := hxb u ⟨hu, hnp⟩
      have husq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
        have := norm_sq_eq u; rw [mem_sphere_zero_iff_norm.mp hu, one_pow] at this; exact this.symm
      have hu0 : |u 0| ≤ 1 := abs_le.mpr
        ⟨by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)],
         by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]⟩
      have hden : 2 ≤ Real.sqrt (16 - 3 * critX (3 / 2 + ε * u 0) (ε * rhoU u) ^ 2) :=
        (Real.le_sqrt (by norm_num) (by nlinarith [hx.1, hx.2])).mpr (by nlinarith [hx.1, hx.2])
      set xc := critX (3 / 2 + ε * u 0) (ε * rhoU u)
      have hxc_pos : 0 < xc := by linarith [hx.1]
      have hdp : 0 < Real.sqrt (16 - 3 * xc ^ 2) := by linarith [hden]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos hxc_pos,
        abs_of_pos hdp, div_le_iff₀ hdp]
      nlinarith [hx.2, abs_nonneg (u 0), hu0, hden]
    · simp
  · refine hint_of (term2 ε)
      (fun u => -4 * ellS (critX (3 / 2 + ε * u 0) (ε * rhoU u)) * rhoU u /
        Real.sqrt (16 - 3 * critX (3 / 2 + ε * u 0) (ε * rhoU u) ^ 2))
      (((continuousOn_const.mul
        (continuousOn_const.sub ((hcont_x.pow 2).div_const 4)).sqrt).mul
          hcrho.continuousOn).div hcont_den hden_ne)
      (fun u hu => if_pos ((sphere_rhoU_pos_iff hu.1).mpr hu.2)) ?_
    intro u hu
    simp only [term2]
    split_ifs with hpos
    · have hnp : u ∉ poles := (sphere_rhoU_pos_iff hu).mp hpos
      have hx := hxb u ⟨hu, hnp⟩
      have husq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
        have := norm_sq_eq u; rw [mem_sphere_zero_iff_norm.mp hu, one_pow] at this; exact this.symm
      have hρ1 : rhoU u ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u 0)])
      have hs1 : ellS (critX (3 / 2 + ε * u 0) (ε * rhoU u)) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
      have hs0 : 0 ≤ ellS (critX (3 / 2 + ε * u 0) (ε * rhoU u)) := Real.sqrt_nonneg _
      have hden : 2 ≤ Real.sqrt (16 - 3 * critX (3 / 2 + ε * u 0) (ε * rhoU u) ^ 2) :=
        (Real.le_sqrt (by norm_num) (by nlinarith [hx.1, hx.2])).mpr (by nlinarith [hx.1, hx.2])
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, show |(-4 : ℝ)| = 4 by norm_num,
        abs_of_nonneg hs0, abs_of_pos hpos, abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
      nlinarith
    · simp

lemma integral_term1_nonpos {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 4))
    (hint : IntegrableOn (term1 ε) (Metric.sphere (0 : E3) 1) mu2) :
    ∫ u in Metric.sphere (0 : E3) 1, term1 ε u ∂mu2 ≤ 0 := by
  have hrefl := setIntegral_sphere_reflectX (term1 ε)
  have hint_r : IntegrableOn (fun u => term1 ε (reflectX u)) (Metric.sphere (0 : E3) 1) mu2 := by
    have hmp : MeasurePreserving reflectX mu2 mu2 :=
      ⟨reflectX.continuous.measurable, Measure.ext fun s hs => by
        rw [Measure.map_apply reflectX.continuous.measurable hs,
          reflectX.hausdorffMeasure_preimage]⟩
    have hpre : reflectX ⁻¹' Metric.sphere (0 : E3) 1 = Metric.sphere (0 : E3) 1 := by
      ext u; simp only [mem_preimage, mem_sphere_zero_iff_norm]
      have : ‖reflectX u‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [norm_sq_eq, norm_sq_eq]; change (-u 0) ^ 2 + u 1 ^ 2 + u 2 ^ 2 = _; ring
      exact ⟨fun h => by nlinarith [norm_nonneg u],
        fun h => by nlinarith [norm_nonneg (reflectX u)]⟩
    have hemb : MeasurableEmbedding reflectX :=
      reflectX.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have h : IntegrableOn (term1 ε) (Metric.sphere (0 : E3) 1) (Measure.map reflectX mu2) := by
      rwa [hmp.map_eq]
    have h' := hemb.integrableOn_map_iff.mp h
    rwa [hpre] at h'
  have hsum_nonpos : ∀ u ∈ Metric.sphere (0 : E3) 1,
      term1 ε u + term1 ε (reflectX u) ≤ 0 := by
    intro u hu
    have hrho_eq : rhoU (reflectX u) = rhoU u := rfl
    simp only [term1, hrho_eq]
    split_ifs with hρu
    · have hr0 : (reflectX u) 0 = -u 0 := rfl
      rw [hr0]
      have husq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
        have := norm_sq_eq u; rw [mem_sphere_zero_iff_norm.mp hu, one_pow] at this; exact this.symm
      have hu0 : -1 ≤ u 0 ∧ u 0 ≤ 1 :=
        ⟨by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)],
         by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]⟩
      have hρ1 : rhoU u ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u 0)])
      have hρ : ε * rhoU u ∈ Ioo (0 : ℝ) (1 / 4) :=
        ⟨mul_pos hε.1 hρu, by nlinarith [hε.1, hε.2]⟩
      have hap : 3 / 2 + ε * u 0 ∈ Ioo (5 / 4 : ℝ) (7 / 4) :=
        ⟨by nlinarith [hε.1, hε.2], by nlinarith [hε.1, hε.2]⟩
      have ham : 3 / 2 + ε * (-u 0) ∈ Ioo (5 / 4 : ℝ) (7 / 4) :=
        ⟨by nlinarith [hε.1, hε.2], by nlinarith [hε.1, hε.2]⟩
      let phi : ℝ → ℝ := fun x => x / Real.sqrt (16 - 3 * x ^ 2)
      have hphi_mono : ∀ x y : ℝ, x ∈ Ioo (0 : ℝ) 2 → y ∈ Ioo (0 : ℝ) 2 → x ≤ y →
          phi x ≤ phi y := fun x y hx hy hxy => by
        have hdx : 0 < Real.sqrt (16 - 3 * x ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
        have hdy : 0 < Real.sqrt (16 - 3 * y ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])
        simp only [phi]
        rw [div_le_div_iff₀ hdx hdy]
        have hsq : (x * Real.sqrt (16 - 3 * y ^ 2)) ^ 2 ≤
            (y * Real.sqrt (16 - 3 * x ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [hy.1, hy.2]),
            Real.sq_sqrt (by nlinarith [hx.1, hx.2])]
          nlinarith [hx.1, hy.1]
        nlinarith [mul_pos hx.1 hdy, mul_pos hy.1 hdx]
      set xp := critX (3 / 2 + ε * u 0) (ε * rhoU u)
      set xm := critX (3 / 2 + ε * (-u 0)) (ε * rhoU u)
      have hxp : xp ∈ Ioo (0 : ℝ) 2 :=
        ⟨by linarith [(critX_spec hap hρ).1.1, hap.1], (critX_spec hap hρ).1.2⟩
      have hxm : xm ∈ Ioo (0 : ℝ) 2 :=
        ⟨by linarith [(critX_spec ham hρ).1.1, ham.1], (critX_spec ham hρ).1.2⟩
      have hrewrite : -xp * u 0 / Real.sqrt (16 - 3 * xp ^ 2) +
          -xm * -u 0 / Real.sqrt (16 - 3 * xm ^ 2) = (phi xm - phi xp) * u 0 := by
        simp only [phi]; ring
      rw [hrewrite]
      rcases le_total 0 (u 0) with hs | hs
      · have : phi xm ≤ phi xp :=
          hphi_mono xm xp hxm hxp (critX_mono_a ham hap hρ (by nlinarith [hε.1]))
        nlinarith
      · have : phi xp ≤ phi xm :=
          hphi_mono xp xm hxp hxm (critX_mono_a hap ham hρ (by nlinarith [hε.1]))
        nlinarith
    · norm_num
  have h2 : ∫ u in Metric.sphere (0 : E3) 1, (term1 ε u + term1 ε (reflectX u)) ∂mu2 ≤ 0 := by
    refine setIntegral_nonpos isClosed_sphere.measurableSet hsum_nonpos
  rw [integral_add hint hint_r, hrefl] at h2
  linarith

lemma integral_term2_upper {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 4))
    (hint : IntegrableOn (term2 ε) (Metric.sphere (0 : E3) 1) mu2) :
    ∫ u in Metric.sphere (0 : E3) 1, term2 ε u ∂mu2 ≤
      -((1 / 4 : ℝ) * (mu2 southBelt).toReal) * ε ^ ((1 : ℝ) / 3) := by
  have hnonpos : ∀ u ∈ Metric.sphere (0 : E3) 1, term2 ε u ≤ 0 := fun u hu => by
    simp only [term2]
    split_ifs with hpos
    · refine div_nonpos_of_nonpos_of_nonneg ?_ (Real.sqrt_nonneg _)
      have : 0 ≤ ellS (critX (3 / 2 + ε * u 0) (ε * rhoU u)) := Real.sqrt_nonneg _
      nlinarith
    · exact le_rfl
  have hle_belt : ∫ u in Metric.sphere (0 : E3) 1, term2 ε u ∂mu2 ≤
      ∫ u in southBelt, term2 ε u ∂mu2 := by
    have hsub : southBelt ⊆ Metric.sphere (0 : E3) 1 := fun _ h => h.1
    have hneg := setIntegral_mono_set (f := fun u => -term2 ε u)
      (s := southBelt) (t := Metric.sphere (0 : E3) 1) hint.neg
      ((ae_restrict_mem isClosed_sphere.measurableSet).mono fun u hu =>
        neg_nonneg.mpr (hnonpos u hu))
      (Eventually.of_forall hsub)
    simp only [integral_neg] at hneg
    linarith
  have hpt : ∀ u ∈ southBelt, term2 ε u ≤ -((1 / 4 : ℝ) * ε ^ ((1 : ℝ) / 3)) := by
    intro u ⟨hu, hu0, hρu⟩
    have hρ_pos : 0 < rhoU u := by linarith
    simp only [term2, if_pos hρ_pos]
    have husq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
      have := norm_sq_eq u; rw [mem_sphere_zero_iff_norm.mp hu, one_pow] at this; exact this.symm
    have ha : 3 / 2 + ε * u 0 ∈ Ioo (5 / 4 : ℝ) (7 / 4) :=
      ⟨by nlinarith [hε.1, hε.2, sq_nonneg (u 0 + 1), sq_nonneg (u 1), sq_nonneg (u 2)],
       by nlinarith [hε.1, hε.2]⟩
    have hρ1 : rhoU u ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u 0)])
    have hρ : ε * rhoU u ∈ Ioo (0 : ℝ) (1 / 4) :=
      ⟨mul_pos hε.1 hρ_pos, by nlinarith [hε.1, hε.2]⟩
    have hs_ge : (1 / 2 : ℝ) * ε ^ ((1 : ℝ) / 3) ≤
        ellS (critX (3 / 2 + ε * u 0) (ε * rhoU u)) :=
      ellS_critX_lower ha hρ (by nlinarith [hε.1]) hε.1 (by nlinarith [hε.1])
    set x := critX (3 / 2 + ε * u 0) (ε * rhoU u)
    have hden_pos : 0 < Real.sqrt (16 - 3 * x ^ 2) := by
      have hx := (critX_spec ha hρ).1
      exact Real.sqrt_pos.mpr (by nlinarith [ha.1, hx.1, hx.2])
    have hden_le : Real.sqrt (16 - 3 * x ^ 2) ≤ 4 := by
      rw [show (4 : ℝ) = Real.sqrt 16 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
    have hnum_ge : ε ^ ((1 : ℝ) / 3) ≤ 4 * ellS x * rhoU u := by
      have he_pos : 0 < ε ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hε.1 _
      nlinarith
    have hdiv_ge : (1 / 4 : ℝ) * ε ^ ((1 : ℝ) / 3) ≤
        4 * ellS x * rhoU u / Real.sqrt (16 - 3 * x ^ 2) := by
      rw [le_div_iff₀ hden_pos]
      have he_pos : 0 < ε ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hε.1 _
      nlinarith
    have : -4 * ellS x * rhoU u / Real.sqrt (16 - 3 * x ^ 2) =
        -(4 * ellS x * rhoU u / Real.sqrt (16 - 3 * x ^ 2)) := by ring
    linarith
  have hfin : IsFiniteMeasure (mu2.restrict southBelt) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono fun _ h => h.1) mu2_unitSphere_lt_top⟩
  have hbelt_int : ∫ u in southBelt, term2 ε u ∂mu2 ≤
      ∫ _ in southBelt, -((1 / 4 : ℝ) * ε ^ ((1 : ℝ) / 3)) ∂mu2 :=
    setIntegral_mono_on (hint.mono_set fun _ h => h.1) (integrable_const _)
      measurableSet_southBelt hpt
  rw [setIntegral_const, smul_eq_mul] at hbelt_int
  have hmeas_real : mu2.real southBelt = (mu2 southBelt).toReal := rfl
  rw [hmeas_real] at hbelt_int
  linarith

theorem tendsto_normalizedBoundaryFlux_focalPt :
    Tendsto (normalizedBoundaryFlux ellipsoid focalPt)
      (nhdsWithin 0 (Ioi 0)) atBot := by
  let v3 : ℝ := (volume (Metric.ball (0 : E3) 1)).toReal
  have hv3_pos : 0 < v3 :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E3) zero_lt_one).ne'
      (ProperSpace.isCompact_closedBall (0 : E3) 1 |> fun hc =>
        lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall) hc.measure_lt_top).ne
  let c0 : ℝ := (1 / 4 : ℝ) * (mu2 southBelt).toReal / v3
  have hc0_pos : 0 < c0 := div_pos (mul_pos (by norm_num) mu2_southBelt_pos) hv3_pos
  have hbound : ∀ ε ∈ Ioo (0 : ℝ) (1 / 4),
      normalizedBoundaryFlux ellipsoid focalPt ε ≤ -c0 * ε ^ (-(2 : ℝ) / 3) := by
    intro ε hε
    have hvol : (volume (Metric.ball focalPt ε)).toReal = ε ^ 3 * v3 := by
      have hfr : Module.finrank ℝ E3 = 3 := by simp [E3]
      rw [Measure.addHaar_ball_of_pos volume focalPt hε.1, hfr,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hε.1.le 3)]
    have hsurf := setIntegral_sphere_rescale focalPt hε.1 fun x =>
      inner ℝ (gradient (distToSurface ellipsoid) x) (sphereOutwardNormal focalPt ε x)
    have hae : ∀ᵐ u ∂(mu2.restrict (Metric.sphere (0 : E3) 1)),
        inner ℝ (gradient (distToSurface ellipsoid) (focalPt + ε • u))
          (sphereOutwardNormal focalPt ε (focalPt + ε • u)) =
          term1 ε u + term2 ε u := by
      have hno_poles : ∀ᵐ u ∂(mu2.restrict (Metric.sphere (0 : E3) 1)), u ∉ poles :=
        ae_restrict_of_ae (mem_ae_iff.mpr (by
          have hc : {x : E3 | x ∉ poles}ᶜ = poles := by ext x; simp
          rw [hc]; exact mu2_poles))
      filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet, hno_poles] with u hu hnp
      have hρu : 0 < rhoU u := (sphere_rhoU_pos_iff hu).mpr hnp
      rw [gradient_inner_normal_ellipsoid hε hu hρu]
      simp only [term1, term2, if_pos hρu]
      ring
    rcases integrableOn_terms hε with ⟨hi1, hi2⟩
    have hint_eq : ∫ u in Metric.sphere (0 : E3) 1,
        inner ℝ (gradient (distToSurface ellipsoid) (focalPt + ε • u))
          (sphereOutwardNormal focalPt ε (focalPt + ε • u)) ∂mu2 =
        (∫ u in Metric.sphere (0 : E3) 1, term1 ε u ∂mu2) +
        (∫ u in Metric.sphere (0 : E3) 1, term2 ε u ∂mu2) := by
      rw [integral_congr_ae hae, integral_add hi1 hi2]
    have h1 := integral_term1_nonpos hε hi1
    have h2 := integral_term2_upper hε hi2
    have hsum_le : ∫ x in Metric.sphere focalPt ε,
        inner ℝ (gradient (distToSurface ellipsoid) x) (sphereOutwardNormal focalPt ε x) ∂mu2 ≤
        ε ^ 2 * (-((1 / 4 : ℝ) * (mu2 southBelt).toReal) * ε ^ ((1 : ℝ) / 3)) := by
      rw [hsurf, hint_eq]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg ε)
    simp only [normalizedBoundaryFlux]
    change ((volume (Metric.ball focalPt ε)).toReal)⁻¹ *
      (∫ x in Metric.sphere focalPt ε,
        inner ℝ (gradient (distToSurface ellipsoid) x)
          (sphereOutwardNormal focalPt ε x) ∂mu2) ≤ _
    rw [hvol]
    have hinv_pos : 0 < (ε ^ 3 * v3)⁻¹ := inv_pos.mpr (mul_pos (pow_pos hε.1 3) hv3_pos)
    refine (mul_le_mul_of_nonneg_left hsum_le hinv_pos.le).trans_eq ?_
    have hrpow : (ε ^ 3)⁻¹ * (ε ^ 2 * ε ^ ((1 : ℝ) / 3)) = ε ^ (-(2 : ℝ) / 3) := by
      rw [show (ε ^ 3 : ℝ)⁻¹ = ε ^ (-(3 : ℝ)) from by
            rw [Real.rpow_neg hε.1.le]; norm_cast,
        show (ε ^ 2 : ℝ) = ε ^ (2 : ℝ) from (Real.rpow_two ε).symm,
        ← Real.rpow_add hε.1, ← Real.rpow_add hε.1]
      congr 1; norm_num
    simp only [c0, mul_inv]
    calc (ε ^ 3)⁻¹ * v3⁻¹ *
          (ε ^ 2 * (-((1 / 4 : ℝ) * (mu2 southBelt).toReal) * ε ^ ((1 : ℝ) / 3)))
        = -((1 / 4 : ℝ) * (mu2 southBelt).toReal / v3) *
            ((ε ^ 3)⁻¹ * (ε ^ 2 * ε ^ ((1 : ℝ) / 3))) := by
            rw [div_eq_mul_inv]; ring
      _ = -((1 / 4 : ℝ) * (mu2 southBelt).toReal / v3) * ε ^ (-(2 : ℝ) / 3) := by rw [hrpow]
  rw [Filter.tendsto_atBot]
  intro B
  let M : ℝ := max 1 ((-B) / c0)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ : ℝ := min (1 / 4) (M ^ (-(3 : ℝ) / 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos hM_pos _)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with ε hεball hεpos
  have hεδ : ε < δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hεpos] at hεball
    exact hεball
  have hε14 : ε < 1 / 4 := hεδ.trans_le (min_le_left _ _)
  have hεM : ε ≤ M ^ (-(3 : ℝ) / 2) := (hεδ.trans_le (min_le_right _ _)).le
  have hpow_ge : M ≤ ε ^ (-(2 : ℝ) / 3) := by
    have h1 : (M ^ (-(3 : ℝ) / 2)) ^ (-(2 : ℝ) / 3) ≤ ε ^ (-(2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos hεpos hεM (by norm_num)
    rw [← Real.rpow_mul hM_pos.le, show -(3 : ℝ) / 2 * (-(2 : ℝ) / 3) = 1 by norm_num,
      Real.rpow_one] at h1
    exact h1
  have hMB : (-B) / c0 ≤ M := le_max_right _ _
  have hcB : -c0 * M ≤ B := by
    have := (div_le_iff₀ hc0_pos).mp hMB; linarith
  calc normalizedBoundaryFlux ellipsoid focalPt ε
      ≤ -c0 * ε ^ (-(2 : ℝ) / 3) := hbound ε ⟨hεpos, hε14⟩
    _ ≤ -c0 * M := by nlinarith
    _ ≤ B := hcB

end Mo177959

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_177959.main) := by
  intro h
  exact Mo177959.focalPt_not_mem_medialAxis
    ((h Mo177959.ellipsoid Mo177959.isSmoothClosedSurface_ellipsoid Mo177959.focalPt).mpr
      Mo177959.tendsto_normalizedBoundaryFlux_focalPt)
