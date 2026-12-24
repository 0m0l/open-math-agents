import OMAStatements.S_arxiv_2506_22759

/-!
# Failure of tubular control as an L¹ observability criterion on the two-sphere

Source: Wang, Xu and Zhang, arXiv:2506.22759, Conjecture 20.
Credit: @ywb10150011

The observation set is the same closed belt at every frequency. A quarter
turn gives uniform tubular control. For each large q we construct a finite
family of exact spherical harmonics of one degree. The underlying planes
are arranged by radix digits, in the spirit of the Besicovitch construction.
Narrow strips about the planes have disjoint cores away from the belt,
while a family of sheared boxes covers their parts in the belt.

The mean over all choices of signs has global L¹ mass bounded below.
On the belt its L¹ mass is bounded by a fixed constant divided by q.
This contradicts a common positive observation constant already at p = 1.
-/

namespace SphereObservation
noncomputable section
open MeasureTheory Set Filter Topology OMA.S_arxiv_2506_22759
open scoped InnerProductSpace ENNReal BigOperators Real

/-  On the two-sphere, a fixed belt turns out to control every geodesic
    tube but not the L¹ norm of all harmonics. All the polynomials in one
    test have the same degree.  -/
abbrev V := E 2
abbrev S := Sph 2
abbrev μ := vol 2

def X (p : S) : ℝ := (p : V) 0
def Y (p : S) : ℝ := (p : V) 1
def Z (p : S) : ℝ := (p : V) 2

lemma contX : Continuous X := by unfold X; fun_prop
lemma contY : Continuous Y := by unfold Y; fun_prop
lemma contZ : Continuous Z := by unfold Z; fun_prop

lemma length3 (u : V) : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_succ, add_assoc]

lemma lengthS (p : S) : ‖(p : V)‖ = 1 := by
  simpa [Metric.mem_sphere] using p.property

lemma unitS (p : S) : X p ^ 2 + Y p ^ 2 + Z p ^ 2 = 1 := by
  rw [X,Y,Z,← length3, lengthS, one_pow]

lemma absX (p : S) : |X p| ≤ 1 := by
  rw [← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [unitS p, sq_nonneg (Y p), sq_nonneg (Z p)]⟩)

lemma absY (p : S) : |Y p| ≤ 1 := by
  rw [← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [unitS p, sq_nonneg (X p), sq_nonneg (Z p)]⟩)

lemma absZ (p : S) : |Z p| ≤ 1 := by
  rw [← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [unitS p, sq_nonneg (X p), sq_nonneg (Y p)]⟩)

def belt : Set S := {p | |Y p| ≤ 4/5}
lemma beltMeas : MeasurableSet belt :=
  measurableSet_le contY.abs.measurable measurable_const

def L (a b : ℝ) (p : S) := 64 * Z p - a * Y p + b * X p

lemma contL (a b : ℝ) : Continuous (L a b) :=
  ((continuous_const.mul contZ).sub (continuous_const.mul contY)).add (continuous_const.mul contX)

/-  Volumes of sheared boxes with slope in any direction.  -/
abbrev P3 := Fin 3 → ℝ
def frame (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1,0,0; -c,1,0; b,-a,64]

def box (a b c x₀ x₁ y₀ y₁ t : ℝ) : Set V :=
  {u | (x₀ ≤ u 0 ∧ u 0 ≤ x₁) ∧
    (y₀ ≤ u 1 - c * u 0 ∧ u 1 - c * u 0 ≤ y₁) ∧
    |64 * u 2 - a * u 1 + b * u 0| ≤ t}

lemma box_eq (a b c x₀ x₁ y₀ y₁ t : ℝ) :
    box a b c x₀ x₁ y₀ y₁ t =
    (WithLp.ofLp : V → P3) ⁻¹' ((frame a b c).toLin' ⁻¹'
      Set.Icc ![x₀,y₀,-t] ![x₁,y₁,t]) := by
  ext u
  change (_ ∧ _ ∧ _) ↔
    (![x₀,y₀,-t] ≤ (frame a b c).toLin' (WithLp.ofLp u) ∧
      (frame a b c).toLin' (WithLp.ofLp u) ≤ ![x₁,y₁,t])
  simp [Pi.le_def, Fin.forall_fin_succ, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ, frame, abs_le]
  <;> constructor <;> intro h <;> repeat' apply And.intro
  all_goals linarith

lemma volume_box (a b c x₀ x₁ y₀ y₁ t : ℝ) (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (ht : 0 ≤ t) :
    volume (box a b c x₀ x₁ y₀ y₁ t) =
      ENNReal.ofReal ((x₁-x₀) * (y₁-y₀) * (2*t) / 64) := by
  have hdet : LinearMap.det (frame a b c).toLin' = 64 := by
    rw [LinearMap.det_toLin', Matrix.det_fin_three]
    simp [frame]
  rw [box_eq,(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (measurableSet_Icc.preimage (frame a b c).toLin'.continuous_of_finiteDimensional.measurable).nullMeasurableSet]
  rw [Measure.addHaar_preimage_linearMap volume (by rw [hdet]; norm_num), hdet,
    Real.volume_Icc_pi]
  simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  simp only [sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_mul (sub_nonneg.mpr hx),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hy), ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [abs_of_pos (by norm_num : 0 < (64:ℝ)⁻¹)]
  ring

def patch (a b c s t : ℝ) : Set S := {p | |Y p - c * X p| ≤ s ∧ |L a b p| ≤ t}

lemma patchMeas (a b c s t : ℝ) : MeasurableSet (patch a b c s t) :=
  (measurableSet_le ((contY.sub (continuous_const.mul contX)).abs.measurable)
    measurable_const).inter (measurableSet_le (contL a b).abs.measurable measurable_const)

open scoped Pointwise in
lemma cone_area (U : Set S) (hU : MeasurableSet U) :
    μ U = 3 * volume (Ioo (0:ℝ) 1 • (Subtype.val '' U : Set V)) := by
  rw [μ,vol,Measure.toSphere_apply' _ hU]
  simp [V,E]

lemma area_patch (a b c s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    μ.real (patch a b c s t) ≤ s*t := by
  rw [Measure.real, cone_area _ (patchMeas ..)]
  have he : 3 * volume (box a b c (-1) 1 (-s) s t) = ENNReal.ofReal (3*s*t/8) := by
    rw [volume_box _ _ _ _ _ _ _ _ (by norm_num) (by linarith) ht]
    rw [← ENNReal.ofReal_ofNat (n:=3), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
    congr 1
    ring
  refine le_trans (b := (ENNReal.ofReal (3*s*t/8)).toReal) ?_ ?_
  · rw [← he]
    refine ENNReal.toReal_mono ?_ (mul_le_mul_right (measure_mono ?_) 3)
    · rw [he]; exact ENNReal.ofReal_ne_top
    · rintro u ⟨r,hr,_,⟨p,hp,rfl⟩,rfl⟩
      obtain ⟨hp₁,hp₂⟩ := hp
      have hh : ∀ (v t : ℝ), |v| ≤ t → |r*v| ≤ t :=
        fun v t hv => by rw [abs_mul,abs_of_pos hr.1]; exact
          (mul_le_of_le_one_left (abs_nonneg _) hr.2.le).trans hv
      change (-1 ≤ r * X p ∧ r * X p ≤ 1) ∧
        (-s ≤ r * Y p - c*(r * X p) ∧ r * Y p - c*(r * X p) ≤ s) ∧
        |64*(r * Z p) - a*(r * Y p) + b*(r * X p)| ≤ t
      rw [show r * Y p - c*(r * X p) = r*(Y p-c*X p) by ring,
          show 64*(r * Z p) - a*(r * Y p) + b*(r * X p) = r*L a b p by unfold L; ring]
      exact ⟨abs_le.mp (hh _ _ (absX p)), abs_le.mp (hh _ _ hp₁), hh _ _ hp₂⟩
  · rw [ENNReal.toReal_ofReal (by positivity)]
    nlinarith

lemma area_strip (a b t : ℝ) (ht : 0 ≤ t) :
    μ.real {p : S | |L a b p| ≤ t} ≤ t := by
  have e : {p : S | |L a b p| ≤ t} = patch a b 0 1 t := by
    ext p
    simp [patch,absY p]
  rw [e]
  simpa using area_patch a b 0 1 t zero_le_one ht

def core (a b n : ℝ) : Set S :=
  {p | (0 ≤ X p ∧ X p ≤ 1/16) ∧ 1/2 ≤ Y p ∧ |L a b p| ≤ 1/(16*n)}

lemma coreMeas (a b n : ℝ) : MeasurableSet (core a b n) :=
  ((measurableSet_le measurable_const contX.measurable).inter
    (measurableSet_le contX.measurable measurable_const)).inter
    ((measurableSet_le measurable_const contY.measurable).inter
      (measurableSet_le (contL a b).abs.measurable measurable_const))

lemma abs_prod_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

lemma small_z {a b x y z : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 2)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hL : |64*z-a*y+b*x| ≤ 1) :
    |z| ≤ 1/16 := by
  have h₁ := abs_le.mp (abs_prod_le ha hy)
  have h₂ := abs_le.mp (abs_prod_le hb hx)
  rw [abs_le] at hL ⊢
  constructor <;> linarith

open scoped Pointwise in
lemma core_cone {a b n : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 2) (hn : 1 ≤ n) :
    box a b 0 0 (1/32) (1/2) (3/4) (1/(64*n)) ⊆
      Ioo (0:ℝ) 1 • (Subtype.val '' core a b n : Set V) := by
  rintro u ⟨hx,hy,hu⟩
  simp only [zero_mul, sub_zero] at hy
  have hnp : 0 < n := by linarith
  have hz := abs_le.mp (small_z ha hb (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩)
    (hu.trans (by rw [div_le_iff₀ (by positivity : 0 < 64*n)]; linarith)))
  have u₁ : 1/2 ≤ ‖u‖ := by
    nlinarith [length3 u, norm_nonneg u, sq_nonneg (u 0), sq_nonneg (u 2)]
  have u₂ : ‖u‖ < 1 := by
    nlinarith [length3 u,mul_nonneg hx.1 (sub_nonneg.mpr hx.2),
      mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2),
      mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2)]
  have up : 0 < ‖u‖ := by linarith
  let p : S := ⟨‖u‖⁻¹ • u, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), inv_mul_cancel₀ up.ne']⟩
  refine ⟨‖u‖,⟨up,u₂⟩, _,⟨p,?_,rfl⟩, smul_inv_smul₀ up.ne' u⟩
  have xp : X p = u 0 / ‖u‖ := by rw [div_eq_inv_mul]; rfl
  have yp : Y p = u 1 / ‖u‖ := by rw [div_eq_inv_mul]; rfl
  have zp : Z p = u 2 / ‖u‖ := by rw [div_eq_inv_mul]; rfl
  change (0 ≤ X p ∧ X p ≤ 1/16) ∧ 1/2 ≤ Y p ∧ |L a b p| ≤ 1/(16*n)
  rw [L,xp,yp,zp, show 64*(u 2/‖u‖)-a*(u 1/‖u‖)+b*(u 0/‖u‖) =
    (64*u 2-a*u 1+b*u 0)/‖u‖ by ring, abs_div, abs_of_pos up]
  refine ⟨⟨div_nonneg hx.1 up.le, (div_le_iff₀ up).mpr (by linarith)⟩,
    (le_div_iff₀ up).mpr (by linarith), (div_le_iff₀ up).mpr (hu.trans ?_)⟩
  field_simp
  linarith

lemma core_area {a b n : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 2) (hn : 1 ≤ n) :
    1/(1000000*n) ≤ μ.real (core a b n) := by
  have hnp : 0 < n := by linarith
  have h := mul_le_mul_right (measure_mono (core_cone ha hb hn) (μ := volume)) (3:ℝ≥0∞)
  rw [← cone_area _ (coreMeas ..),volume_box _ _ _ _ _ _ _ _ (by norm_num)
    (by norm_num) (by positivity)] at h
  have h' := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by
    have : (0:ℝ) ≤ 3/4-1/2 := by norm_num
    rw [sub_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) this) (by positivity)) (by norm_num))] at h'
  apply le_trans _ h'
  field_simp
  <;> norm_num

/-  A quarter turn on any plane in three-space.  -/
open scoped RealInnerProductSpace

lemma quarterTurn (W : Submodule ℝ V) (hW : Module.finrank ℝ W = 2) :
    ∃ T : V ≃ₗᵢ[ℝ] V, ∀ u ∈ W, T u ∈ W ∧ ⟪u,T u⟫_ℝ = 0 := by
  let e : OrthonormalBasis (Fin 2) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  let v : V := (e 0 : V)
  let w : V := (e 1 : V)
  have hv : ‖v‖ = 1 := e.orthonormal.1 _
  have hw : ‖w‖ = 1 := e.orthonormal.1 _
  have hvw : ⟪v,w⟫_ℝ = 0 := e.orthonormal.inner_eq_zero (by decide : (0:Fin 2) ≠ 1)
  have hwv : ⟪w,v⟫_ℝ = 0 := by rw [real_inner_comm,hvw]
  let F := (ℝ ∙ (v - w))ᗮ.reflection
  let G := (ℝ ∙ w).reflection
  have h₁ : F v = w := Submodule.reflection_sub (hv.trans hw.symm)
  have h₂ : F w = v := by rw [← h₁]; exact Submodule.reflection_reflection _ _
  have h₃ : G w = w := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_span_singleton_self _)
  have h₄ : G v = -v := by
    simp [G,Submodule.reflection_singleton_apply,hwv]
  let T := F.trans G
  have tv : T v = w := by change G (F v) = _; rw [h₁,h₃]
  have tw : T w = -v := by change G (F w) = _; rw [h₂,h₄]
  refine ⟨T, ?_⟩
  intro u hu
  obtain ⟨a,b,he⟩ : ∃ a b : ℝ, a • v + b • w = u := by
    have he := e.sum_repr ⟨u,hu⟩
    rw [Fin.sum_univ_two] at he
    exact ⟨_, _, congrArg (fun z : W => (z:V)) he⟩
  rw [← he,map_add,map_smul,map_smul,tv,tw]
  constructor
  · exact W.add_mem (W.smul_mem _ (e 1).property) (W.smul_mem _ (W.neg_mem (e 0).property))
  · simp only [inner_add_left,inner_add_right,real_inner_smul_left, real_inner_smul_right,
      inner_neg_right,real_inner_self_eq_norm_sq,hv,hw,hvw,hwv]
    ring

def turn (T : V ≃ₗᵢ[ℝ] V) (p : S) : S :=
  ⟨T p.val, by rw [Metric.mem_sphere,dist_zero_right,T.norm_map,lengthS]⟩

lemma turnCont (T : V ≃ₗᵢ[ℝ] V) : Continuous (turn T) :=
  (T.continuous.comp continuous_subtype_val).subtype_mk _

open scoped Pointwise in
lemma turnArea (T : V ≃ₗᵢ[ℝ] V) {U : Set S} (hU : MeasurableSet U) :
    μ (turn T ⁻¹' U) = μ U := by
  rw [cone_area _ (hU.preimage (turnCont T).measurable), cone_area _ hU,
    ← T.measurePreserving.measure_preimage_emb T.toHomeomorph.measurableEmbedding
     (Ioo (0:ℝ) 1 • (Subtype.val '' U : Set V))]
  congr 2
  ext v
  constructor
  · rintro ⟨r,hr,_,⟨p,hp,rfl⟩,rfl⟩
    rw [mem_preimage,map_smul]
    exact ⟨r,hr,_,⟨turn T p,hp,rfl⟩,rfl⟩
  · rintro ⟨r,hr,_,⟨p,hp,rfl⟩,he⟩
    have e : turn T (turn T.symm p) = p := Subtype.ext (T.apply_symm_apply _)
    refine ⟨r,hr,_,⟨turn T.symm p,show turn T (turn T.symm p) ∈ U by rwa [e],rfl⟩,?_⟩
    apply T.injective
    rw [map_smul]
    change r • T (T.symm p.val) = _
    rwa [T.apply_symm_apply]

open scoped RealInnerProductSpace
open InnerProductGeometry

lemma coord_sq (u : V) : (u 1)^2 ≤ ‖u‖^2 := by
  rw [length3]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 2)]

lemma y_near {p q : S} (h : angle (p:V) (q:V) < 1/20) :
    |Y p - Y q| ≤ 1/20 := by
  have h₁ := coord_sq (p.val - q.val)
  rw [norm_sub_sq_real, lengthS,lengthS,
    ← cos_angle_mul_norm_mul_norm, lengthS,lengthS] at h₁
  change (Y p - Y q)^2 ≤ _ at h₁
  have h₀ := angle_nonneg p.val q.val
  have ht := Real.one_sub_sq_div_two_le_cos (x := angle p.val q.val)
  rw [abs_le]
  constructor <;> nlinarith

lemma belt_alt {p q p' q' : S}
    (hp : angle (p:V) (q:V) < 1/20)
    (hp' : angle (p':V) (q':V) < 1/20)
    (h : ⟪(q : V),(q' : V)⟫_ℝ = 0) : p ∈ belt ∨ p' ∈ belt := by
  have hu := coord_sq (q.val + q'.val)
  have hv := coord_sq (q.val - q'.val)
  rw [norm_add_sq_real,lengthS,lengthS,h] at hu
  rw [norm_sub_sq_real,lengthS,lengthS,h] at hv
  change (Y q + Y q')^2 ≤ _ at hu
  change (Y q - Y q')^2 ≤ _ at hv
  have hy := abs_le.mp (y_near hp)
  have hy' := abs_le.mp (y_near hp')
  have alt : |Y q| ≤ 3/4 ∨ |Y q'| ≤ 3/4 := by
    by_contra! hno
    have e : |Y q| + |Y q'| ≤ 3/2 := by
      rcases le_total 0 (Y q) with a | a
      · rw [abs_of_nonneg a]
        rcases le_total 0 (Y q') with b | b
        · rw [abs_of_nonneg b]; nlinarith
        · rw [abs_of_nonpos b]; nlinarith
      · rw [abs_of_nonpos a]
        rcases le_total 0 (Y q') with b | b
        · rw [abs_of_nonneg b]; nlinarith
        · rw [abs_of_nonpos b]; nlinarith
    linarith
  change |Y p| ≤ 4/5 ∨ |Y p'| ≤ 4/5
  rcases alt with hq|hq
  · left; exact abs_le.mpr (by have := abs_le.mp hq; constructor <;> linarith)
  · right; exact abs_le.mpr (by have := abs_le.mp hq; constructor <;> linarith)

open InnerProductGeometry

lemma tubeOpen (W : Submodule ℝ V) (r : ℝ) : IsOpen (tube 2 W r) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨q,hq,h⟩
  have hp₀ : p.val ≠ 0 := by intro he; have := lengthS p; rw [he,norm_zero] at this; norm_num at this
  have hq₀ : q.val ≠ 0 := by intro he; have := lengthS q; rw [he,norm_zero] at this; norm_num at this
  have hc : ContinuousAt (fun z : S => angle z.val q.val) p :=
    (continuousAt_angle (x := (p.val,q.val)) hp₀ hq₀).comp
      (f := fun z : S => (z.val,q.val))
      (continuous_subtype_val.continuousAt.prodMk_nhds continuousAt_const)
  exact Filter.mem_of_superset (hc (gt_mem_nhds h)) (fun z hz => ⟨q,hq,hz⟩)

lemma tube_half (W : Submodule ℝ V) (hW : Module.finrank ℝ W = 2) (r : ℝ)
    (hr : r ≤ 1/20) :
    μ (tube 2 W r) ≤ 2 * μ (belt ∩ tube 2 W r) := by
  obtain ⟨T,hT⟩ := quarterTurn W hW
  have sub : tube 2 W r ⊆ (belt ∩ tube 2 W r) ∪ (turn T ⁻¹' (belt ∩ tube 2 W r)) := by
    rintro p ⟨q,hq,h⟩
    have hh : angle (turn T p).val (turn T q).val < r := by
      rw [show angle (turn T p).val (turn T q).val = angle p.val q.val from
        T.toLinearIsometry.angle_map _ _]
      exact h
    obtain ⟨hw,ho⟩ := hT q.val hq
    rcases belt_alt (p := p) (q := q) (p' := turn T p) (q' := turn T q)
        (h.trans_le hr) (hh.trans_le hr) ho with h₁|h₂
    · exact Or.inl ⟨h₁,q,hq,h⟩
    · exact Or.inr ⟨h₂,turn T q,hw,hh⟩
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  rw [turnArea T (beltMeas.inter (tubeOpen W r).measurableSet),two_mul]

lemma belt_control : TGCC 2 (fun _ => belt) := by
  refine ⟨1/20,by norm_num,1/2,by norm_num,?_⟩
  intro W hW k hk
  have h₁ : 1 ≤ lam 2 k := by
    rw [lam,Real.one_le_sqrt]
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    norm_num
    nlinarith
  have h₂ : 1/20 * lam 2 k ^ (-(1/2:ℝ)) ≤ 1/20 :=
    mul_le_of_le_one_right (by norm_num)
      (Real.rpow_le_one_of_one_le_of_nonpos h₁ (by norm_num))
  have h := tube_half W hW _ h₂
  refine (mul_le_mul_right h (ENNReal.ofReal (1/2))).trans ?_
  rw [← mul_assoc,show ENNReal.ofReal (1/2) * 2 = 1 by
    rw [← ENNReal.ofReal_ofNat (n:=2), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num,one_mul]

/-  Homogeneous harmonic polynomials obtained by raising a null
    complex linear form to an arbitrary natural power.  -/
abbrev Poly := MvPolynomial (Fin 3) ℂ
def form (u v w : ℂ) : Poly :=
  MvPolynomial.C u * MvPolynomial.X 0 + MvPolynomial.C v * MvPolynomial.X 1 +
    MvPolynomial.C w * MvPolynomial.X 2

lemma form_hom (u v w : ℂ) : (form u v w).IsHomogeneous 1 := by
  exact (((MvPolynomial.isHomogeneous_X ℂ 0).C_mul u).add
    ((MvPolynomial.isHomogeneous_X ℂ 1).C_mul v)).add
    ((MvPolynomial.isHomogeneous_X ℂ 2).C_mul w)

open MvPolynomial in
lemma dd_form {P : Poly} {i : Fin 3} {u : ℂ} (hu : pderiv i P = C u) (k : ℕ) :
    pderiv i (pderiv i (P^k)) =
      ((k : Poly) * ((k-1:ℕ) : Poly) * P ^ (k-1-1)) * C (u^2) := by
  have hz : pderiv i (k : Poly) = 0 := by
    rw [← map_natCast (C : ℂ →+* Poly), pderiv_C]
  simp only [pderiv_pow, pderiv_mul, hu, pderiv_C, hz, map_pow]
  ring

open MvPolynomial in
lemma harmonic_form {u v w : ℂ} (h : u^2 + v^2 + w^2 = 0) (k : ℕ) :
    polyLaplacian 2 (form u v w ^ k) = 0 := by
  have h₀ : pderiv 0 (form u v w) = C u := by
    simp [form,pderiv_mul,pderiv_X, Pi.single_apply]
  have h₁ : pderiv 1 (form u v w) = C v := by
    simp [form,pderiv_mul,pderiv_X, Pi.single_apply]
  have h₂ : pderiv 2 (form u v w) = C w := by
    simp [form,pderiv_mul,pderiv_X, Pi.single_apply]
  change (∑ i : Fin 3, pderiv i (pderiv i (form u v w ^ k))) = 0
  rw [Fin.sum_univ_three,dd_form h₀,dd_form h₁,dd_form h₂,
    ← mul_add,← mul_add, ← map_add, ← map_add,h,map_zero,mul_zero]

def wave (u v w : ℂ) (k : ℕ) (p : S) : ℂ :=
  (u * X p + v * Y p + w * Z p)^k

lemma wave_eigen {u v w : ℂ} (h : u^2 + v^2 + w^2 = 0) (k : ℕ) :
    IsEigenfunction 2 k (wave u v w k) := by
  refine ⟨form u v w ^ k, ?_, harmonic_form h _, ?_⟩
  · simpa only [one_mul] using (form_hom u v w).pow k
  · intro p
    simp [form,wave,X,Y,Z]

lemma wave_cont (u v w : ℂ) (k : ℕ) : Continuous (wave u v w k) := by
  unfold wave X Y Z
  fun_prop

/-  Normal vector (b,-a,64). After division by r*s the real and
    imaginary components of the following row are an orthonormal frame.  -/
def beamU (a b r s : ℝ) : ℂ := ⟨64/r,a*b/(r*s)⟩
def beamV (r s : ℝ) : ℂ := ⟨0,r/s⟩
def beamW (a b r s : ℝ) : ℂ := ⟨-b/r,64*a/(r*s)⟩

lemma null_frame {a b r s : ℝ} (hr : 0 < r) (hs : 0 < s) (er : r^2 = 4096 + b^2)
    (es : s^2 = r^2 + a^2) :
    beamU a b r s ^ 2 + beamV r s ^ 2 + beamW a b r s ^ 2 = 0 := by
  apply Complex.ext
  · simp [beamU,beamV,beamW,pow_two]
    field_simp
    grind
  · simp [beamU,beamV,beamW,pow_two]
    field_simp
    <;> ring

lemma norm_frame {a b r s : ℝ} (hr : 0 < r) (hs : 0 < s) (er : r^2 = 4096 + b^2)
    (es : s^2 = r^2 + a^2) (p : S) :
    ‖beamU a b r s * X p + beamV r s * Y p + beamW a b r s * Z p‖ ^ 2 =
      1 - (L a b p / s) ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [beamU,beamV,beamW,L]
  field_simp
  have hu := unitS p
  grind

def kernel (s t : ℝ) := s^2 / (s^2 + t^2)
def degree (N : ℕ) := 2*(128*N)^2

lemma power_upper {x : ℝ} (hx : 0 ≤ 1 - x^2) (m : ℕ) :
    (1 - x^2)^m ≤ 1/(1 + m*x^2) := by
  rw [le_div_iff₀ (by positivity : 0 < 1 + m*x^2)]
  calc
    _ ≤ (1-x^2)^m * (1+x^2)^m :=
      mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by nlinarith : -2 ≤ x^2) m)
        (pow_nonneg hx _)
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg hx (by positivity)) (by nlinarith [sq_nonneg (x^2)])

lemma beam_decay {N : ℕ} (hN : 1 ≤ N) {s t : ℝ} (hs : 64 ≤ s) (hs' : s ≤ 128)
    (ht : 0 ≤ 1 - (t/s)^2) :
    (1 - (t/s)^2)^((128*N)^2) ≤ kernel (1/N) t := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have sp : 0 < s := by linarith
  apply (power_upper ht _).trans
  have eq : kernel (1/N) t = 1/(1+(N:ℝ)^2*t^2) := by
    unfold kernel
    field_simp
  rw [eq]
  apply one_div_le_one_div_of_le (by positivity)
  apply add_le_add_right
  push_cast
  rw [div_pow,← mul_div_assoc]
  rw [le_div_iff₀ (by positivity : 0 < s^2)]
  calc
    _ ≤ (N:ℝ)^2*t^2*128^2 := by gcongr
    _ = _ := by ring

lemma beam_peak {N : ℕ} (hN : 1 ≤ N) {s t : ℝ} (hs : 64 ≤ s)
    (ht : 0 ≤ 1 - (t/s)^2) (hc : |t| ≤ 1/(16*(N:ℝ))) :
    1/2 ≤ (1 - (t/s)^2)^((128*N)^2) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have sp : 0 < s := by linarith
  have hh : |128 * (N:ℝ) * (t/s)| ≤ 1/8 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 128*(N:ℝ)),abs_div,abs_of_pos sp]
    calc
      _ ≤ 128*(N:ℝ)*(1/(16*(N:ℝ))/64) := by gcongr
      _ = _ := by field_simp <;> ring
  rw [sub_eq_add_neg]
  apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ -((t/s)^2)) _)
  push_cast
  rw [mul_neg,← mul_pow]
  nlinarith [abs_le.mp hh]

structure Beam (N : ℕ) (a b : ℝ) where
  f : S → ℂ
  cont : Continuous f
  eigen : IsEigenfunction 2 (degree N) f
  major : ∀ p : S, ‖f p‖ ≤ kernel (1/N) (L a b p)
  minor : ∀ p ∈ core a b N, 1/2 ≤ ‖f p‖

lemma has_beam {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 2) :
    Nonempty (Beam N a b) := by
  let r := Real.sqrt (4096 + b^2)
  let s := Real.sqrt (r^2 + a^2)
  have er : r^2 = 4096 + b^2 := Real.sq_sqrt (by positivity)
  have es : s^2 = r^2 + a^2 := Real.sq_sqrt (by positivity)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs₁ : 64 ≤ s := by nlinarith [sq_nonneg a,sq_nonneg b]
  have hs₂ : s ≤ 128 := by nlinarith [abs_le.mp ha,abs_le.mp hb]
  let u := beamU a b r s
  let v := beamV r s
  let w := beamW a b r s
  let f := wave u v w (degree N)
  have he : ∀ p : S, ‖f p‖ = (1 - (L a b p/s)^2)^((128*N)^2) := by
    intro p
    unfold f wave u v w degree
    rw [norm_pow,pow_mul,norm_frame hr hs er es p]
  have hp : ∀ p : S, 0 ≤ 1 - (L a b p/s)^2 := fun p => by
    rw [← norm_frame hr hs er es p]
    positivity
  refine ⟨f,wave_cont _ _ _ _,wave_eigen (null_frame hr hs er es) _,?_,?_⟩
  · intro p
    rw [he]
    exact beam_decay hN hs₁ hs₂ (hp p)
  · intro p h
    rw [he]
    exact beam_peak hN hs₁ (hp p) h.2.2

lemma one_degree {N : ℕ} (hN : 1 ≤ N) : 1 ≤ degree N := by
  unfold degree
  exact Nat.succ_le_of_lt (by have hn : 0 < N := hN; positivity)

/-  A finite construction with radix M. The new most significant
    digit multiplies the linear form y - c*x. Adding digits in order
    of decreasing c keeps the projections separated for x positive
    and small.  -/

def slope (M j : ℕ) : ℝ := 2 - 4 * (j:ℝ) / M
def proj (a b x y : ℝ) := a*y - b*x
def side (x y : ℝ) := (0 ≤ x ∧ x ≤ 1/16) ∧ 1/2 ≤ y

lemma slope_abs {M j : ℕ} (hM : 1 ≤ M) (hj : j ≤ M) : |slope M j| ≤ 2 := by
  have pm : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h : (j:ℝ) ≤ M := by exact_mod_cast hj
  rw [slope,abs_le]
  constructor <;> field_simp <;> linarith

lemma slope_step {M : ℕ} (hM : 1 ≤ M) (j : ℕ) :
    slope M j = slope M (j+1) + 4/M := by
  unfold slope
  push_cast
  ring

lemma slope_net {M : ℕ} (hM : 1 ≤ M) {t : ℝ} (ht : |t| ≤ 2) :
    ∃ j : Fin M, |t - slope M (j.val+1)| ≤ 4/M := by
  have pm : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  obtain ⟨lo,hi⟩ := abs_le.mp ht
  have aux : ∀ r : ℕ, r < M → slope M (r+1) ≤ t →
      ∃ j : Fin M, |t - slope M (j.val+1)| ≤ 4/M := by
    intro r
    induction r with
    | zero =>
      intro h₀ h₁
      have h₂ := slope_step hM 0
      rw [show slope M 0 = 2 by simp [slope]] at h₂
      refine ⟨⟨0,h₀⟩,?_⟩
      change |t - slope M (0+1)| ≤ 4/M
      rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
      linarith
    | succ r ih =>
      intro h₀ h₁
      by_cases he : slope M (r+1) ≤ t
      · exact ih (by omega) he
      refine ⟨⟨r+1,h₀⟩,?_⟩
      change |t - slope M (r+1+1)| ≤ 4/M
      rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
      linarith [slope_step hM (r+1)]
  apply aux (M-1) (by omega)
  rw [Nat.sub_add_cancel hM,slope,mul_div_cancel_right₀ _ pm.ne']
  linarith

lemma side_pos {x y c : ℝ} (hp : side x y) (hc : |c| ≤ 2) : 1/4 ≤ y-c*x := by
  unfold side at hp
  have h : c*x ≤ 2*x := mul_le_mul_of_nonneg_right (abs_le.mp hc).2 hp.1.1
  linarith

def nextCoef {M n : ℕ} (z : ℝ) (a : Fin n → ℝ) (i : Fin (M*n)) : ℝ :=
  let d : Fin M × Fin n := finProdFinEquiv.symm i
  ((d.1.val:ℝ) * z + a d.2) / M

lemma next_eval {M n : ℕ} (z : ℝ) (a : Fin n → ℝ) (i : Fin M) (j : Fin n) :
    nextCoef (M:=M) z a (finProdFinEquiv (i,j)) = ((i.val:ℝ) * z + a j) / M := by
  simp [nextCoef]

lemma digit_bound {M : ℕ} (d : Fin M) : (d.val:ℝ) + 1 ≤ M := by
  exact_mod_cast d.isLt

lemma next_abs {M n : ℕ} (hM : 1 ≤ M) {z R : ℝ} {a : Fin n → ℝ}
    (hz : |z| ≤ R) (ha : ∀ i, |a i| ≤ R) (i : Fin (M*n)) : |nextCoef z a i| ≤ R := by
  have pm : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  obtain ⟨⟨d,j⟩,rfl⟩ := (finProdFinEquiv (m:=M) (n:=n)).surjective i
  rw [next_eval,abs_div,abs_of_pos pm,div_le_iff₀ pm]
  calc
    _ ≤ |(d.val:ℝ)*z| + |a j| := abs_add_le _ _
    _ ≤ d.val * R + R := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]; gcongr; exact ha _
    _ ≤ _ := by nlinarith [digit_bound d, (abs_nonneg _).trans hz]

lemma next_proj {M n : ℕ} (a b : Fin n → ℝ) (c x y : ℝ) (d : Fin M) (j : Fin n) :
    proj (nextCoef (M:=M) 1 a (finProdFinEquiv (d,j)))
      (nextCoef (M:=M) c b (finProdFinEquiv (d,j))) x y =
      (d.val * (y-c*x) + proj (a j) (b j) x y)/M := by
  rw [next_eval,next_eval]
  unfold proj
  ring

def separated {n : ℕ} (c : ℝ) (a b : Fin n → ℝ) :=
  ∀ x y : ℝ, side x y →
    (∀ i, 0 ≤ proj (a i) (b i) x y ∧ proj (a i) (b i) x y ≤ (y-c*x)*(1-1/(n:ℝ))) ∧
    ∀ i j, i ≠ j → 1/(4*(n:ℝ)) ≤ |proj (a i) (b i) x y - proj (a j) (b j) x y|

lemma gap_digit {M n : ℕ} {u v w : ℝ} (hn : 1 ≤ n) (hu : 1/4 ≤ u)
    (hv : v ≤ u*(1-1/(n:ℝ))) (hw : 0 ≤ w) {d e : Fin M} (hd : d < e) :
    1/(4*(n:ℝ)) ≤ (e.val*u + w) - (d.val*u+v) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hde : (d.val:ℝ)+1 ≤ e.val := by exact_mod_cast hd
  have h₁ : 1/(4*(n:ℝ)) ≤ u * (1/(n:ℝ)) := by field_simp; linarith
  nlinarith [mul_le_mul_of_nonneg_right hde (show 0 ≤ u by linarith)]

lemma next_separated {M n : ℕ} {a b : Fin n → ℝ} {c c' : ℝ}
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hc : |c| ≤ 2) (hle : c ≤ c')
    (ha : separated c' a b) :
    separated c (nextCoef (M:=M) 1 a) (nextCoef (M:=M) c b) := by
  have pm : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have pn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  intro x y hp
  obtain ⟨h,hsep⟩ := ha x y hp
  have h₀ := side_pos hp hc
  have h₁ : 0 ≤ y-c*x := by linarith
  have h₂ (i : Fin n) : proj (a i) (b i) x y ≤ (y-c*x)*(1-1/(n:ℝ)) := by
    refine (h i).2.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hle hp.1.1) _) ?_)
    exact sub_nonneg.mpr ((div_le_iff₀ pn).mpr (by simpa using (show 1 ≤ (n:ℝ) by exact_mod_cast hn)))
  constructor
  · intro i
    obtain ⟨⟨d,j⟩,rfl⟩ := (finProdFinEquiv (m:=M) (n:=n)).surjective i
    rw [next_proj,Nat.cast_mul]
    refine ⟨div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) h₁) (h j).1) pm.le, ?_⟩
    calc
      _ ≤ (d.val*(y-c*x)+(y-c*x)*(1-1/(n:ℝ)))/M :=
        div_le_div_of_nonneg_right (by linarith [h₂ j]) pm.le
      _ ≤ ((M-1:ℝ)*(y-c*x)+(y-c*x)*(1-1/(n:ℝ)))/M := by
        apply div_le_div_of_nonneg_right _ pm.le
        exact add_le_add_left (mul_le_mul_of_nonneg_right (by linarith [digit_bound d]) h₁) _
      _ = _ := by field_simp; ring
  · intro i j hij
    obtain ⟨⟨d,k⟩,rfl⟩ := (finProdFinEquiv (m:=M) (n:=n)).surjective i
    obtain ⟨⟨e,l⟩,rfl⟩ := (finProdFinEquiv (m:=M) (n:=n)).surjective j
    rw [next_proj,next_proj,Nat.cast_mul,← sub_div,abs_div,abs_of_pos pm,
        show 1/(4*((M:ℝ)*n)) = 1/(4*(n:ℝ))/M by ring]
    apply div_le_div_of_nonneg_right _ pm.le
    rcases lt_trichotomy d e with hde | rfl | hde
    · rw [abs_sub_comm]
      exact (gap_digit hn h₀ (h₂ k) (h l).1 hde).trans (le_abs_self _)
    · rw [add_sub_add_left_eq_sub]
      exact hsep k l (by intro hk; apply hij; rw [hk])
    · exact (gap_digit hn h₀ (h₂ l) (h k).1 hde).trans (le_abs_self _)

/-  Each angular subdivision has k representatives. In its sector all
    the projected centres lie within 8/(M*k) of one representative.  -/

def clustered (M : ℕ) {n : ℕ} (c : ℝ) (a b : Fin n → ℝ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ M * k ≤ n ∧ ∃ A B : Fin k → ℝ,
    ∀ i, ∃ j, ∀ p : S, |Y p-c*X p| ≤ 4/M →
      |proj (a i) (b i) (X p) (Y p) - proj (A j) (B j) (X p) (Y p)| ≤ 8/(M*(k:ℝ))

lemma first_group {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) (c : ℝ)
    {a b : Fin n → ℝ} (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 2) :
    clustered M c (nextCoef (M:=M) 1 a) (nextCoef (M:=M) c b) := by
  have pm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  refine ⟨1,le_rfl,Nat.mul_le_mul_left M hn,fun _ => 0,fun _ => 0,?_⟩
  intro i
  obtain ⟨⟨d,j⟩,rfl⟩ := (finProdFinEquiv (m:=M) (n:=n)).surjective i
  refine ⟨0,?_⟩
  intro p hp
  rw [next_proj,show proj 0 0 (X p) (Y p) = 0 by simp [proj],
    sub_zero,abs_div,abs_of_pos pm,Nat.cast_one,mul_one]
  apply div_le_div_of_nonneg_right _ pm.le
  have hu : |(d.val:ℝ)*(Y p - c*X p)| ≤ 4 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul (by linarith [digit_bound d] : (d.val:ℝ) ≤ M)
      hp (abs_nonneg _) pm.le).trans_eq (mul_div_cancel₀ _ pm.ne')
  refine (abs_add_le _ _).trans ?_
  have hv := abs_sub (a j * Y p) (b j * X p)
  unfold proj
  linarith [abs_prod_le (ha j) (absY p), abs_prod_le (hb j) (absX p)]

lemma lift_group {M n : ℕ} {a b : Fin n → ℝ} {c : ℝ}
    (hM : 1 ≤ M) (c₀ : ℝ) (h : clustered M c a b) :
    clustered M c (nextCoef (M:=M) 1 a) (nextCoef (M:=M) c₀ b) := by
  have pm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  obtain ⟨k,hk,hkn,A,B,hrep⟩ := h
  refine ⟨M*k,Nat.mul_pos hM hk,?_,nextCoef 1 A,nextCoef c₀ B,?_⟩
  · exact Nat.mul_le_mul_left M hkn
  intro i
  obtain ⟨⟨d,j⟩,rfl⟩ := (finProdFinEquiv (m:=M) (n:=n)).surjective i
  obtain ⟨r,hr⟩ := hrep j
  refine ⟨finProdFinEquiv (d,r),?_⟩
  intro p hp
  rw [next_proj,next_proj,← sub_div,add_sub_add_left_eq_sub,
    abs_div,abs_of_pos pm,Nat.cast_mul]
  exact (div_le_div_of_nonneg_right (hr p hp) pm.le).trans_eq (by ring)

lemma make_grid (M : ℕ) (hM : 1 ≤ M) (r : ℕ) (hr : r ≤ M) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ a b : Fin n → ℝ, (∀ i, |a i| ≤ 1) ∧ (∀ i, |b i| ≤ 2) ∧
      separated (slope M r) a b ∧
      ∀ j : ℕ, j < r → clustered M (slope M (j+1)) a b := by
  induction r with
  | zero =>
    refine ⟨1,le_rfl,fun _ => 0, fun _ => 0,by simp,by norm_num,?_,by simp⟩
    intro x y _
    refine ⟨by simp [proj],fun i j h => (h (Subsingleton.elim ..)).elim⟩
  | succ r ih =>
    obtain ⟨n,hn,a,b,ha,hb,hs,hg⟩ := ih (by omega)
    let c := slope M (r+1)
    have hc : |c| ≤ 2 := slope_abs hM hr
    have hl : c ≤ slope M r := by
      rw [slope_step hM r]
      exact le_add_of_nonneg_right (by positivity)
    refine ⟨M*n,Nat.mul_pos hM hn,nextCoef 1 a,nextCoef c b, next_abs hM (by norm_num) ha,
      next_abs hM hc hb, next_separated hM hn hc hl hs,?_⟩
    intro j hj
    by_cases he : j = r
    · subst j; exact first_group hM hn c ha hb
    · exact lift_group hM c (hg _ (by omega))

structure Grid (M n : ℕ) where
  mn : M ≤ n
  a : Fin n → ℝ
  b : Fin n → ℝ
  ha : ∀ i, |a i| ≤ 1
  hb : ∀ i, |b i| ≤ 2
  hs : separated (slope M M) a b
  hc : ∀ j : Fin M, clustered M (slope M (j.val+1)) a b

lemma grid_exists (M : ℕ) (hM : 1 ≤ M) : ∃ n, Nonempty (Grid M n) := by
  obtain ⟨n,hn,a,b,ha,hb,hs,hg⟩ := make_grid M hM M le_rfl
  have hm : M ≤ n := by
    obtain ⟨k,hk,hkn,_⟩ := hg 0 hM
    exact (show M ≤ M*k by simpa using Nat.mul_le_mul_left M hk).trans hkn
  exact ⟨n,⟨hm,a,b,ha,hb,hs,fun j => hg _ j.isLt⟩⟩

lemma cores_disjoint {M n : ℕ} (hM : 1 ≤ M) (g : Grid M n) :
    Pairwise (fun i j => Disjoint (core (g.a i) (g.b i) n) (core (g.a j) (g.b j) n)) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hM.trans g.mn)
  intro i j h
  rw [Set.disjoint_left]
  intro p hi hj
  have hsep := (g.hs (X p) (Y p) ⟨hi.1,hi.2.1⟩).2 i j h
  have hex : proj (g.a i) (g.b i) (X p) (Y p) - proj (g.a j) (g.b j) (X p) (Y p)
       = L (g.a j) (g.b j) p - L (g.a i) (g.b i) p := by unfold proj L; ring
  rw [hex] at hsep
  have h₁ := hsep.trans ((abs_sub _ _).trans (add_le_add hj.2.2 hi.2.2))
  field_simp at h₁
  <;> norm_num at h₁

lemma cover_sector {M n : ℕ} (hM : 1 ≤ M) {a b : Fin n → ℝ} {c : ℝ}
    (hs : clustered M c a b) {q : ℝ} (hq : 0 ≤ q) :
    ∃ U : Set S, MeasurableSet U ∧ μ.real U ≤ 4*(8+q)/(M:ℝ)^2 ∧
      ∀ p : S, |Y p-c*X p| ≤ 4/M → ∀ i, |L (a i) (b i) p| ≤ q/n → p ∈ U := by
  obtain ⟨k,hk,hkn,A,B,hrep⟩ := hs
  have pm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M from hM)
  have pk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  have hmn : (M:ℝ)*k ≤ n := by exact_mod_cast hkn
  let t := (8+q)/(M*(k:ℝ))
  let D := fun j => patch (A j) (B j) c (4/M) t
  refine ⟨⋃ j, D j, MeasurableSet.iUnion (fun j => patchMeas ..), ?_, ?_⟩
  · refine (measureReal_iUnion_fintype_le D).trans ?_
    calc
      _ ≤ ∑ _ : Fin k, (4/M)*t := Finset.sum_le_sum (fun j _ =>
          area_patch _ _ _ _ _ (by positivity) (by unfold t; positivity))
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,t]
        field_simp
  intro p hp i hi
  obtain ⟨j,hj⟩ := hrep i
  refine mem_iUnion.mpr ⟨j,hp,?_⟩
  have e : L (A j) (B j) p = L (a i) (b i) p +
      (proj (a i) (b i) (X p) (Y p) - proj (A j) (B j) (X p) (Y p)) := by
    unfold L proj
    ring
  rw [e]
  have hdiv := div_le_div_of_nonneg_left hq (by positivity) hmn
  refine (abs_add_le _ _).trans ((add_le_add (hi.trans hdiv) (hj p hp)).trans ?_)
  unfold t
  rw [← add_div,add_comm]

lemma belt_sector {M : ℕ} (hM : 1 ≤ M) {p : S} (hp : p ∈ belt) (hz : |Z p| ≤ 1/16) :
    ∃ j : Fin M, |Y p-slope M (j.val+1) * X p| ≤ 4/M := by
  change |Y p| ≤ 4/5 at hp
  have hx : 1/2 ≤ |X p| := by
    nlinarith [unitS p, abs_le.mp hp,abs_le.mp hz,sq_abs (X p),abs_nonneg (X p)]
  have hx₀ : 0 < |X p| := by linarith
  have hxy : |Y p / X p| ≤ 2 := by
    rw [abs_div,div_le_iff₀ hx₀]
    linarith
  obtain ⟨j,hj⟩ := slope_net hM hxy
  refine ⟨j,?_⟩
  rw [← div_mul_cancel₀ (Y p) (abs_pos.mp hx₀),← sub_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (absX p)).trans hj

lemma cover_grid {M n : ℕ} (hM : 1 ≤ M) (g : Grid M n)
    {q : ℝ} (hq : 0 ≤ q) (hqm : q ≤ M) :
    ∃ U : Set S, MeasurableSet U ∧ μ.real U ≤ 4*(8+q)/M ∧
      ∀ p ∈ belt \ U, ∀ i, q/n < |L (g.a i) (g.b i) p| := by
  have pm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M from hM)
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hM.trans g.mn)
  have hmn : (M:ℝ) ≤ n := by exact_mod_cast g.mn
  choose U hU hv hcov using fun j => cover_sector hM (g.hc j) hq
  refine ⟨⋃ j, U j, MeasurableSet.iUnion hU, ?_, ?_⟩
  · refine (measureReal_iUnion_fintype_le U).trans ?_
    calc
      _ ≤ ∑ _ : Fin M, 4*(8+q)/(M:ℝ)^2 := Finset.sum_le_sum (fun j _ => hv j)
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        field_simp
  rintro p ⟨hp,hp'⟩ i
  by_contra! hi
  have hz := small_z (g.ha i) (g.hb i) (absX p) (absY p)
    (hi.trans ((div_le_iff₀ pn).mpr (by linarith)))
  obtain ⟨j,hj⟩ := belt_sector hM hp hz
  exact hp' (mem_iUnion.mpr ⟨j,hcov j p hj i hi⟩)

/-  Integrate the beam majorant without using special functions.  -/

lemma int_cont {f : S → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma kernel_le_one {s : ℝ} (hs : 0 < s) (t : ℝ) : kernel s t ≤ 1 := by
  unfold kernel
  rw [div_le_iff₀ (by positivity : 0 < s^2 + t^2)]
  nlinarith

lemma kernel_int {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    Integrable (fun p => kernel s (L a b p)) μ := by
  apply int_cont
  unfold kernel
  exact continuous_const.div (continuous_const.add ((contL a b).pow 2))
    (fun p => by dsimp; positivity)

lemma kernel_shrink {s t : ℝ} (hs : 0 < s) (ht : 2*s < |t|) :
    kernel s t ≤ (2/5)*kernel (2*s) t := by
  have hu := mul_self_le_mul_self (by positivity) ht.le
  rw [← pow_two |t|,sq_abs] at hu
  unfold kernel
  field_simp
  nlinarith

def mass (a b s : ℝ) := ∫ p, kernel s (L a b p) ∂μ

lemma mass_step (a b : ℝ) {s : ℝ} (hs : 0 < s) :
    mass a b s ≤ 2*s + (2/5)*mass a b (2*s) := by
  let D := {p | |L a b p| ≤ 2*s}
  have hd : MeasurableSet D := measurableSet_le (contL a b).abs.measurable measurable_const
  have hi : Integrable (D.indicator (1 : S → ℝ)) μ :=
    (integrable_const _).indicator hd
  have hj := (kernel_int (s:=2*s) (by positivity) a b).const_mul (2/5)
  calc
    _ ≤ ∫ p, D.indicator (1 : S → ℝ) p + (2/5)*kernel (2*s) (L a b p) ∂μ := by
      refine integral_mono (kernel_int hs a b) (hi.add hj) ?_
      intro p
      change kernel s (L a b p) ≤ D.indicator (1 : S → ℝ) p + (2/5)*kernel (2*s) (L a b p)
      by_cases h : p ∈ D
      · rw [indicator_of_mem h,Pi.one_apply]
        exact (kernel_le_one hs _).trans (le_add_of_nonneg_right (by unfold kernel; positivity))
      · rw [indicator_of_notMem h,zero_add]
        exact kernel_shrink hs (lt_of_not_ge h)
    _ ≤ _ := by
      rw [integral_add hi hj,integral_indicator_one hd, integral_const_mul]
      exact add_le_add_left (area_strip a b _ (by positivity)) _

lemma mass_bound (a b : ℝ) {s : ℝ} (hs : 0 < s) : mass a b s ≤ 10*s := by
  have aux (j : ℕ) (r : ℝ) (hr : 0 < r) :
      mass a b r ≤ 10*r + (2/5)^j * μ.real univ := by
    induction j generalizing r with
    | zero =>
      have h : mass a b r ≤ ∫ _ : S, (1:ℝ) ∂μ :=
        integral_mono (kernel_int hr _ _) (integrable_const _) (fun p => kernel_le_one hr _)
      rw [integral_const,smul_eq_mul,mul_one] at h
      simpa only [pow_zero,one_mul] using h.trans (le_add_of_nonneg_left
        (by positivity : 0 ≤ 10*r))
    | succ j ih =>
      have h := ih (2*r) (by positivity)
      rw [pow_succ]
      linarith [mass_step a b hr]
  have ht : Tendsto (fun j : ℕ => 10*s+(2/5)^j*μ.real univ) atTop (𝓝 (10*s)) := by
    simpa using (tendsto_const_nhds (x:=10*s) (f:=atTop)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2/5)
        (by norm_num)).mul_const (μ.real univ))
  exact ge_of_tendsto ht (Eventually.of_forall fun j => aux j s hs)

lemma beam_one {N : ℕ} {a b : ℝ} (hn : 1 ≤ N) (B : Beam N a b) (p : S) :
    ‖B.f p‖ ≤ 1 := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hn)
  exact (B.major p).trans (kernel_le_one (by positivity) _)

lemma beam_tail {N : ℕ} {a b q : ℝ} (hn : 1 ≤ N) (B : Beam N a b) (p : S)
    (hq : 0 < q) (h : q/N < |L a b p|) : ‖B.f p‖ ≤ 1/q^2 := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hn)
  apply (B.major p).trans
  have he : (q/N)^2 ≤ (L a b p)^2 := by
    rw [← sq_abs (L a b p)]
    gcongr
  unfold kernel
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul,show (1/(N:ℝ))^2*q^2 = (q/N)^2 by ring]
  nlinarith [sq_nonneg (1/(N:ℝ))]

lemma cost {N : ℕ} (hn : 1 ≤ N) {a b : Fin N → ℝ} (B : ∀ i, Beam N (a i) (b i)) :
    (∫ p, ∑ i, ‖(B i).f p‖ ∂μ) ≤ 10 := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hn)
  rw [integral_finsetSum _ (fun i _ => int_cont (B i).cont.norm)]
  calc
    _ ≤ ∑ _ : Fin N, 10*(1/(N:ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      exact (integral_mono (int_cont (B i).cont.norm) (kernel_int (s:=1/(N:ℝ))
        (by positivity) (a i) (b i)) (B i).major).trans (mass_bound _ _ (by positivity))
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp

/-  Finite averages. Changing one sign pairs the terms giving
    the L¹ lower bound and the exact mean square identity.  -/

abbrev Signs (n : ℕ) := Fin n → Bool
def signed (e : Bool) (x : ℂ) := if e then x else -x
def total {n : ℕ} (x : Fin n → ℂ) (e : Signs n) := ∑ i, signed (e i) (x i)
def mean {n : ℕ} (F : Signs n → ℝ) :=
  (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ e, F e

lemma card_pos (n : ℕ) : 0 < (Fintype.card (Signs n) : ℝ) := by
  exact_mod_cast Fintype.card_pos

lemma mean_const {n : ℕ} (x : ℝ) : mean (fun _ : Signs n => x) = x := by
  simp only [mean,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (card_pos n).ne']

lemma mean_mono {n : ℕ} {F G : Signs n → ℝ} (h : ∀ e, F e ≤ G e) : mean F ≤ mean G :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => h i)) (by positivity)

lemma mean_add {n : ℕ} (F G : Signs n → ℝ) :
    mean (fun e => F e + G e) = mean F + mean G := by
  simp only [mean,Finset.sum_add_distrib,mul_add]

lemma mean_mul {n : ℕ} (a : ℝ) (F : Signs n → ℝ) :
    mean (fun e => a * F e) = a * mean F := by
  simp only [mean,← Finset.mul_sum]
  ring

def flipAt {n : ℕ} (i : Fin n) : Equiv.Perm (Signs n) where
  toFun e j := if j = i then !(e j) else e j
  invFun e j := if j = i then !(e j) else e j
  left_inv e := by funext j; by_cases h : j = i <;> simp [h]
  right_inv e := by funext j; by_cases h : j = i <;> simp [h]

lemma mean_flip {n : ℕ} (i : Fin n) (F : Signs n → ℝ) :
    mean (fun e => F (flipAt i e)) = mean F := by
  rw [mean,mean,Equiv.sum_comp (flipAt i) F]

lemma sign_flip {n : ℕ} (i : Fin n) (e : Signs n) (u : ℂ) :
    signed (flipAt i e i) u = -signed (e i) u := by
  change signed (if i = i then !(e i) else e i) u = _
  cases h : e i <;> simp [signed,h]

lemma sign_norm (b : Bool) (u : ℂ) : ‖signed b u‖ = ‖u‖ := by
  cases b <;> simp [signed]

lemma total_diff {n : ℕ} (x : Fin n → ℂ) (i : Fin n) (e : Signs n) :
    total x e - total x (flipAt i e) =
      signed (e i) (x i) + signed (e i) (x i) := by
  rw [total,total,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · rw [sign_flip,sub_neg_eq_add]
  · intro j _ h
    have he : flipAt i e j = e j := if_neg h
    rw [he, sub_self]
  · simp

def absMean {n : ℕ} (x : Fin n → ℂ) := mean (fun e => ‖total x e‖)

lemma lower_mean {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    ‖x i‖ ≤ absMean x := by
  have h (e : Signs n) : 2 * ‖x i‖ ≤ ‖total x e‖ + ‖total x (flipAt i e)‖ := by
    have z := norm_sub_le (total x e) (total x (flipAt i e))
    rw [total_diff,← two_smul ℝ,norm_smul,sign_norm,Real.norm_eq_abs,abs_of_pos
      (by norm_num : (0:ℝ) < 2)] at z
    exact z
  have hh := mean_mono h
  rw [mean_const, mean_add, mean_flip i (fun e => ‖total x e‖)] at hh
  unfold absMean
  linarith

open scoped RealInnerProductSpace

lemma one_term {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    mean (fun e : Signs n => ⟪signed (e i) (x i), total x e⟫_ℝ) = ‖x i‖^2 := by
  let F (e : Signs n) := ⟪signed (e i) (x i), total x e⟫_ℝ
  have h : (fun e => F e + F (flipAt i e)) = (fun _ : Signs n => ‖x i‖^2 + ‖x i‖^2) := by
    funext e
    unfold F
    rw [sign_flip,inner_neg_left,← sub_eq_add_neg,← inner_sub_right,total_diff,inner_add_right,
        real_inner_self_eq_norm_sq,sign_norm]
  have e := congrArg mean h
  rw [mean_add,mean_flip,mean_const] at e
  change mean F = _
  linarith

lemma avg_sq {n : ℕ} (x : Fin n → ℂ) :
    mean (fun e => ‖total x e‖^2) = ∑ i, ‖x i‖^2 := by
  have h (e : Signs n) : ‖total x e‖^2 =
      ∑ i, ⟪signed (e i) (x i), total x e⟫_ℝ := by
    rw [← sum_inner]
    exact (real_inner_self_eq_norm_sq (total x e)).symm
  simp only [mean,h]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => one_term x i)

lemma quadratic_mean {n : ℕ} (x : Fin n → ℂ) {t : ℝ} (ht : 0 < t) :
    absMean x ≤ t + (1/t)*∑ i, ‖x i‖^2 := by
  have h (e : Signs n) : ‖total x e‖ ≤ t + (1/t)*‖total x e‖^2 := by
    field_simp
    nlinarith [sq_nonneg (t - ‖total x e‖)]
  have hu := mean_mono h
  rw [mean_add,mean_const,mean_mul,avg_sq] at hu
  exact hu

lemma upper_mean {n : ℕ} (x : Fin n → ℂ) {t : ℝ} (ht : 0 < t)
    (hx : ∀ i, ‖x i‖ ≤ t^2) : absMean x ≤ t + t * ∑ i, ‖x i‖ := by
  have hu := quadratic_mean x ht
  refine hu.trans (add_le_add_right ?_ _)
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (hx i) (norm_nonneg (x i))]

lemma upper_scaled {n : ℕ} (x : Fin n → ℂ) {t : ℝ} (ht : 0 < t)
    (hx : ∀ i, ‖x i‖ ≤ 1) : absMean x ≤ t + (1/t) * ∑ i, ‖x i‖ := by
  have hu := quadratic_mean x ht
  refine hu.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
  exact Finset.sum_le_sum fun i _ => by nlinarith [hx i,norm_nonneg (x i)]

lemma eigen_zero (k : ℕ) : IsEigenfunction 2 k (fun _ => 0) := by
  exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, by simp [polyLaplacian], by simp⟩

lemma eigen_add {k : ℕ} {f g : S → ℂ} (hf : IsEigenfunction 2 k f)
    (hg : IsEigenfunction 2 k g) : IsEigenfunction 2 k (fun p => f p + g p) := by
  obtain ⟨P,hP,p₀,p₁⟩ := hf
  obtain ⟨Q,hQ,q₀,q₁⟩ := hg
  refine ⟨P+Q,hP.add hQ,?_,fun p => ?_⟩
  · unfold polyLaplacian at *
    rw [show (∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i (P+Q))) =
        (∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) +
        (∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i Q)) by
          simp only [map_add,Finset.sum_add_distrib],p₀,q₀,add_zero]
  · simp only [p₁,q₁,map_add]

lemma eigen_signed {k : ℕ} {f : S → ℂ} (hf : IsEigenfunction 2 k f) (e : Bool) :
    IsEigenfunction 2 k (fun p => signed e (f p)) := by
  cases e with
  | true => simpa [signed] using hf
  | false =>
    obtain ⟨P,hP,p₀,p₁⟩ := hf
    refine ⟨-P,hP.neg,?_,fun p => ?_⟩
    · unfold polyLaplacian at *
      simp only [map_neg,Finset.sum_neg_distrib,p₀,neg_zero]
    · simp [signed,p₁]

lemma eigen_mix {n k : ℕ} {f : Fin n → S → ℂ} (hf : ∀ i, IsEigenfunction 2 k (f i))
    (e : Signs n) : IsEigenfunction 2 k (fun p => total (fun i => f i p) e) := by
  have h (s : Finset (Fin n)) : IsEigenfunction 2 k (fun p => ∑ i ∈ s, signed (e i) (f i p)) := by
    induction s using Finset.induction_on with
    | empty => simpa using eigen_zero k
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact eigen_add (eigen_signed (hf i) _) ih
  exact h Finset.univ

def meanField {n : ℕ} (f : Fin n → S → ℂ) (p : S) := absMean (fun i => f i p)

lemma mix_cont {n : ℕ} {f : Fin n → S → ℂ} (hf : ∀ i, Continuous (f i)) (e : Signs n) :
    Continuous (fun p => ‖total (fun i => f i p) e‖) := by
  unfold total
  apply Continuous.norm
  apply continuous_finsetSum
  intro i _
  cases h : e i
  · simp only [signed,Bool.false_eq_true,if_false]
    exact (hf i).neg
  · simpa only [signed,if_true] using hf i

lemma field_cont {n : ℕ} {f : Fin n → S → ℂ} (hf : ∀ i, Continuous (f i)) :
    Continuous (meanField f) := by
  unfold meanField absMean mean
  exact continuous_const.mul (continuous_finsetSum _ (fun e _ => mix_cont hf e))

def Observed (C : ℝ) :=
  ∀ k : ℕ, 1 ≤ k → ∀ f : S → ℂ, IsEigenfunction 2 k f →
    C * ∫ p, ‖f p‖ ∂μ ≤ ∫ p in belt, ‖f p‖ ∂μ

lemma mean_integral {n : ℕ} {f : Fin n → S → ℂ}
    (hc : ∀ i, Continuous (f i)) (ν : Measure S) [IsFiniteMeasure ν] :
    (∫ p, meanField f p ∂ν) =
    mean (fun e => ∫ p, ‖total (fun i => f i p) e‖ ∂ν) := by
  unfold meanField absMean mean
  have hi (e : Signs n) : Integrable (fun p => ‖total (fun i => f i p) e‖) ν :=
    (mix_cont hc e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_const_mul,integral_finsetSum _ (fun e _ => hi e)]

lemma mean_observed {C : ℝ} (h : Observed C) {k n : ℕ} (hk : 1 ≤ k)
    {f : Fin n → S → ℂ} (hf : ∀ i, IsEigenfunction 2 k (f i))
    (hc : ∀ i, Continuous (f i)) :
    C * ∫ p, meanField f p ∂μ ≤ ∫ p in belt, meanField f p ∂μ := by
  rw [mean_integral hc,mean_integral hc, ← mean_mul]
  exact mean_mono (fun e => h k hk _ (eigen_mix hf e))

lemma mean_nonneg {n : ℕ} (f : Fin n → S → ℂ) (p : S) :
    0 ≤ meanField f p := by
  unfold meanField absMean mean
  positivity

lemma LS_gives_obs (h : IsLpLogvinenkoSeredaEigen 2 1 (fun _ => belt)) :
    ∃ C : ℝ, 0 < C ∧ Observed C := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun k hk f hf => ?_⟩
  simpa only [Real.rpow_one] using h k hk f hf

/-  The average global mass stays uniformly positive.  -/

lemma below_point {M n : ℕ} (hM : 1 ≤ M) (g : Grid M n)
    (B : ∀ i, Beam n (g.a i) (g.b i)) (p : S) :
    ∑ i, (core (g.a i) (g.b i) n).indicator (1 : S → ℝ) p ≤
      2 * meanField (fun i => (B i).f) p := by
  by_cases h : ∃ i, p ∈ core (g.a i) (g.b i) n
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single i]
    · rw [indicator_of_mem hi,Pi.one_apply]
      have he : ‖(B i).f p‖ ≤ meanField (fun i => (B i).f) p :=
        lower_mean (fun j => (B j).f p) i
      linarith [(B i).minor p hi]
    · intro j _ hji
      exact indicator_of_notMem (Set.disjoint_left.mp (cores_disjoint hM g hji.symm) hi) _
    · simp
  · push Not at h
    rw [Finset.sum_eq_zero (fun i _ => indicator_of_notMem (h i) _)]
    exact mul_nonneg (by norm_num) (mean_nonneg _ _)

lemma below {M n : ℕ} (hM : 1 ≤ M) (g : Grid M n)
    (B : ∀ i, Beam n (g.a i) (g.b i)) :
    1/2000000 ≤ ∫ p, meanField (fun i => (B i).f) p ∂μ := by
  have hn := hM.trans g.mn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hi (i : Fin n) : Integrable ((core (g.a i) (g.b i) n).indicator (1 : S → ℝ)) μ :=
    (integrable_const _).indicator (coreMeas ..)
  have hh := int_cont (field_cont (fun i => (B i).cont))
  have hl : 1/1000000 ≤ ∫ p, ∑ i, (core (g.a i) (g.b i) n).indicator (1 : S → ℝ) p ∂μ := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    calc
      _ = ∑ _ : Fin n, 1/(1000000*(n:ℝ)) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        field_simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => by
        rw [integral_indicator_one (coreMeas ..)]
        exact core_area (g.ha i) (g.hb i) (by exact_mod_cast hn))
  have hx : 1/1000000 ≤ ∫ p, 2 * meanField (fun i => (B i).f) p ∂μ :=
    hl.trans (integral_mono (integrable_finsetSum _ (fun i _ => hi i)) (hh.const_mul 2)
      (below_point hM g B))
  rw [integral_const_mul] at hx
  linarith

/-  The same finite average on the belt is small. On the exceptional
    set use the quadratic bound with parameter q. Off that set every
    term is small so the reciprocal parameter is available.  -/

def majorant {n : ℕ} (f : Fin n → S → ℂ) (q : ℝ) (U : Set S) (p : S) :=
  1/q + q * U.indicator (1 : S → ℝ) p + (1/q) * ∑ i, ‖f i p‖

lemma above_point {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ℝ} (B : ∀ i, Beam n (a i) (b i))
    {q : ℝ} (hq : 0 < q) {U : Set S}
    (hu : ∀ p ∈ belt \ U, ∀ i, q/n < |L (a i) (b i) p|) (p : S) (hp : p ∈ belt) :
    meanField (fun i => (B i).f) p ≤ majorant (fun i => (B i).f) q U p := by
  unfold meanField majorant
  by_cases he : p ∈ U
  · rw [indicator_of_mem he,Pi.one_apply,mul_one]
    refine (upper_scaled _ hq (fun i => beam_one hn (B i) p)).trans ?_
    exact add_le_add_left (le_add_of_nonneg_left (by positivity)) _
  · rw [indicator_of_notMem he, mul_zero,add_zero]
    apply upper_mean _ (by positivity)
    intro i
    rw [div_pow,one_pow]
    exact beam_tail hn (B i) p hq (hu p ⟨hp,he⟩ i)

lemma majorant_nonneg {n : ℕ} (f : Fin n → S → ℂ) {q : ℝ} (hq : 0 < q)
    (U : Set S) (p : S) : 0 ≤ majorant f q U p := by
  have h : 0 ≤ U.indicator (1 : S → ℝ) p :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  unfold majorant
  positivity

lemma above {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ℝ} (B : ∀ i, Beam n (a i) (b i))
    {q : ℝ} (hq : 0 < q) {U : Set S} (hU : MeasurableSet U) (hA : μ.real U ≤ 36/q^2)
    (hu : ∀ p ∈ belt \ U, ∀ i, q/n < |L (a i) (b i) p|) :
    (∫ p in belt, meanField (fun i => (B i).f) p ∂μ) ≤ (μ.real univ + 46)/q := by
  let f := fun i => (B i).f
  have h₀ : Integrable (fun _ : S => 1/q) μ := integrable_const _
  have h₁ : Integrable (U.indicator (1 : S → ℝ)) μ := (integrable_const _).indicator hU
  have h₂ : Integrable (fun p => ∑ i, ‖f i p‖) μ :=
    integrable_finsetSum _ (fun i _ => int_cont (B i).cont.norm)
  have hm : Integrable (majorant f q U) μ :=
    (h₀.add (h₁.const_mul q)).add (h₂.const_mul (1/q))
  have hf : Integrable (meanField f) μ := int_cont (field_cont (fun i => (B i).cont))
  calc
    _ ≤ ∫ p in belt, majorant f q U p ∂μ :=
      setIntegral_mono_on hf.integrableOn hm.integrableOn beltMeas (above_point hn B hq hu)
    _ ≤ ∫ p, majorant f q U p ∂μ :=
      setIntegral_le_integral hm (Eventually.of_forall (majorant_nonneg f hq U))
    _ ≤ _ := by
      unfold majorant
      have h₃ : Integrable (fun p => 1/q + q * U.indicator (1 : S → ℝ) p) μ :=
        h₀.add (h₁.const_mul q)
      rw [integral_add h₃ (h₂.const_mul (1/q)),
        integral_add h₀ (h₁.const_mul q),integral_const,smul_eq_mul,
        integral_const_mul,integral_indicator_one hU,integral_const_mul]
      calc
        _ ≤ μ.real univ * (1/q) + q*(36/q^2) + (1/q)*10 := by
          exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hA hq.le) _)
            (mul_le_mul_of_nonneg_left (cost hn B) (by positivity))
        _ = _ := by field_simp; ring

lemma force_small {C : ℝ} (hp : 0 < C) (h : Observed C) {q : ℕ} (hq : 1 ≤ q) :
    C/2000000 ≤ (μ.real univ + 46)/q := by
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have pq : 0 < (q:ℝ) := by linarith
  have hm : 1 ≤ q^3 := one_le_pow₀ hq
  have hqm : (q:ℝ) ≤ ((q^3:ℕ):ℝ) := by
    exact_mod_cast (Nat.le_self_pow (by decide : 3 ≠ 0) q)
  obtain ⟨n,⟨g⟩⟩ := grid_exists _ hm
  have hn := hm.trans g.mn
  obtain ⟨U,hU,hA,hu⟩ := cover_grid hm g pq.le hqm
  have hA' : μ.real U ≤ 36/(q:ℝ)^2 := by
    refine hA.trans ?_
    rw [Nat.cast_pow]
    field_simp
    linarith
  let B : ∀ i, Beam n (g.a i) (g.b i) :=
    fun i => Classical.choice (has_beam hn (g.ha i) (g.hb i))
  have H := mean_observed h (one_degree hn) (fun i => (B i).eigen) (fun i => (B i).cont)
  have HL := mul_le_mul_of_nonneg_left (below hm g B) hp.le
  have HH := above hn B pq hU hA' hu
  rw [← mul_one_div]
  exact HL.trans (H.trans HH)

lemma failure : ¬ IsLpLogvinenkoSeredaEigen 2 1 (fun _ => belt) := by
  intro h
  obtain ⟨C,hC,h⟩ := LS_gives_obs h
  obtain ⟨q,hq⟩ := exists_nat_gt ((μ.real univ + 46)/(C/2000000))
  have hp : 0 < (q:ℝ) := lt_trans (by positivity) hq
  have hn : 1 ≤ q := by exact_mod_cast (show 0 < q by exact_mod_cast hp)
  have hs := (le_div_iff₀ hp).mp (force_small hC h hn)
  have ht := (div_lt_iff₀ (by positivity : 0 < C/2000000)).mp hq
  linarith

theorem counterexample :
    ¬ (∀ m : ℕ, 2 ≤ m → ∀ p : ℝ, 1 ≤ p → p < 2 * (m : ℝ) / ((m : ℝ) - 1) →
    ∀ A : ℕ → Set (Sph m), (∀ k, MeasurableSet (A k)) →
    (IsLpLogvinenkoSeredaEigen m p A ↔ TGCC m A)) := by
  intro h
  exact failure ((h 2 le_rfl 1 le_rfl (by norm_num) (fun _ => belt)
    (fun _ => beltMeas)).mpr belt_control)

end
end SphereObservation

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2506_22759.main) := by
  exact SphereObservation.counterexample
