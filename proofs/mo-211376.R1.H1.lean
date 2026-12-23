import OMAReductions.R_mo_211376_R1
alias Jk := real_inner_smul_right
alias Jl := real_inner_self_eq_norm_sq
alias Jm := continuous_const
alias Jn := mul_le_mul_of_nonneg_left
alias Jo := real_inner_smul_left
alias Jp := inner_add_right
alias Jq := real_inner_comm
alias Jr := mul_le_mul_of_nonneg_right
alias Js := inner_sub_right
alias Jt := finrank_euclideanSpace
alias Ju := smul_eq_mul
alias Jv := continuousAt_const
alias Jw := norm_nonneg
alias Jx := mul_nonneg
alias Jy := norm_smul
alias Jz := nhdsWithin_le_nhds
alias JA := inv_mul_cancel₀
alias JC := inner_sub_left
alias JE := measurable_const
alias JF := div_mul_cancel₀
alias JG := isClosed_le
alias JH := smul_smul
alias JI := norm_add_sq_real
alias JJ := measurable_subtype_coe
alias JK := abs_real_inner_le_norm
alias JL := abs_of_pos
alias JM := continuous_norm
alias JN := div_nonneg
alias JO := sub_add_cancel
alias JQ := lt_of_le_of_ne
alias JR := div_eq_inv_mul
alias JT := mul_nonpos_of_nonneg_of_nonpos
alias JU := mul_comm
alias JV := continuous_id
alias JW := abs_of_nonneg
alias JX := isClosed_eq
alias JY := finrank_span_singleton
alias JZ := and_congr_right
alias J0 := intervalIntegral.integral_of_le
alias J1 := div_le_div_of_nonneg_right
alias J2 := measurable_snd
alias J3 := isOpen_lt
alias J4 := inner_add_left
alias J5 := self_mem_nhdsWithin
alias J6 := abs_nonneg
alias J7 := measurable_fst
alias J8 := zero_lt_one
alias J9 := zero_le_one
alias J_ := mul_inv_cancel₀
alias Ka := hasDerivAt_id
alias Kc := real_inner_self_eq_norm_mul_norm
alias Kd := mul_assoc
alias Ke := pow_nonneg
alias Kf := measurableSet_Ioi
alias Kg := inner_eq_one_iff_of_norm_eq_one
alias Kh := subset_antisymm
alias Ki := inner_zero_left
alias Kj := dist_zero_right
alias Kk := zero_add
alias Kl := le_antisymm
alias Km := div_le_iff₀
alias Kn := add_le_add
alias Ko := sq_nonneg
alias Kp := continuous_subtype_val
alias Kq := measurableSet_le
alias Kr := not_lt_of_ge
alias Ks := sub_self
alias Kt := one_smul
alias Ku := measurableSet_Ico
alias Kw := pow_le_pow_left₀
alias Kx := norm_sub_sq_real
alias Ky := lt_or_gt_of_ne
alias Kz := div_eq_mul_inv
alias KA := mul_lt_mul_of_pos_left
alias KC := tendsto_const_nhds
alias KD := le_div_iff₀
alias KE := imp_congr_right
alias KF := measurableSet_Iio
alias KG := finrank_euclideanSpace_fin
alias KH := pos_of_mul_pos_right
alias KI := ne_of_gt
alias KJ := measurableSet_lt
alias KK := norm_sub_le
alias KL := intervalIntegral.integral_const_mul
alias KM := not_le_of_gt
alias KN := measurableSet_closedBall
alias KO := lt_of_not_ge
alias KP := real_inner_le_norm
alias KQ := interior_subset
alias KR := forall_congr'
alias KS := mul_le_of_le_one_right
alias KT := le_abs_self
alias KU := add_nonneg
alias KV := dist_add_right
alias KW := continuous_fst
alias KX := sum_inner
alias KY := intervalIntegral.integral_symm
alias KZ := isClosed_iInter
alias K0 := inner_neg_right
alias K1 := measurableSet_ball
alias K2 := iff_of_false
alias K3 := div_self
alias K4 := div_mul_eq_mul_div
alias K5 := eq_or_lt_of_le
alias K6 := inner_sum
alias K7 := sub_zero
alias K8 := sub_eq_zero
alias K9 := smul_add
alias K_ := pow_succ
alias La := norm_eq_sqrt_real_inner
alias Lb := mul_left_comm
alias Lc := measurable_id
alias Ld := iff_of_true
alias Lf := inner_zero_right
alias Lg := hasDerivAt_const
alias Lh := add_le_add_left
alias Li := div_eq_iff
alias Lj := add_smul
alias Lk := add_sub_cancel_right
alias Ll := abs_norm_sub_norm_le
alias Lm := continuous_snd
alias Ln := measure_Icc_lt_top
alias Lo := le_of_lt
alias Lq := neg_le_abs
alias Lr := mem_ball_zero_iff
alias Ls := measurableSet_Ioo
alias Lu := measurableSet_Ioc
alias Lv := eq_div_iff
alias Lx := continuous_apply
alias Ly := sq_lt_sq₀
alias Lz := smul_zero
alias LA := slope_def_field
alias LB := pow_ne_zero
alias LC := min_le_left
alias LD := inv_anti₀
alias LG := finrank_top
alias LH := div_lt_iff₀
alias LI := subset_closure
alias LJ := sub_eq_add_neg
alias LK := convex_Icc
alias LL := sub_smul
alias LM := sq_pos_of_pos
alias LN := smul_sub
alias LO := neg_zero
alias LP := if_false
alias LQ := nsmul_eq_mul
alias LR := min_eq_right
alias LS := max_eq_right
alias LU := le_of_not_gt
alias LV := interior_Icc
namespace ag
noncomputable section
open Set Metric MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal Pointwise
abbrev E (d:ℕ):=EuclideanSpace ℝ (Fin d)
def ai {n d:ℕ} (U:Fin n -> E d):Prop:=∀ i,‖U i‖ = 1
def IsRegular {n d:ℕ} (U:Fin n -> E d):Prop :=
  ai U ∧ ∀ i j,i ≠ j -> ⟪U i,U j⟫_ℝ = -(1 / (n - 1:ℝ))
def aL (n:ℕ):ℝ:=1 / (n - 1:ℝ)
def bW (n:ℕ):ℝ :=
  Real.sqrt ((n - 2:ℝ) / (2 * (n - 1:ℝ)))
abbrev Sphere (d:ℕ):=Metric.sphere (0:E d) 1
theorem cD {d:ℕ} {x:E d} {r:ℝ} :
    MeasurableSet (Metric.sphere x r):=Metric.isClosed_sphere.measurableSet
def aS (d:ℕ):Measure (Sphere d):=(volume:Measure (E d)).toSphere
def av (d:ℕ):Measure (E d) :=
  (aS d univ)⁻¹ • Measure.map Subtype.val (aS d)
instance (d:ℕ):IsFiniteMeasure (aS d):=by
  unfold aS
  infer_instance
theorem fH {d:ℕ} (hd:0 < d):aS d univ ≠ 0:=by
  rw [ne_eq,Measure.measure_univ_eq_zero,aS,Measure.toSphere_eq_zero_iff_finrank]
  simpa using hd.ne'
theorem qP {d:ℕ} (hd:0 < d):av d univ = 1:=by
  rw [av,Measure.smul_apply,Measure.map_apply JJ MeasurableSet.univ,
    preimage_univ,Ju,ENNReal.inv_mul_cancel
      (fH hd) (measure_ne_top _ _)]
instance (d:ℕ):IsFiniteMeasure (av d) where
  measure_univ_lt_top:=by
    by_cases hd:0 < d
    · simp [qP hd]
    · have h:aS d = 0:=by
        rw [aS,Measure.toSphere_eq_zero_iff_finrank]
        simpa using (Nat.eq_zero_of_not_pos hd)
      simp [av,h]
theorem qe {d:ℕ} (hd:0 < d) :
    av d (Metric.sphere 0 1) = 1:=by
  rw [av,Measure.smul_apply,
    Measure.map_apply JJ cD]
  have i6:(Subtype.val:Sphere d -> E d) ⁻¹' Metric.sphere 0 1 = univ:=by
    ext x; simp
  rw [i6,Ju,ENNReal.inv_mul_cancel
    (fH hd) (measure_ne_top _ _)]
def dA {d:ℕ} (u:E d) (t:ℝ):Set (E d) :=
  Metric.sphere 0 1 ∩ {x | t < ⟪u,x⟫_ℝ}
def covered {n d:ℕ} (U:Fin n -> E d) (t:ℝ):Set (E d) :=
  ⋃ i,dA (U i) t
def cdf {n d:ℕ} (U:Fin n -> E d) (t:ℝ):ℝ≥0∞ :=
  av d (Metric.sphere 0 1 \ covered U t)
theorem d6 {n d:ℕ} {U:Fin n -> E d} {t:ℝ} {x:E d} :
    x ∈ Metric.sphere 0 1 \ covered U t ↔ ‖x‖ = 1 ∧ ∀ i,⟪U i,x⟫_ℝ <= t:=by
  simp only [Set.mem_diff,Metric.mem_sphere,Kj,covered,Set.mem_iUnion,dA,
    Set.mem_inter_iff,Set.mem_setOf_eq,not_exists,not_and,not_lt]
  exact JZ fun hx => KR fun _ => ⟨fun h => h hx,fun h _ => h⟩
theorem gT {d:ℕ} (u:E d) (t:ℝ):MeasurableSet (dA u t) :=
  cD.inter (J3 Jm (Jm.inner JV)).measurableSet
theorem dq {n d:ℕ} (U:Fin n -> E d) (t:ℝ) :
    MeasurableSet (covered U t) :=
  MeasurableSet.iUnion fun _ => gT _ _
theorem k1 {n d:ℕ} (U:Fin n -> E d) (t:ℝ) :
    covered U t ⊆ Metric.sphere 0 1:=by
  intro x hx
  obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hx
  exact hi.1
theorem o6 {n d:ℕ} (hd:0 < d) (U:Fin n -> E d) (t:ℝ) :
    cdf U t + av d (covered U t) = 1:=by
  have h:=measure_diff_add_inter (μ:=av d) (Metric.sphere 0 1)
    (dq U t)
  rw [inter_eq_right.mpr (k1 U t),qe hd] at h
  exact h
theorem cJ {d:ℕ} {s:Set (E d)} (hs:MeasurableSet s) :
    av d s = (aS d univ)⁻¹ *
      ((d:ℝ≥0∞) * volume (Ioo (0:ℝ) 1 • (Metric.sphere (0:E d) 1 ∩ s))):=by
  rw [av,Measure.smul_apply,Ju,
    Measure.map_apply JJ hs,aS,
    Measure.toSphere_apply' _ (JJ hs)]
  have ga:(Subtype.val:Sphere d -> E d) '' (Subtype.val ⁻¹' s) =
      Metric.sphere (0:E d) 1 ∩ s:=by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx,yj⟩
      exact ⟨⟨x,hx⟩,yj,rfl⟩
  rw [ga,Jt,Fintype.card_fin]
def bX {d:ℕ} (s:Set (E d)):Set (E d) :=
  Ioo (0:ℝ) 1 • (Metric.sphere (0:E d) 1 ∩ s)
theorem gU {d:ℕ} {s:Set (E d)} {x:E d} :
    x ∈ bX s ↔ 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ ‖x‖⁻¹ • x ∈ s:=by
  constructor
  · rintro ⟨r,⟨hr,jf⟩,y,⟨hy,hs⟩,rfl⟩
    have eu:‖y‖ = 1:=by simpa [Metric.mem_sphere] using hy
    rw [Jy,Real.norm_eq_abs,JL hr,eu,mul_one,JH,
      JA hr.ne',Kt]
    exact ⟨hr,jf,hs⟩
  · rintro ⟨hx,j_,hs⟩
    refine ⟨‖x‖,⟨hx,j_⟩,‖x‖⁻¹ • x,⟨?_,hs⟩,?_⟩
    · simp [Jy,hx.ne']
    · change ‖x‖ • (‖x‖⁻¹ • x) = x
      rw [JH,J_ hx.ne',Kt]
theorem jz {d:ℕ} {s:Set (E d)} (hs:MeasurableSet s) :
    MeasurableSet (bX s):=by
  have heq:bX s =
      ({x:E d | 0 < ‖x‖} ∩ {x | ‖x‖ < 1}) ∩ (fun x:E d => ‖x‖⁻¹ • x) ⁻¹' s:=by
    ext x; simp only [gU,mem_inter_iff,mem_setOf_eq,mem_preimage,and_assoc]
  rw [heq]
  exact (((J3 Jm JM).measurableSet).inter
    ((J3 JM Jm).measurableSet)).inter
      ((measurable_norm.inv.smul Lc) hs)
theorem fW {d:ℕ} (e:E d ≃ₗᵢ[ℝ] E d)
    {s:Set (E d)} (hs:MeasurableSet s) :
    av d (e ⁻¹' s) = av d s:=by
  rw [cJ (e.continuous.measurable hs),cJ hs]
  change (aS d univ)⁻¹ * ((d:ℝ≥0∞) * volume (bX (e ⁻¹' s))) =
    (aS d univ)⁻¹ * ((d:ℝ≥0∞) * volume (bX s))
  have heq:bX (e ⁻¹' s) = e ⁻¹' bX s:=by
    ext x
    simp only [gU,mem_preimage,LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.map_smul]
  rw [heq,e.measurePreserving.measure_preimage (jz hs).nullMeasurableSet]
theorem og {d:ℕ} {u v:E d}
    (hu:‖u‖ = 1) (hv:‖v‖ = 1) (t:ℝ) :
    av d (dA u t) = av d (dA v t):=by
  let e:E d ≃ₗᵢ[ℝ] E d:=(ℝ ∙ (u - v))ᗮ.reflection
  have he:e u = v:=Submodule.reflection_sub (hu.trans hv.symm)
  have i6:e ⁻¹' dA v t = dA u t:=by
    ext x
    simp only [mem_preimage,dA,mem_inter_iff,Metric.mem_sphere,Kj,
      LinearIsometryEquiv.norm_map,mem_setOf_eq]
    rw [<- he,e.inner_map_map]
  rw [<- i6,fW e (gT v t)]
theorem iN {d:ℕ} {s:Set (E d)}
    (hd:0 < d) (hs:IsOpen s) (dg:(Metric.sphere (0:E d) 1 ∩ s).Nonempty) :
    av d (Metric.sphere 0 1 ∩ s) ≠ 0:=by
  have heq:bX (Metric.sphere 0 1 ∩ s) = bX s:=by
    unfold bX
    rw [<- inter_assoc,inter_self]
  have AZ:IsOpen (bX s):=by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨h₀,h₁,h₂⟩:=gU.mp hx
    have hn:ContinuousAt (fun y:E d => ‖y‖⁻¹ • y) x :=
      (JM.continuousAt.inv₀ h₀.ne').smul continuousAt_id
    have EB:∀ᶠ y:E d in nhds x,0 < ‖y‖ :=
      Jv.eventually_lt JM.continuousAt h₀
    have yk:∀ᶠ y:E d in nhds x,‖y‖ < 1 :=
      JM.continuousAt.eventually_lt Jv h₁
    have ED:∀ᶠ y:E d in nhds x,‖y‖⁻¹ • y ∈ s :=
      hn (hs.mem_nhds h₂)
    filter_upwards [EB,yk,ED] with y h0 h1 h2
    exact gU.mpr ⟨h0,h1,h2⟩
  have u3:(bX s).Nonempty:=by
    obtain ⟨x,hx⟩:=dg
    exact ⟨(1 / 2:ℝ) • x,⟨1 / 2,by norm_num,x,hx,rfl⟩⟩
  have lE:MeasurableSet (Metric.sphere (0:E d) 1 ∩ s) :=
    cD.inter hs.measurableSet
  rw [cJ lE]
  change (aS d univ)⁻¹ * ((d:ℝ≥0∞) *
    volume (bX (Metric.sphere 0 1 ∩ s))) ≠ 0
  rw [heq,mul_ne_zero_iff,mul_ne_zero_iff]
  exact ⟨ENNReal.inv_ne_zero.mpr (measure_ne_top _ _),by exact_mod_cast hd.ne',
    AZ.measure_ne_zero _ u3⟩
def cZ {d:ℕ} (u:E d) (t:ℝ):Set (E d) :=
  Metric.sphere 0 1 ∩ {x | ⟪u,x⟫_ℝ = t}
theorem fj {d:ℕ} (u:E d) (t:ℝ) :
    MeasurableSet (cZ u t) :=
  cD.inter (JX (Jm.inner JV)
    Jm).measurableSet
theorem c0 {d:ℕ} {u:E d} (hu:‖u‖ = 1)
    {t:ℝ} (ht : |t| < 1):av d (cZ u t) = 0:=by
  let A:Set (E d):={x | ⟪u,x⟫_ℝ = t * ‖x‖}
  let v (k:ℕ):E d:=(1 / 2:ℝ) ^ k • u
  have hbound:Bornology.IsBounded (range v):=by
    have key:Filter.Tendsto v Filter.atTop (nhds ((0:ℝ) • u)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0 <= (1 / 2:ℝ))
          (by norm_num:(1 / 2:ℝ) < 1)).smul_const u
    exact isBounded_range_of_tendsto _ key
  have iw:(volume:Measure (E d)) A = 0:=by
    apply Measure.addHaar_eq_zero_of_disjoint_translates _ v hbound _
      (JX (Jm.inner JV)
        (Jm.mul JM)).measurableSet
    intro m n ym
    simp only [Function.onFun,image_add_left,singleton_add,disjoint_left,mem_preimage,
      mem_setOf_eq]
    intro y hm hn
    simp only [id_eq,Pi.mul_apply] at hm hn
    let a:ℝ:=(1 / 2:ℝ) ^ n - (1 / 2:ℝ) ^ m
    have ha:a ≠ 0:=sub_ne_zero.mpr
      ((pow_right_strictAnti₀ (by norm_num:0 < (1 / 2:ℝ))
        (by norm_num:(1 / 2:ℝ) < 1)).injective.ne ym.symm)
    have cB:(-v m + y) - (-v n + y) = a • u:=by
      simp only [v,a,LL]
      abel
    have fb:=congrArg (fun z:E d => ⟪u,z⟫_ℝ) cB
    have tE:⟪u,u⟫_ℝ = 1:=by rw [Jl,hu]; norm_num
    simp only [Js,Jk,tE,mul_one] at fb
    rw [hm,hn,<- mul_sub] at fb
    have pc : |a| = |t| * |‖-v m + y‖ - ‖-v n + y‖|:=by rw [<- fb,abs_mul]
    have bm:=Ll (-v m + y) (-v n + y)
    rw [cB,Jy,Real.norm_eq_abs,hu,mul_one] at bm
    have hh : |a| <= |t| * |a|:=pc.le.trans (Jn bm (J6 t))
    exact (Kr hh) (mul_lt_of_lt_one_left (abs_pos.mpr ha) ht)
  rw [cJ (fj u t)]
  change (aS d univ)⁻¹ * ((d:ℝ≥0∞) * volume (bX (cZ u t))) = 0
  have cB:bX (cZ u t) ⊆ A:=by
    rintro _ ⟨r,⟨hr,_⟩,x,⟨hx,_,pP⟩,rfl⟩
    have bm:‖x‖ = 1:=by simpa [Metric.mem_sphere] using hx
    change ⟪u,r • x⟫_ℝ = t * ‖r • x‖
    change ⟪u,x⟫_ℝ = t at pP
    rw [Jk,pP,Jy,Real.norm_eq_abs,
      JL hr,bm,mul_one,JU]
  rw [measure_mono_null cB iw,mul_zero,mul_zero]
end
end ag
namespace ag
noncomputable section
open Set Filter Matrix
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators
variable {n d:ℕ}
def tilted (x v:E d) (h:ℝ):E d :=
  ‖x + h • v‖⁻¹ • (x + h • v)
theorem i3 (x v:E d) (hx:‖x‖ = 1) (hv:⟪x,v⟫_ℝ = 0) (h:ℝ) :
    ‖tilted x v h‖ = 1:=by
  have hn:x + h • v ≠ 0:=by
    intro hz
    have h':=congrArg (fun y:E d => ⟪x,y⟫_ℝ) hz
    simp [Jp,Jk,Jl,hx,hv] at h'
  have hp:0 < ‖x + h • v‖:=norm_pos_iff.mpr hn
  rw [tilted,Jy,Real.norm_eq_abs,JL (inv_pos.mpr hp),JA hp.ne']
theorem tilted_zero {x v:E d} (hx:‖x‖ = 1):tilted x v 0 = x:=by
  simp [tilted,hx]
def cn (U:Fin n -> E d) (i:Fin n) (v:E d) (h:ℝ):Fin n -> E d :=
  Function.update U i (tilted (U i) v h)
def cE (U:Fin n -> E d) (η:Fin n -> ℝ) (e:E d) (h:ℝ):Fin n -> E d :=
  fun i => tilted (U i) (η i • e) h
def cO (U:Fin n -> E d) (t:ℝ):Prop :=
  ai U ∧ ∀ V:Fin n -> E d,ai V -> cdf U t <= cdf V t
def du (U:Fin n -> E d) (t fI:ℝ) (W:Matrix (Fin n) (Fin n) ℝ):Prop :=
  ∀ i v,⟪U i,v⟫_ℝ = 0 ->
    HasDerivAt (fun h => fI * (cdf (cn U i v h) t).toReal)
      (∑ j,W i j * ⟪v,U j⟫_ℝ) 0
def fc (U:Fin n -> E d) (t fI:ℝ) (W:Matrix (Fin n) (Fin n) ℝ)
    (e:E d):Prop :=
  ∀ η:Fin n -> ℝ,
    Tendsto (fun h:ℝ =>
      fI * ((cdf (cE U η e h) t).toReal - (cdf U t).toReal) / h ^ 2)
      (𝓝[≠] (0:ℝ)) (𝓝 ((η ⬝ᵥ (W *ᵥ η)) / 2))
theorem gF {U:Fin n -> E d} {t fI:ℝ}
    {W:Matrix (Fin n) (Fin n) ℝ}
    (cR:cO U t) (lF:0 <= fI)
    (nt:du U t fI W)
    (ix:∀ i,W i i = -∑ j ∈ Finset.univ.erase i,⟪U i,U j⟫_ℝ * W i j) :
    ∀ i,∑ j,W i j • U j = 0:=by
  intro i
  let v:E d:=∑ j,W i j • U j
  have hv:⟪U i,v⟫_ℝ = 0:=by
    simp only [v,K6,Jk]
    rw [<- Finset.sum_erase_add _ _ (Finset.mem_univ i),Jl,cR.1 i]
    simp only [one_pow,mul_one]
    rw [ix i]
    have hsum:∑ j ∈ Finset.univ.erase i,W i j * ⟪U i,U j⟫_ℝ =
      ∑ j ∈ Finset.univ.erase i,⟪U i,U j⟫_ℝ * W i j :=
      Finset.sum_congr rfl fun _ _ => JU _ _
    rw [hsum,add_neg_cancel]
  have rV:∀ h,ai (cn U i v h):=by
    intro h j
    by_cases hij:j = i
    · subst j; simpa [cn] using i3 (U i) v (cR.1 i) hv h
    · simpa [cn,Function.update_of_ne hij] using cR.1 j
  have hzero:cn U i v 0 = U:=by
    simp [cn,tilted_zero (cR.1 i)]
  have v7:IsLocalMin (fun h => fI * (cdf (cn U i v h) t).toReal) 0:=by
    apply Filter.Eventually.of_forall
    intro h
    change fI * (cdf (cn U i v 0) t).toReal <=
      fI * (cdf (cn U i v h) t).toReal
    rw [hzero]
    exact Jn
      ((ENNReal.toReal_le_toReal (MeasureTheory.measure_ne_top _ _)
        (MeasureTheory.measure_ne_top _ _)).mpr (cR.2 _ (rV h))) lF
  have hs:=v7.hasDerivAt_eq_zero (nt i v hv)
  have lG:⟪v,v⟫_ℝ = 0:=calc
    ⟪v,v⟫_ℝ = ⟪v,∑ j,W i j • U j⟫_ℝ:=rfl
    _ = 0:=by simpa only [K6,Jk] using hs
  exact inner_self_eq_zero.mp lG
theorem l6 {U:Fin n -> E d} {t fI:ℝ}
    {W:Matrix (Fin n) (Fin n) ℝ} {e:E d}
    (cR:cO U t) (lF:0 <= fI)
    (fk:W.IsHermitian) (he:∀ i,⟪U i,e⟫_ℝ = 0)
    (nt:fc U t fI W e):W.PosSemidef:=by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg fk ?_
  intro η
  rw [star_trivial]
  have hh (h:ℝ):ai (cE U η e h):=by
    intro i
    exact i3 _ _ (cR.1 i) (by simp [Jk,he]) _
  have rH:∀ h:ℝ,
      0 <= fI * ((cdf (cE U η e h) t).toReal - (cdf U t).toReal) / h ^ 2:=by
    intro h
    apply JN (Jx lF (sub_nonneg.mpr ?_)) (Ko _)
    exact (ENNReal.toReal_le_toReal (MeasureTheory.measure_ne_top _ _)
      (MeasureTheory.measure_ne_top _ _)).mpr (cR.2 _ (hh h))
  have bE:0 <= (η ⬝ᵥ (W *ᵥ η)) / 2 :=
    ge_of_tendsto (x:=𝓝[≠] (0:ℝ)) (nt η) (Filter.Eventually.of_forall rH)
  simpa using (show 0 <= η ⬝ᵥ (W *ᵥ η) by linarith)
end
end ag
open scoped BigOperators InnerProductSpace
namespace ag
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n:ℕ}
def a_ (U:Fin n -> V) (i j:Fin n):ℝ:=⟪U i,U j⟫_ℝ
theorem o7 (U:Fin n -> V) (i j:Fin n) :
    a_ U i j = a_ U j i :=
  Jq _ _
theorem kx (U:Fin n -> V) (hu:∀ i,‖U i‖ = 1) (i:Fin n) :
    a_ U i i = 1:=by
  dsimp [a_]
  rw [Jl,hu]
  norm_num
theorem dh (U:Fin n -> V) (hu:∀ i,‖U i‖ = 1)
    (hU:Function.Injective U) {i j:Fin n} (hij:i ≠ j) :
    a_ U i j < 1:=by
  have dg:U i - U j ≠ 0:=sub_ne_zero.mpr (fun h => hij (hU h))
  have bE:0 < ‖U i - U j‖ ^ 2:=LM (norm_pos_iff.mpr dg)
  rw [Kx,hu i,hu j] at bE
  dsimp [a_]
  linarith
theorem pd (U:Fin n -> V) (W:Fin n -> Fin n -> ℝ)
    (hU:∀ i,∑ k,W i k • U k = 0) (i j:Fin n) :
    ∑ k,W i k * a_ U k j = 0:=by
  calc
    _ = ⟪∑ k,W i k • U k,U j⟫_ℝ:=by simp [KX,Jo,a_]
    _ = 0:=by rw [hU]; simp
private theorem qf (hn:1 <= n) (i:Fin n) :
    ((Finset.univ.erase i).card:ℝ) = (n:ℝ) - 1:=by
  rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
  change ((Fintype.card (Fin n) - 1:ℕ):ℝ) = _
  rw [Fintype.card_fin,Nat.cast_sub hn,Nat.cast_one]
theorem pe (U:Fin n -> V) (hu:∀ i,‖U i‖ = 1) (hn:2 <= n) :
    ∃ i j,i ≠ j ∧ -(1 / (n - 1:ℝ)) <= a_ U i j:=by
  classical
  by_contra hex
  let g:ℝ:=-(1 / (n - 1:ℝ))
  have hg i j (hij:i ≠ j):a_ U i j < g :=
    KO (fun h => hex ⟨i,j,hij,h⟩)
  have vl:(2:ℝ) <= (n:ℝ):=by exact_mod_cast hn
  have I7:(n:ℝ) - 1 ≠ 0:=by linarith
  have tF (i:Fin n):∑ j,a_ U i j < 0:=by
    let s:=Finset.univ.erase i
    have ti:(s.card:ℝ) = (n:ℝ) - 1:=qf (by omega) i
    have hs:s.Nonempty:=Finset.card_pos.mp (by
      dsimp [s]
      rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
      change 0 < Fintype.card (Fin n) - 1
      rw [Fintype.card_fin]
      omega)
    have h1:∑ j ∈ s,a_ U i j < ∑ _j ∈ s,g:=by
      apply Finset.sum_lt_sum_of_nonempty hs
      intro j hj
      exact hg i j ((Finset.mem_erase.mp hj).1.symm)
    have h2:∑ _j ∈ s,g = -1:=by
      rw [Finset.sum_const,LQ,ti]
      dsimp [g]
      field_simp
    have h3:=Finset.sum_erase_add Finset.univ (a_ U i) (Finset.mem_univ i)
    change ∑ j ∈ s,a_ U i j + a_ U i i = ∑ j,a_ U i j at h3
    rw [kx U hu] at h3
    rw [h2] at h1
    linarith
  have hsum:∑ i,∑ j,a_ U i j < 0 :=
    Finset.sum_neg (fun i _ => tF i) ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  have bm:∑ i,∑ j,a_ U i j = ‖∑ i,U i‖ ^ 2:=by
    rw [<- Jl,KX]
    simp_rw [K6,a_]
  rw [bm] at hsum
  exact (Kr (Ko _)) hsum
structure bV (c W:Fin n -> Fin n -> ℝ) (a:ℝ):Prop where
  sU:∀ i j,c i j = c j i
  eP:∀ ⦃i j⦄,i ≠ j -> c i j < 1
  mT:∀ i j,W i j = W j i
  weight_nonneg:∀ ⦃i j⦄,i ≠ j -> 0 <= W i j
  ru:∀ i,W i i = -∑ j ∈ Finset.univ.erase i,c i j * W i j
  rz:∀ i j,∑ k,W i k * c k j = 0
  pg:∀ ⦃i j⦄,i ≠ j -> a < c i j ->
    (∀ k,k ≠ i -> k ≠ j -> c i k + c j k < 1 + c i j) -> 0 < W i j
def a8 (W:Fin n -> Fin n -> ℝ) (i j:Fin n):Prop:=i ≠ j ∧ 0 < W i j
theorem bV.rA {c W:Fin n -> Fin n -> ℝ} {a:ℝ}
    (h:bV c W a):Symmetric (a8 W):=by
  intro i j hij
  exact ⟨hij.1.symm,h.mT i j ▸ hij.2⟩
theorem bV.mB {c W:Fin n -> Fin n -> ℝ} {a:ℝ}
    (h:bV c W a) (ha:∃ i j,i ≠ j ∧ a < c i j) :
    ∃ i j,a8 W i j:=by
  classical
  let S:Finset (Fin n × Fin n):=Finset.univ.filter fun p => p.1 ≠ p.2
  rcases ha with ⟨i₀,j₀,dg,ha⟩
  have dB:(i₀,j₀) ∈ S:=by simp [S,dg]
  obtain ⟨⟨i,j⟩,hp,qg⟩:=Finset.exists_max_image S (fun p => c p.1 p.2) ⟨_,dB⟩
  have hij:i ≠ j:=by simpa [S] using hp
  have EE:a < c i j:=ha.trans_le (qg _ dB)
  refine ⟨i,j,hij,h.pg hij EE ?_⟩
  intro k bk bC
  have h₁:c i k <= c i j:=qg (i,k) (by simp [S,bk.symm])
  have h₂:c j k <= c i j:=qg (j,k) (by simp [S,bC.symm])
  linarith [h.eP hij]
theorem bV.s_ {U:Fin n -> V} {W:Fin n -> Fin n -> ℝ} {a:ℝ}
    (h:bV (a_ U) W a) (hu:∀ i,‖U i‖ = 1)
    (hn:2 <= n) (ha:a < -(1 / (n - 1:ℝ))) :
    ∃ i j,a8 W i j:=by
  obtain ⟨i,j,hij,hc⟩:=pe U hu hn
  exact h.mB ⟨i,j,hij,ha.trans_le hc⟩
private theorem bV.ph {c W:Fin n -> Fin n -> ℝ} {a:ℝ}
    (h:bV c W a) {J:Finset (Fin n)}
    (hz:∀ i ∈ J,∀ j ∉ J,W i j = 0) {i:Fin n} (hi:i ∈ J) :
    ∑ j ∈ J,W i j = ∑ j ∈ Finset.univ.erase i,(1 - c i j) * W i j:=by
  classical
  have hsum:∑ j ∈ J.erase i,W i j = ∑ j ∈ Finset.univ.erase i,W i j:=by
    apply Finset.sum_subset (Finset.erase_subset_erase _ (Finset.subset_univ _))
    intro j hj sV
    exact hz i hi j (fun EG => sV (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,EG⟩))
  rw [<- Finset.sum_erase_add J (W i) hi,hsum,h.ru i]
  simp_rw [sub_mul,one_mul,Finset.sum_sub_distrib]
  ring
theorem bV.rk {c W:Fin n -> Fin n -> ℝ} {a:ℝ}
    (h:bV c W a) (ha:a < 0) {J:Finset (Fin n)}
    (hz:∀ i ∈ J,∀ j ∉ J,W i j = 0)
    {i₀ j₀:Fin n} (wU:i₀ ∈ J) (he:a8 W i₀ j₀) :
    ∀ j,j ∈ J:=by
  classical
  intro p
  by_contra hp
  let S:Finset (Fin n × Fin n):=Finset.univ.filter fun q => q.1 ∈ J ∧ q.2 ∉ J
  have hS:S.Nonempty:=⟨(i₀,p),by simp [S,wU,hp]⟩
  obtain ⟨⟨i,j⟩,dB,qg⟩:=Finset.exists_max_image S (fun q => c q.1 q.2) hS
  have yq:i ∈ J ∧ j ∉ J:=by simpa [S] using dB
  obtain ⟨hi,hj⟩:=yq
  have hij:i ≠ j:=fun heq => hj (heq ▸ hi)
  let w:Fin n -> ℝ:=fun i => ∑ k ∈ J,W i k
  have hw (k:Fin n) (hk:k ∈ J):0 <= w k:=by
    rw [show w k = ∑ j ∈ J,W k j from rfl,h.ph hz hk]
    apply Finset.sum_nonneg
    intro l hl
    have hn:k ≠ l:=(Finset.mem_erase.mp hl).1.symm
    exact Jx (by linarith [h.eP hn]) (h.weight_nonneg hn)
  have vm:0 < w i₀:=by
    rw [show w i₀ = ∑ j ∈ J,W i₀ j from rfl,h.ph hz wU]
    apply Finset.sum_pos'
    · intro l hl
      have hn:i₀ ≠ l:=(Finset.mem_erase.mp hl).1.symm
      exact Jx (by linarith [h.eP hn]) (h.weight_nonneg hn)
    · refine ⟨j₀,Finset.mem_erase.mpr ⟨he.1.symm,Finset.mem_univ _⟩,?_⟩
      exact mul_pos (by linarith [h.eP he.1]) he.2
  have IX:∑ k ∈ J,w k * c k j = 0:=by
    calc
      _ = ∑ l ∈ J,∑ k ∈ J,W l k * c k j:=by
        simp only [w,Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [h.mT _ _]
      _ = ∑ l ∈ J,∑ k,W l k * c k j:=by
        apply Finset.sum_congr rfl
        intro l hl
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        rw [hz l hl k hk,zero_mul]
      _ = 0:=by simp [h.rz]
  have pQ (k l:Fin n) (hk:k ∈ J) (hl:l ∉ J):c k l <= c i j :=
    qg (k,l) (by simp [S,hk,hl])
  have hc:0 <= c i j:=by
    by_contra hh
    have kj:c i j < 0:=KO hh
    have EH:∑ k ∈ J,w k * c k j < 0:=by
      apply Finset.sum_neg'
      · intro k hk
        exact JT (hw k hk) ((pQ k j hk hj).trans kj.le)
      · exact ⟨i₀,wU,mul_neg_of_pos_of_neg vm ((pQ i₀ j wU hj).trans_lt kj)⟩
    linarith
  have bE:0 < W i j:=by
    apply h.pg hij (ha.trans_le hc)
    intro k bk bC
    by_cases hk:k ∈ J
    · have ht:c j k <= c i j:=by
        rw [h.sU j k]
        exact pQ k j hk hj
      linarith [h.eP bk.symm]
    · have ht:c i k <= c i j:=pQ i k hi hk
      linarith [h.eP bC.symm]
  rw [hz i hi j hj] at bE
  exact (lt_irrefl _) bE
theorem bV.oi {c W:Fin n -> Fin n -> ℝ} {a:ℝ}
    (h:bV c W a) (ha:a < 0) (he:∃ i j,a8 W i j) :
    ∀ i j,Relation.ReflTransGen (a8 W) i j:=by
  classical
  rcases he with ⟨i₀,j₀,he⟩
  let J:Finset (Fin n):=Finset.univ.filter (Relation.ReflTransGen (a8 W) i₀)
  have hJ (i:Fin n):i ∈ J ↔ Relation.ReflTransGen (a8 W) i₀ i:=by simp [J]
  have hz (i:Fin n) (hi:i ∈ J) (j:Fin n) (hj:j ∉ J):W i j = 0:=by
    have dg:i ≠ j:=fun heq => hj (heq ▸ hi)
    refine Kl ?_ (h.weight_nonneg dg)
    exact LU (fun bE => hj ((hJ j).mpr (((hJ i).mp hi).tail ⟨dg,bE⟩)))
  have kR:=h.rk ha hz ((hJ i₀).mpr Relation.ReflTransGen.refl) he
  intro i j
  haveI:Std.Symm (a8 W):=⟨fun _ _ hab => h.rA hab⟩
  exact (Std.Symm.symm _ _ ((hJ i).mp (kR i))).trans
    ((hJ j).mp (kR j))
def bV.uB {c W:Fin n -> Fin n -> ℝ} {a:ℝ}
    (h:bV c W a):SimpleGraph (Fin n) where
  Adj:=a8 W
  symm:=⟨fun _ _ hab => h.rA hab⟩
  loopless:=⟨fun _ hi => hi.1 rfl⟩
theorem bV.oj {c W:Fin n -> Fin n -> ℝ} {a:ℝ}
    (h:bV c W a) (ha:a < 0) (he:∃ i j,a8 W i j) :
    h.uB.Preconnected:=by
  intro i j
  exact (SimpleGraph.reachable_iff_reflTransGen i j).mpr (h.oi ha he i j)
theorem bV.pR {c W:Fin n -> Fin n -> ℝ} {a:ℝ}
    (h:bV c W a) {i j:Fin n} (he:a8 W i j) :
    0 < ∑ k,W i k:=by
  rw [h.ph (J:=Finset.univ) (by simp) (Finset.mem_univ i)]
  apply Finset.sum_pos'
  · intro k hk
    have hn:i ≠ k:=(Finset.mem_erase.mp hk).1.symm
    exact Jx (by linarith [h.eP hn]) (h.weight_nonneg hn)
  · refine ⟨j,Finset.mem_erase.mpr ⟨he.1.symm,Finset.mem_univ _⟩,?_⟩
    exact mul_pos (by linarith [h.eP he.1]) he.2
theorem bV.qE
    {U:Fin n -> V} {W:Fin n -> Fin n -> ℝ} {a:ℝ}
    (h:bV (a_ U) W a) (ha:a < 0)
    (he:∃ i j,a8 W i j)
    (eQ:n <= Module.finrank ℝ (Submodule.span ℝ (Set.range U)) + 1)
    (hU:∀ i,∑ k,W i k • U k = 0) :
    ∃ v:Fin n -> ℝ,(∀ i,0 < v i) ∧ ∀ i j,W i j = v i * v j:=by
  classical
  let L:=Fintype.linearCombination ℝ U
  let w:Fin n -> ℝ:=fun i => ∑ j,W i j
  have hw (i:Fin n):0 < w i:=by
    obtain ⟨b,b',hb⟩:=id he
    have hex:∃ j,i ≠ j:=by
      by_cases uJ:i = b
      · exact ⟨b',uJ.trans_ne hb.1⟩
      exact ⟨b,uJ⟩
    obtain ⟨j,hij⟩:=hex
    rcases (h.oi ha he i j).cases_head with heq | ⟨k,hk,_⟩
    · exact (hij heq).elim
    exact h.pR hk
  have wV (i:Fin n):W i ∈ LinearMap.ker L:=by
    rw [LinearMap.mem_ker,Fintype.linearCombination_apply]
    exact hU i
  have A0:w ∈ LinearMap.ker L:=by
    have q_:w = ∑ j,W j:=by
      ext i
      simp only [w,Finset.sum_apply]
      exact Finset.sum_congr rfl (fun j _ => h.mT i j)
    rw [q_]
    exact Submodule.sum_mem _ fun i _ => wV i
  let x:LinearMap.ker L:=⟨w,A0⟩
  obtain ⟨b,b',hb⟩:=he
  have hx:x ≠ 0:=by
    intro hx
    have vn:w b = 0:=congrArg (fun f:LinearMap.ker L => (f:Fin n -> ℝ) b) hx
    exact (KI (hw b)) vn
  have IY:0 < Module.finrank ℝ (LinearMap.ker L) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨x,hx⟩
  have A1:=L.finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    at A1
  have A2:Module.finrank ℝ (LinearMap.ker L) = 1:=by omega
  have Dr (i:Fin n):∃ c:ℝ,∀ j,W i j = c * w j:=by
    obtain ⟨c,hc⟩ :=
      exists_smul_eq_of_finrank_eq_one A2 hx ⟨W i,wV i⟩
    exact ⟨c,fun j =>
      (congrArg (fun f:LinearMap.ker L => (f:Fin n -> ℝ) j) hc).symm⟩
  let s:ℝ:=∑ i,w i
  have hs:0 < s:=Finset.sum_pos (fun i _ => hw i) ⟨b,Finset.mem_univ b⟩
  have hW (i j:Fin n):W i j = (w i / s) * w j:=by
    obtain ⟨c,hc⟩:=Dr i
    have hsum:w i = c * s:=by
      simp only [s,Finset.mul_sum]
      change ∑ j,W i j = ∑ j,c * w j
      exact Finset.sum_congr rfl (fun j _ => hc j)
    rw [hc,(Li (KI hs)).mpr hsum]
  have k2:Real.sqrt s * Real.sqrt s = s:=Real.mul_self_sqrt hs.le
  refine ⟨fun i => w i / Real.sqrt s,fun i => div_pos (hw i) (Real.sqrt_pos.mpr hs),?_⟩
  intro i j
  rw [hW,K4,div_mul_div_comm,k2]
end ag
namespace ag
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
def c5 (m:ℕ):ℝ≥0∞ :=
  (volume:Measure (E m)) (ball 0 1) /
    (Measure.hausdorffMeasure (m:ℝ):Measure (E m)) (ball 0 1)
theorem jA (m:ℕ):c5 m ≠ 0:=by
  let μ:=(Measure.hausdorffMeasure (m:ℝ):Measure (E m))
  haveI:μ.IsAddHaarMeasure:=by
    change (Measure.hausdorffMeasure (m:ℝ):Measure (E m)).IsAddHaarMeasure
    simpa only [Jt,Fintype.card_fin] using
      (MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E:=E m))
  exact ENNReal.div_ne_zero.mpr ⟨isOpen_ball.measure_ne_zero _ ⟨0,mem_ball_self J8⟩,
    (measure_ball_lt_top (μ:=μ)).ne⟩
theorem ka (m:ℕ):c5 m < ⊤:=by
  let μ:=(Measure.hausdorffMeasure (m:ℝ):Measure (E m))
  haveI:μ.IsAddHaarMeasure:=by
    change (Measure.hausdorffMeasure (m:ℝ):Measure (E m)).IsAddHaarMeasure
    simpa only [Jt,Fintype.card_fin] using
      (MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E:=E m))
  exact ENNReal.div_lt_top measure_ball_lt_top.ne
    (isOpen_ball.measure_ne_zero μ ⟨0,mem_ball_self J8⟩)
def al {V:Type*} [EMetricSpace V] [MeasurableSpace V] [BorelSpace V] (m:ℕ):Measure V :=
  c5 m • Measure.hausdorffMeasure (m:ℝ)
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
theorem nw {m:ℕ} (h:Module.finrank ℝ V = m) :
    (al m:Measure V) = volume:=by
  let μ:=(Measure.hausdorffMeasure (m:ℝ):Measure V)
  let ν:=(Measure.hausdorffMeasure (m:ℝ):Measure (E m))
  haveI:μ.IsAddHaarMeasure:=by
    change (Measure.hausdorffMeasure (m:ℝ):Measure V).IsAddHaarMeasure
    rw [<- h]
    infer_instance
  let e:V ≃ₗᵢ[ℝ] E m:=((stdOrthonormalBasis ℝ V).reindex (finCongr h)).repr
  have he:e '' ball 0 1 = ball 0 1:=by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa [Lr] using hy
    · intro hz
      exact ⟨e.symm z,by simpa [Lr] using hz,e.apply_symm_apply z⟩
  have u4:μ (ball 0 1) = ν (ball 0 1):=by
    rw [<- he]
    exact (e.isometry.hausdorffMeasure_image (Or.inl (by positivity)) _).symm
  have qh:(volume:Measure V) (ball 0 1) = (volume:Measure (E m)) (ball 0 1):=by
    conv_rhs => rw [<- e.measurePreserving.map_eq,Measure.map_apply e.continuous.measurable
      isOpen_ball.measurableSet,<- he,Set.preimage_image_eq _ e.injective]
  have pT:=Measure.isAddLeftInvariant_eq_smul (volume:Measure V) μ
  have ha:((Measure.addHaarScalarFactor (volume:Measure V) μ:ℝ≥0∞) * μ (ball 0 1)) =
      (volume:Measure V) (ball 0 1):=by
    conv_rhs => rw [pT]
    simp [Measure.smul_apply]
  have hzero:μ (ball 0 1) ≠ 0:=isOpen_ball.measure_ne_zero μ ⟨0,mem_ball_self J8⟩
  have om:μ (ball 0 1) ≠ ⊤:=measure_ball_lt_top.ne
  have hf:c5 m = (Measure.addHaarScalarFactor (volume:Measure V) μ:ℝ≥0∞):=by
    rw [c5,<- qh,<- u4,<- ha,ENNReal.mul_div_cancel_right hzero om]
  rw [al,hf]
  exact pT.symm
theorem bT {F:Type*} [EMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    {f:V -> F} (hf:Isometry f) {m:ℕ} (hm:Module.finrank ℝ V = m) (s:Set V) :
    al m (f '' s) = (volume:Measure V) s:=by
  rw [<- nw hm]
  simp only [al,Measure.smul_apply,Ju]
  rw [hf.hausdorffMeasure_image (Or.inl (by positivity))]
end
end ag
namespace ag
open scoped BigOperators InnerProductSpace RealInnerProductSpace Topology
open Set Filter
noncomputable section
variable {V ι:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
def aj (U:ι -> V) (t:ℝ) (i:ι) (x:V):ℝ:=t - ⟪U i,x⟫_ℝ
def bU (U:ι -> V) (t:ℝ):Set V:={x | ∀ i,0 <= aj U t i x}
def facet (U:ι -> V) (t:ℝ) (i:ι):Set V :=
  bU U t ∩ {x | aj U t i x = 0}
def di (U:ι -> V) (t:ℝ) (i j:ι):Set V:=facet U t i ∩ facet U t j
def iO (U:ι -> V) (t:ℝ) (i j:ι):Prop :=
  ∃ x ∈ di U t i j,1 < ‖x‖
theorem bb {U:ι -> V} {t:ℝ} {x:V} :
    x ∈ bU U t ↔ ∀ i,⟪U i,x⟫_ℝ <= t:=by
  simp [bU,aj,sub_nonneg]
theorem dv {U:ι -> V} {t:ℝ} {i:ι} {x:V} :
    x ∈ facet U t i ↔ x ∈ bU U t ∧ ⟪U i,x⟫_ℝ = t:=by
  simp [facet,aj,K8,eq_comm]
theorem bD {U:ι -> V} {t:ℝ} {i j:ι} {x:V} :
    x ∈ di U t i j ↔ x ∈ bU U t ∧ ⟪U i,x⟫_ℝ = t ∧ ⟪U j,x⟫_ℝ = t:=by
  simp only [di,mem_inter_iff,dv]
  tauto
theorem lh [FiniteDimensional ℝ V]
    {U:ι -> V} {t:ℝ} {i j:ι}
    (eQ:Submodule.span ℝ (range U) ≠ ⊤) (hr:(di U t i j).Nonempty) :
    iO U t i j:=by
  let S:=Submodule.span ℝ (range U)
  have u5:Sᗮ ≠ ⊥:=fun h => eQ (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨y,hy,dg⟩:=(Submodule.ne_bot_iff _).mp u5
  have eu:∀ k,⟪U k,y⟫_ℝ = 0 :=
    fun k => (S.mem_orthogonal y).mp hy _ (Submodule.subset_span (mem_range_self k))
  obtain ⟨x,hx⟩:=hr
  have ra:0 < ‖y‖:=norm_pos_iff.mpr dg
  let a:ℝ:=(2 + ‖x‖) / ‖y‖
  have ha:0 <= a:=by
    dsimp [a]
    positivity
  have v8 (k:ι):⟪U k,x + a • y⟫_ℝ = ⟪U k,x⟫_ℝ:=by
    rw [Jp,Jk,eu,mul_zero,add_zero]
  refine ⟨x + a • y,?_,?_⟩
  · obtain ⟨hp,hi,hj⟩:=bD.mp hx
    exact bD.mpr
      ⟨bb.mpr (fun k => (v8 k).le.trans (bb.mp hp k)),
        (v8 i).trans hi,(v8 j).trans hj⟩
  · have hn:=norm_sub_norm_le (a • y) (-x)
    rw [norm_neg,sub_neg_eq_add,add_comm (a • y) x,Jy,
      Real.norm_eq_abs,JW ha] at hn
    dsimp [a] at hn
    rw [JF _ (KI ra)] at hn
    linarith
theorem lj
    {U:ι -> V} (a6:∀ k,‖U k‖ = 1) {t:ℝ} (ht:0 < t) {i j:ι}
    (hc:2 * t ^ 2 - 1 < ⟪U i,U j⟫_ℝ)
    (rW:∀ k,k ≠ i -> k ≠ j ->
      ⟪U i,U k⟫_ℝ + ⟪U j,U k⟫_ℝ < 1 + ⟪U i,U j⟫_ℝ) :
    ∃ x ∈ di U t i j,‖x‖ < 1 ∧
      ∀ k,k ≠ i -> k ≠ j -> 0 < aj U t k x:=by
  let c:=⟪U i,U j⟫_ℝ
  change 2 * t ^ 2 - 1 < c at hc
  have hc':0 < 1 + c:=by nlinarith [Ko t]
  let a:=t / (1 + c)
  have ha:0 < a:=div_pos ht hc'
  have tj:a * (1 + c) = t:=JF _ (KI hc')
  let x:=a • (U i + U j)
  have lG (k:ι):⟪U k,U k⟫_ℝ = 1:=by
    rw [Jl,a6]
    norm_num
  have hi:⟪U i,x⟫_ℝ = t:=by
    dsimp only [x]
    rw [Jk,Jp,lG]
    exact tj
  have hj:⟪U j,x⟫_ℝ = t:=by
    dsimp only [x]
    rw [Jk,Jp,lG,Jq (U i) (U j),
      add_comm c 1]
    exact tj
  have hk (k:ι) (bk:k ≠ i) (bC:k ≠ j):⟪U k,x⟫_ℝ < t:=by
    dsimp only [x]
    rw [Jk,Jp,Jq (U i) (U k),
      Jq (U j) (U k),<- tj]
    exact KA (rW k bk bC) ha
  have Ez:‖x‖ ^ 2 * (1 + c) = 2 * t ^ 2:=by
    dsimp only [x]
    rw [Jy,Real.norm_eq_abs,JL ha,mul_pow,JI,a6,a6]
    calc
      _ = 2 * (a * (1 + c)) ^ 2:=by ring
      _ = _:=by rw [tj]
  have bm:‖x‖ < 1:=by
    by_contra! h
    have hh:1 <= ‖x‖ ^ 2:=by nlinarith [Jw x]
    have k3:=Jr hh hc'.le
    nlinarith
  refine ⟨x,bD.mpr ⟨bb.mpr (fun k => ?_),hi,hj⟩,bm,?_⟩
  · by_cases bk:k = i
    · simpa [bk] using hi.le
    · by_cases bC:k = j
      · simpa [bC] using hj.le
      · exact (hk k bk bC).le
  · intro k bk bC
    exact sub_pos.mpr (hk k bk bC)
theorem kk [Finite ι] {U:ι -> V} {t:ℝ} {x:V}
    (hx:‖x‖ = 1) (eH:∀ i,⟪U i,x⟫_ℝ < t) :
    ∃ y ∈ bU U t,1 < ‖y‖:=by
  have A3 (i:ι):∀ᶠ s:ℝ in 𝓝[>] (1:ℝ),⟪U i,s • x⟫_ℝ < t:=by
    have e3:Continuous (fun s:ℝ => ⟪U i,s • x⟫_ℝ) :=
      Jm.inner (JV.smul Jm)
    exact (e3.continuousAt.eventually_lt Jm.continuousAt
      (by simpa using eH i)).filter_mono Jz
  have wW:∀ᶠ s:ℝ in 𝓝[>] (1:ℝ),1 < s:=J5
  obtain ⟨s,k2,hs⟩:=((Filter.eventually_all.mpr A3).and wW).exists
  exact ⟨s • x,bb.mpr (fun i => (k2 i).le),
    by simpa [Jy,Real.norm_eq_abs,JL (lt_trans J8 hs),hx] using hs⟩
theorem eI
    [Fintype ι] [Nonempty ι] [FiniteDimensional ℝ V] {U:ι -> V} {w:ι -> ℝ}
    (hw:∀ i,0 < w i) (kl:∑ i,w i • U i = 0)
    (eQ:Submodule.span ℝ (range U) = ⊤)
    (cS:Fintype.card ι <= Module.finrank ℝ V + 1) :
    Fintype.card ι = Module.finrank ℝ V + 1:=by
  let M:=Fintype.linearCombination ℝ U
  have oo:w ∈ LinearMap.ker M:=by
    rw [LinearMap.mem_ker,Fintype.linearCombination_apply]
    exact kl
  let wK:LinearMap.ker M:=⟨w,oo⟩
  obtain ⟨i⟩:=‹Nonempty ι›
  have EK:wK ≠ 0:=by
    intro h
    exact (hw i).ne' (congrArg (fun a:LinearMap.ker M => (a:ι -> ℝ) i) h)
  have bE:0 < Module.finrank ℝ (LinearMap.ker M) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨wK,EK⟩
  have hM:=M.finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination,eQ,LG,Module.finrank_fintype_fun_eq_card]
    at hM
  omega
private theorem nx
    [Fintype ι] [Nonempty ι] [FiniteDimensional ℝ V] {U:ι -> V} {w:ι -> ℝ}
    (hw:∀ i,0 < w i) (kl:∑ i,w i • U i = 0)
    (eQ:Submodule.span ℝ (range U) = ⊤)
    (cS:Fintype.card ι = Module.finrank ℝ V + 1)
    (q:ι -> ℝ) (hq:∑ i,w i * q i = 0) :
    ∃ x:V,∀ i,⟪U i,x⟫_ℝ = q i:=by
  classical
  let L:V →ₗ[ℝ] (ι -> ℝ):=LinearMap.pi (fun i => (innerSL ℝ (U i)).toLinearMap)
  have hL (x:V) (i:ι):L x i = ⟪U i,x⟫_ℝ:=rfl
  let K:(ι -> ℝ) →ₗ[ℝ] ℝ:=Fintype.linearCombination ℝ w
  have hK (a:ι -> ℝ):K a = ∑ i,w i * a i:=by
    simp [K,Fintype.linearCombination_apply,JU]
  have oo:LinearMap.ker L = ⊥:=by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hzero:∀ i,⟪U i,x⟫_ℝ = 0:=fun i =>
      congrFun (LinearMap.mem_ker.mp hx) i
    have om:(⊤:Submodule ℝ V) <= (ℝ ∙ x)ᗮ:=by
      rw [<- eQ,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hzero i)
    have yr:=Submodule.mem_orthogonal_singleton_iff_inner_left.mp (om (Submodule.mem_top (x:=x)))
    exact inner_self_eq_zero.mp yr
  have yt:Function.Surjective K:=by
    have hp:0 < K 1:=by
      rw [hK]
      simpa using Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
    intro z
    exact ⟨(z / K 1) • 1,by simp [JF _ hp.ne']⟩
  have EO:Module.finrank ℝ (LinearMap.range L) = Module.finrank ℝ V:=by
    have h:=L.finrank_range_add_finrank_ker
    rw [oo,finrank_bot,add_zero] at h
    exact h
  have ER:Module.finrank ℝ (LinearMap.ker K) = Module.finrank ℝ V:=by
    have hh:=K.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr yt,LG,Module.finrank_self,
      Module.finrank_fintype_fun_eq_card,cS] at hh
    omega
  have hle:LinearMap.range L <= LinearMap.ker K:=by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,hK]
    simp_rw [hL]
    have hh:=congrArg (fun z:V => ⟪z,x⟫_ℝ) kl
    simpa only [KX,Jo,Ki] using hh
  have heq:LinearMap.range L = LinearMap.ker K :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [ER,EO])
  have sW:q ∈ LinearMap.range L:=by rw [heq,LinearMap.mem_ker,hK,hq]
  obtain ⟨x,hx⟩:=sW
  exact ⟨x,fun i => congrFun hx i⟩
theorem j2
    [Fintype ι] [Nonempty ι] [FiniteDimensional ℝ V] {U:ι -> V} {w:ι -> ℝ}
    (hw:∀ i,0 < w i) (kl:∑ i,w i • U i = 0)
    (eQ:Submodule.span ℝ (range U) = ⊤)
    (cS:Fintype.card ι = Module.finrank ℝ V + 1)
    {t:ℝ} (ht:0 < t)
    (rH:∃ x ∈ bU U t,1 < ‖x‖) :
    ∃ j,∃ x,1 < ‖x‖ ∧ x ∈ bU U t ∧ ∀ i,i ≠ j -> x ∈ facet U t i:=by
  classical
  let C:ℝ:=t * ∑ i,w i
  have hC:0 < C:=mul_pos ht (Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty)
  let q (j i:ι):ℝ:=t - if i = j then C / w j else 0
  have hq (j:ι):∑ i,w i * q j i = 0:=by
    simp only [q,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,if_true]
    rw [mul_div_cancel₀ _ (hw j).ne',<- Finset.sum_mul,JU]
    exact Ks C
  choose p hp using fun j =>
    nx hw kl eQ cS (q j) (hq j)
  obtain ⟨x,hx,rH⟩:=rH
  let b (i:ι):ℝ:=(w i * (t - ⟪U i,x⟫_ℝ)) / C
  have hb (i:ι):0 <= b i :=
    JN (Jx (hw i).le (sub_nonneg.mpr (bb.mp hx i))) hC.le
  have v9:∑ i,w i * ⟪U i,x⟫_ℝ = 0:=by
    have hh:=congrArg (fun z:V => ⟪z,x⟫_ℝ) kl
    simpa only [KX,Jo,Ki] using hh
  have hsum:∑ i,b i = 1:=by
    simp only [b,<- Finset.sum_div,mul_sub,Finset.sum_sub_distrib,v9,K7]
    rw [<- Finset.sum_mul,JU,show t * (∑ i,w i) = C from rfl,
      K3 hC.ne']
  have fb (i:ι):⟪U i,∑ j,b j • p j⟫_ℝ = ⟪U i,x⟫_ℝ:=by
    simp only [K6,Jk,hp,q,mul_sub,Finset.sum_sub_distrib,
      <- Finset.sum_mul,hsum,one_mul,mul_ite,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,if_true]
    have sX:b i * (C / w i) = t - ⟪U i,x⟫_ℝ:=by
      dsimp [b]
      field_simp [(hw i).ne',hC.ne']
    rw [sX]
    ring
  have A4:(∑ j,b j • p j) = x:=by
    apply K8.mp
    let d:=(∑ j,b j • p j) - x
    have om:(⊤:Submodule ℝ V) <= (ℝ ∙ d)ᗮ:=by
      rw [<- eQ,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        (by simp [d,Js,fb])
    exact inner_self_eq_zero.mp
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (om (Submodule.mem_top (x:=d))))
  have A5:∃ j,1 < ‖p j‖:=by
    by_contra! kR
    have bm:‖x‖ <= 1:=calc
      ‖x‖ = ‖∑ j,b j • p j‖:=congrArg norm A4.symm
      _ <= ∑ j,‖b j • p j‖:=norm_sum_le _ _
      _ <= ∑ j,b j:=by
        apply Finset.sum_le_sum
        intro j _
        simpa only [Jy,Real.norm_eq_abs,JW (hb j),mul_one] using
          Jn (kR j) (hb j)
      _ = 1:=hsum
    exact Kr bm rH
  obtain ⟨j,hj⟩:=A5
  have uK:p j ∈ bU U t:=by
    apply bb.mpr
    intro i
    rw [hp]
    exact sub_le_self _ (by
      split
      · exact JN hC.le (hw j).le
      · exact le_rfl)
  refine ⟨j,p j,hj,uK,fun i hi => dv.mpr ⟨uK,?_⟩⟩
  simp [hp,q,hi]
theorem gu
    [Fintype ι] [Nonempty ι] [FiniteDimensional ℝ V] {U:ι -> V} {w:ι -> ℝ}
    (hw:∀ i,0 < w i) (kl:∑ i,w i • U i = 0)
    (eQ:Submodule.span ℝ (range U) = ⊤)
    (cS:Fintype.card ι = Module.finrank ℝ V + 1)
    {t:ℝ} (ht:0 < t) {x:V} (hx:‖x‖ = 1)
    (eH:∀ i,⟪U i,x⟫_ℝ < t) :
    ∃ j,∃ y,1 < ‖y‖ ∧ y ∈ bU U t ∧ ∀ i,i ≠ j -> y ∈ facet U t i :=
  j2 hw kl eQ cS ht
    (kk hx eH)
theorem km
    {U:ι -> V} {t:ℝ} {i j:ι} {x:V}
    (hx:x ∈ di U t i j)
    (j_:∀ k,k ≠ i -> k ≠ j -> 0 < aj U t k x)
    (hext:iO U t i j) :
    ∃ z ∈ di U t i j,1 < ‖z‖ ∧
      ∀ k,k ≠ i -> k ≠ j -> 0 < aj U t k z:=by
  obtain ⟨y,hy,vo⟩:=hext
  let z (s:ℝ):V:=(1 - s) • y + s • x
  have hz:Continuous z:=by
    exact ((Jm.sub JV).smul Jm).add
      (JV.smul Jm)
  have EU:z 0 = y:=by simp [z]
  have he:∀ᶠ s:ℝ in 𝓝[>] (0:ℝ),1 < ‖z s‖ :=
    (Jm.continuousAt.eventually_lt hz.norm.continuousAt
      (by simpa [EU] using vo)).filter_mono Jz
  have yv:∀ᶠ s:ℝ in 𝓝[>] (0:ℝ),s < 1 :=
    (continuousAt_id.eventually_lt Jm.continuousAt J8).filter_mono
      Jz
  have yw:∀ᶠ s:ℝ in 𝓝[>] (0:ℝ),0 < s:=J5
  obtain ⟨s,hs,vq,sY⟩:=(he.and (yv.and yw)).exists
  obtain ⟨rB,k4,yx⟩:=bD.mp hx
  obtain ⟨vr,EW,yy⟩:=bD.mp hy
  have wX (k:ι):aj U t k (z s) =
      (1 - s) * aj U t k y + s * aj U t k x:=by
    simp only [aj,z,Jp,Jk]
    ring
  refine ⟨z s,?_,hs,fun k bk bC => ?_⟩
  · apply bD.mpr
    have hi:aj U t i (z s) = 0:=by
      rw [wX]
      simp [aj,k4,EW]
    have hj:aj U t j (z s) = 0:=by
      rw [wX]
      simp [aj,yx,yy]
    refine ⟨?_,(K8.mp hi).symm,(K8.mp hj).symm⟩
    intro k
    rw [wX]
    exact KU (Jx (sub_nonneg.mpr vq.le) (vr k))
      (Jx sY.le (rB k))
  · rw [wX]
    apply add_pos_of_nonneg_of_pos
    · exact Jx (sub_nonneg.mpr vq.le) (vr k)
    · exact mul_pos sY (j_ k bk bC)
section tH
open MeasureTheory Metric
open scoped ENNReal
variable [MeasurableSpace V] [BorelSpace V]
def ax (d:ℕ) (U:ι -> V) (t:ℝ) (i j:ι):ℝ :=
  if ⟪U i,U j⟫_ℝ = -1 then 0 else
    ((al (V:=V) (d - 2)) (di U t i j ∩ ball 0 1)).toReal /
      Real.sqrt (1 - ⟪U i,U j⟫_ℝ ^ 2)
def ak [Fintype ι] [DecidableEq ι] (d:ℕ) (U:ι -> V)
    (t:ℝ) (i j:ι):ℝ :=
  if i = j then
    - ∑ k ∈ Finset.univ.erase i,⟪U i,U k⟫_ℝ * ax d U t i k
  else ax d U t i j
theorem d9 (d:ℕ) (U:ι -> V) (t:ℝ) (i j:ι) :
    ax d U t i j = ax d U t j i:=by
  simp only [ax,Jq (U i) (U j),di]
  rw [inter_comm (facet U t i) (facet U t j)]
theorem pj (d:ℕ) (U:ι -> V) (t:ℝ) (i j:ι) :
    0 <= ax d U t i j:=by
  unfold ax
  split_ifs
  · exact le_rfl
  · exact JN ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
theorem gV (d:ℕ) (U:ι -> V) (t:ℝ) (i j:ι)
    (h:0 < ax d U t i j) :
    (di U t i j ∩ ball 0 1).Nonempty:=by
  by_contra! he
  simp [ax,he] at h
def ah (u v:V):Submodule ℝ V :=
  (Submodule.span ℝ ({u,v}:Set V))ᗮ
omit [MeasurableSpace V] [BorelSpace V] in
theorem aH {u v x:V} :
    x ∈ ah u v ↔ ⟪u,x⟫_ℝ = 0 ∧ ⟪v,x⟫_ℝ = 0:=by
  rw [ah,Submodule.mem_orthogonal]
  constructor
  · intro h
    exact ⟨h _ (Submodule.subset_span (by simp)),h _ (Submodule.subset_span (by simp))⟩
  · rintro ⟨hu,hv⟩ z hz
    obtain ⟨a,b,rfl⟩:=Submodule.mem_span_pair.mp hz
    simp [J4,Jo,hu,hv]
omit [MeasurableSpace V] [BorelSpace V] in
theorem bn [FiniteDimensional ℝ V] {u v:V}
    (hu:‖u‖ = 1) (hv:‖v‖ = 1) (bH : -1 < ⟪u,v⟫_ℝ) (bI:⟪u,v⟫_ℝ < 1) :
    Module.finrank ℝ (ah u v) = Module.finrank ℝ V - 2:=by
  classical
  let c:=⟪u,v⟫_ℝ
  have hc:0 < 1 - c ^ 2:=by
    have ht:=mul_pos (sub_pos.mpr bI) (by linarith:0 < 1 + ⟪u,v⟫_ℝ)
    dsimp [c]
    nlinarith only [ht]
  have EX:⟪u,u⟫_ℝ = 1:=by rw [Jl,hu]; norm_num
  have EY:⟪v,v⟫_ℝ = 1:=by rw [Jl,hv]; norm_num
  have jg:⟪v,u⟫_ℝ = c:=Jq _ _
  have Ds:LinearIndependent ℝ ![u,v]:=by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have e₁:=congrArg (fun z:V => ⟪z,u⟫_ℝ) hab
    have e₂:=congrArg (fun z:V => ⟪z,v⟫_ℝ) hab
    simp only [J4,Jo,EX,EY,jg,mul_one,
      Ki,<- show c = ⟪u,v⟫_ℝ from rfl] at e₁ e₂
    have ha:a * (1 - c ^ 2) = 0:=by linear_combination e₁ - c * e₂
    have hb:b * (1 - c ^ 2) = 0:=by linear_combination e₂ - c * e₁
    exact ⟨(mul_eq_zero.mp ha).resolve_right hc.ne',(mul_eq_zero.mp hb).resolve_right hc.ne'⟩
  have hs:range (![u,v]:Fin 2 -> V) = {u,v}:=by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · simp only [mem_insert_iff,mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  have cS:Module.finrank ℝ (Submodule.span ℝ ({u,v}:Set V)) = 2:=by
    rw [<- hs,finrank_span_eq_card Ds,Fintype.card_fin]
  have h:=(Submodule.span ℝ ({u,v}:Set V)).finrank_add_finrank_orthogonal
  rw [cS] at h
  unfold ah
  omega
omit [MeasurableSpace V] [BorelSpace V] in
theorem dI [FiniteDimensional ℝ V]
    {u v w x:V} {t:ℝ} (ht:0 < t)
    (hu:‖u‖ = 1) (hv:‖v‖ = 1) (hw:‖w‖ = 1)
    (EZ:w ≠ u) (E0:w ≠ v) (hc:⟪u,v⟫_ℝ < 1)
    (E1:⟪u,x⟫_ℝ = t) (E3:⟪v,x⟫_ℝ = t) (E4:⟪w,x⟫_ℝ = t) :
    ∃ z:ah u v,⟪w,(z:V)⟫_ℝ ≠ 0:=by
  by_contra! h
  have hk:w ∈ (ah u v)ᗮ:=by
    rw [Submodule.mem_orthogonal']
    exact fun z hz => h ⟨z,hz⟩
  rw [ah,Submodule.orthogonal_orthogonal] at hk
  obtain ⟨a,b,hab⟩:=Submodule.mem_span_pair.mp hk
  have heq:a + b = 1:=by
    have hh:=congrArg (fun z:V => ⟪z,x⟫_ℝ) hab
    simp only [J4,Jo,E1,E3,E4] at hh
    have hzero:(a + b - 1) * t = 0:=by linarith [hh]
    have IZ:a + b - 1 = 0:=(mul_eq_zero.mp hzero).resolve_right ht.ne'
    linarith
  have hn:‖a • u + b • v‖ ^ 2 = 1:=by rw [hab,hw]; norm_num
  rw [JI,Jy,Jy,Real.norm_eq_abs,Real.norm_eq_abs,hu,hv,
    mul_one,mul_one,sq_abs,sq_abs,Jo,Jk] at hn
  have wa:a * b = 0:=by
    have e:(a + b) ^ 2 = 1:=by rw [heq]; norm_num
    have e':(a * b) * (1 - ⟪u,v⟫_ℝ) = 0:=by nlinarith only [hn,e]
    exact (mul_eq_zero.mp e').resolve_right (sub_pos.mpr hc).ne'
  rcases mul_eq_zero.mp wa with rfl | rfl
  · have:b = 1:=by simpa using heq
    exact E0 (by simpa [this] using hab.symm)
  · have:a = 1:=by simpa using heq
    exact EZ (by simpa [this] using hab.symm)
theorem jt
    [Fintype ι] [FiniteDimensional ℝ V]
    {U:ι -> V} {t:ℝ} {i j:ι}
    (a6:∀ k,‖U k‖ = 1)
    (bH : -1 < ⟪U i,U j⟫_ℝ) (bI:⟪U i,U j⟫_ℝ < 1)
    {x:V} (hx:x ∈ di U t i j) (cK:‖x‖ < 1)
    (eH:∀ k,k ≠ i -> k ≠ j -> 0 < aj U t k x) :
    let A:=al (V:=V) (Module.finrank ℝ V - 2) (di U t i j ∩ ball 0 1)
    0 < A ∧ A < ⊤:=by
  classical
  dsimp only
  let T:=ah (U i) (U j)
  let e:T -> V:=fun y => (y:V) + x
  have rY:Isometry e:=Isometry.of_dist_eq (by intro a b; rw [show dist (e a) (e b) = dist (a:V) (b:V) by simp [e,KV]]; rfl)
  let A:Set V:=di U t i j ∩ ball 0 1
  let B:Set T:=e ⁻¹' A
  have u6 (y:T) (k:ι) (hk:k = i ∨ k = j) :
      ⟪U k,e y⟫_ℝ = t:=by
    dsimp only [e]
    rw [Jp]
    have hy:=aH.mp y.property
    rcases hk with (rfl | rfl)
    · rw [hy.1,Kk]; exact (bD.mp hx).2.1
    · rw [hy.2,Kk]; exact (bD.mp hx).2.2
  have ga:e '' B = A:=by
    refine Kh (image_preimage_subset e A) ?_
    intro y hy
    have hz:y - x ∈ T:=by
      apply aH.mpr
      rw [Js,Js,(bD.mp hy.1).2.1,(bD.mp hy.1).2.2,
        (bD.mp hx).2.1,(bD.mp hx).2.2,Ks]
      exact ⟨rfl,rfl⟩
    refine ⟨⟨y - x,hz⟩,?_,?_⟩ <;> simp [B,e,hy]
  have hB:B ∈ 𝓝 (0:T):=by
    have hE:e 0 = x:=by simp [e]
    have pU:∀ᶠ y:T in 𝓝 0,e y ∈ ball 0 1:=by
      apply rY.continuous.continuousAt.eventually_mem
      apply isOpen_ball.mem_nhds
      simpa [hE,Metric.mem_ball,Kj] using cK
    have hh:∀ k:ι,∀ᶠ y:T in 𝓝 0,⟪U k,e y⟫_ℝ <= t:=by
      intro k
      by_cases hk:k = i ∨ k = j
      · exact Eventually.of_forall (fun y => (u6 y k hk).le)
      have h':⟪U k,x⟫_ℝ < t :=
        sub_pos.mp (eH k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr h)))
      have e3:Continuous (fun y:T => ⟪U k,e y⟫_ℝ) :=
        Jm.inner rY.continuous
      exact (e3.continuousAt.eventually_lt Jm.continuousAt
        (by simpa [hE] using h')).mono (fun _ hs => hs.le)
    filter_upwards [pU,Filter.eventually_all.mpr hh] with y hy tI
    exact ⟨bD.mpr ⟨bb.mpr tI,u6 y i (Or.inl rfl),
      u6 y j (Or.inr rfl)⟩,hy⟩
  obtain ⟨r,hr,cB⟩:=Metric.mem_nhds_iff.mp hB
  have hbound:B ⊆ closedBall (0:T) (1 + ‖x‖):=by
    intro y hy
    have yA:‖e y‖ < 1:=by simpa [Metric.mem_ball,Kj] using hy.2
    have h:=KK (e y) x
    rw [show e y - x = (y:V) by simp [e]] at h
    change ‖y‖ <= ‖e y‖ + ‖x‖ at h
    simpa [Metric.mem_closedBall,Kj] using h.trans (Lh yA.le _)
  let m:=Module.finrank ℝ V - 2
  have cS:Module.finrank ℝ T = m :=
    bn (a6 i) (a6 j) bH bI
  letI:(μH[(m:ℝ)]:Measure T).IsAddHaarMeasure:=by
    rw [<- cS]
    infer_instance
  have bE:0 < (μH[(m:ℝ)]:Measure T) B :=
    (isOpen_ball.measure_pos _ (⟨0,mem_ball_self hr⟩)).trans_le (measure_mono cB)
  have dC:(μH[(m:ℝ)]:Measure T) B < ⊤ :=
    (measure_mono hbound).trans_lt (isCompact_closedBall _ _).measure_lt_top
  have lE:(μH[(m:ℝ)]:Measure V) A = (μH[(m:ℝ)]:Measure T) B:=by
    rw [<- ga]
    exact rY.hausdorffMeasure_image (Or.inl (by positivity)) B
  let α:=c5 m
  have Dt:α ≠ 0:=jA m
  have Du:α < ⊤:=ka m
  change 0 < (α • (μH[(m:ℝ)]:Measure V)) A ∧ (α • (μH[(m:ℝ)]:Measure V)) A < ⊤
  rw [Measure.smul_apply,Ju,lE]
  exact ⟨ENNReal.mul_pos Dt bE.ne',ENNReal.mul_lt_top Du dC⟩
theorem j3
    [Fintype ι] [FiniteDimensional ℝ V]
    {U:ι -> V} {t:ℝ} {i j:ι}
    (a6:∀ k,‖U k‖ = 1)
    (bH : -1 < ⟪U i,U j⟫_ℝ) (bI:⟪U i,U j⟫_ℝ < 1)
    {x:V} (hx:x ∈ di U t i j) (cK:‖x‖ < 1)
    (eH:∀ k,k ≠ i -> k ≠ j -> 0 < aj U t k x) :
    0 < ax (Module.finrank ℝ V) U t i j:=by
  have hh:=jt a6 bH bI hx cK eH
  have hp:0 < 1 - ⟪U i,U j⟫_ℝ ^ 2:=by
    nlinarith only [mul_pos (sub_pos.mpr bI) (by linarith:0 < 1 + ⟪U i,U j⟫_ℝ)]
  simp only [ax,KI bH,LP]
  exact div_pos (ENNReal.toReal_pos hh.1.ne' hh.2.ne) (Real.sqrt_pos.mpr hp)
theorem kS
    [Fintype ι] [FiniteDimensional ℝ V]
    {U:ι -> V} (a6:∀ k,‖U k‖ = 1) {t:ℝ} (ht:0 < t) {i j:ι}
    (bI:⟪U i,U j⟫_ℝ < 1)
    (hc:2 * t ^ 2 - 1 < ⟪U i,U j⟫_ℝ)
    (rW:∀ k,k ≠ i -> k ≠ j ->
      ⟪U i,U k⟫_ℝ + ⟪U j,U k⟫_ℝ < 1 + ⟪U i,U j⟫_ℝ) :
    0 < ax (Module.finrank ℝ V) U t i j:=by
  have bH : -1 < ⟪U i,U j⟫_ℝ:=by nlinarith [Ko t]
  obtain ⟨x,hx,hn,hs⟩:=lj a6 ht hc rW
  exact j3 a6 bH bI hx hn hs
end tH
end
end ag
namespace ag
noncomputable section
open Set Matrix
open scoped InnerProductSpace RealInnerProductSpace
variable {n d:ℕ}
structure o8 (U:Fin n -> E d) (t:ℝ)
    (W:Matrix (Fin n) (Fin n) ℝ):Prop where
  minor:W.PosSemidef -> ∀ i j,a8 W i j -> W i j ^ 2 = W i i * W j j
  rJ:W.PosSemidef -> ∀ i j,a8 W i j ->
    ∀ k,k ≠ i -> k ≠ j -> a8 W i k -> iO U t i k ->
      a_ U i k = a_ U j k
end
end ag
namespace ag
open scoped BigOperators InnerProductSpace
section Swap
variable {ι A:Type*} (C:ι -> ι -> A)
def gw (i j:ι):Prop :=
  ∀ k,k ≠ i -> k ≠ j -> C i k = C j k
theorem qB (i:ι):gw C i i:=by
  intro k _ _
  rfl
theorem sx (fk:∀ i j,C i j = C j i)
    {i j l:ι} (hij:gw C i j) (yB:gw C j l) :
    gw C i l:=by
  by_cases hi:i = j
  · subst j
    exact yB
  by_cases hj:j = l
  · subst l
    exact hij
  by_cases Cq:i = l
  · subst l
    exact qB C i
  intro k bk E5
  by_cases hk:k = j
  · subst k
    calc
      C i j = C j i:=fk i j
      _ = C l i:=yB i hi Cq
      _ = C i l:=fk l i
      _ = C j l:=hij l (fun h => Cq h.symm) (fun h => hj h.symm)
      _ = C l j:=fk j l
  · exact (hij k bk hk).trans (yB k hk E5)
theorem pV {G:SimpleGraph ι} (fk:∀ i j,C i j = C j i)
    (mU:∀ i j,G.Adj i j -> gw C i j)
    {i j:ι} (hij:G.Reachable i j):gw C i j:=by
  have rV:Relation.ReflTransGen G.Adj i j :=
    (SimpleGraph.reachable_iff_reflTransGen i j).mp hij
  clear hij
  induction rV with
  | refl => exact qB C i
  | @tail j k _ wb ih => exact sx C fk ih (mU j k wb)
theorem nA {G:SimpleGraph ι} (hG:G.Preconnected)
    (fk:∀ i j,C i j = C j i)
    (mU:∀ i j,G.Adj i j -> gw C i j)
    {a b:ι} (hab:a ≠ b) {i j:ι} (hij:i ≠ j):C i j = C a b:=by
  have kR:∀ p q,gw C p q:=fun p q =>
    pV C fk mU (hG p q)
  by_cases Cr:j = a
  · subst j
    exact (kR i b a hij.symm hab).trans (fk b a)
  calc
    C i j = C a j:=kR i a j hij.symm Cr
    _ = C j a:=fk a j
    _ = C b a:=kR j b a (fun h => Cr h.symm) hab
    _ = C a b:=fk b a
end Swap
section Balance
variable {ι:Type*} [Fintype ι]
theorem oq (hn:1 < Fintype.card ι) {C:ι -> ι -> ℝ}
    (ix:∀ i,C i i = 1) {r:ℝ} (wc:∀ i j,i ≠ j -> C i j = r)
    {w:ι -> ℝ} (hsum:(∑ j,w j) ≠ 0)
    (oo:∀ i,∑ j,C i j * w j = 0) :
    r = -1 / ((Fintype.card ι:ℝ) - 1):=by
  classical
  have tF (i:ι):(1-r) * w i + r * (∑ j,w j) = 0:=by
    rw [Finset.mul_sum]
    calc
      (1-r) * w i + (∑ j,r * w j) =
          (∑ j,if j = i then (1-r) * w j else 0) + (∑ j,r * w j):=by simp
      _ = ∑ j,((if j = i then (1-r) * w j else 0) + r * w j):=by
        rw [Finset.sum_add_distrib]
      _ = ∑ j,C i j * w j:=by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h:j = i
        · subst j
          simp [ix]
          ring
        · simp [h,wc i j (fun h' => h h'.symm)]
      _ = 0:=oo i
  have hmul:(1 + ((Fintype.card ι:ℝ) - 1) * r) * (∑ j,w j) = 0:=by
    calc
      _ = (1-r) * (∑ j,w j) + (Fintype.card ι:ℝ) * (r * (∑ j,w j)):=by ring
      _ = ∑ i:ι,((1-r) * w i + r * (∑ j,w j)):=by
        simp [Finset.sum_add_distrib,Finset.mul_sum,LQ]
      _ = ∑ _:ι,(0:ℝ):=Finset.sum_congr rfl (fun i _ => tF i)
      _ = 0:=by simp
  have hz:=(mul_eq_zero.mp hmul).resolve_right hsum
  have ti:(1:ℝ) < (Fintype.card ι:ℝ):=by exact_mod_cast hn
  apply (Lv (by linarith:(Fintype.card ι:ℝ) - 1 ≠ 0)).2
  linarith
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem gL
    (hn:1 < Fintype.card ι) (U:ι -> E) (a6:∀ i,‖U i‖ = 1)
    {G:SimpleGraph ι} (hG:G.Preconnected)
    (mU:∀ i j,G.Adj i j -> gw (fun a b => ⟪U a,U b⟫_ℝ) i j)
    {w:ι -> ℝ} (hsum:(∑ j,w j) ≠ 0) (hw:∑ j,w j • U j = 0) :
    ∀ i j,i ≠ j -> ⟪U i,U j⟫_ℝ = -1 / ((Fintype.card ι:ℝ) - 1):=by
  intro i j hij
  let C:=fun a b => ⟪U a,U b⟫_ℝ
  have hs (a b:ι):C a b = C b a:=Jq _ _
  have wc:∀ a b,a ≠ b -> C a b = C i j:=fun a b hab =>
    nA C hG hs mU hij hab
  have hd (a:ι):C a a = 1:=by
    change ⟪U a,U a⟫_ℝ = 1
    simp [Kc,a6]
  have oo (a:ι):∑ b,C a b * w b = 0:=by
    have h:=congrArg (fun x:E => ⟪U a,x⟫_ℝ) hw
    simpa [C,K6,Jk,JU] using h
  exact oq hn hd wc hsum oo
end Balance
section Saturation
variable {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem iz (v:ι -> E)
    {G:SimpleGraph ι} (hG:G.Preconnected) (bm:∀ i,0 < ‖v i‖)
    (wd:∀ i j,G.Adj i j -> 0 < ⟪v i,v j⟫_ℝ ∧
      ⟪v i,v j⟫_ℝ ^ 2 = ⟪v i,v i⟫_ℝ * ⟪v j,v j⟫_ℝ) :
    ∀ i j,⟪v i,v j⟫_ℝ = ‖v i‖ * ‖v j‖:=by
  let p (i:ι):E:=(‖v i‖)⁻¹ • v i
  have hp (i:ι):‖p i‖ = 1:=by
    simp [p,Jy,KI (bm i)]
  have q_ (i:ι):‖v i‖ • p i = v i:=by
    simp [p,JH,KI (bm i)]
  have mU (i j:ι) (hij:G.Adj i j):p i = p j:=by
    obtain ⟨bE,k2⟩:=wd i j hij
    rw [Kc,Kc] at k2
    have xU:(⟪v i,v j⟫_ℝ - ‖v i‖ * ‖v j‖) *
        (⟪v i,v j⟫_ℝ + ‖v i‖ * ‖v j‖) = 0:=by
      calc
        _ = ⟪v i,v j⟫_ℝ ^ 2 - (‖v i‖ * ‖v i‖) * (‖v j‖ * ‖v j‖):=by ring
        _ = 0:=K8.mpr k2
    have hsum:⟪v i,v j⟫_ℝ + ‖v i‖ * ‖v j‖ ≠ 0 :=
      KI (add_pos bE (mul_pos (bm i) (bm j)))
    have lH:⟪v i,v j⟫_ℝ = ‖v i‖ * ‖v j‖ :=
      K8.mp ((mul_eq_zero.mp xU).resolve_right hsum)
    apply (Kg (𝕜:=ℝ) (hp i) (hp j)).mp
    dsimp [p]
    rw [Jo,Jk,lH]
    field_simp [KI (bm i),KI (bm j)]
  intro i j
  have rV:Relation.ReflTransGen G.Adj i j :=
    (SimpleGraph.reachable_iff_reflTransGen i j).mp (hG i j)
  have heq:p i = p j:=by
    induction rV with
    | refl => rfl
    | @tail j k _ wb ih => exact ih.trans (mU j k wb)
  calc
    ⟪v i,v j⟫_ℝ = ⟪‖v i‖ • p i,‖v j‖ • p j⟫_ℝ :=
      congrArg₂ (inner ℝ) (q_ i).symm (q_ j).symm
    _ = ‖v i‖ * ‖v j‖:=by
      rw [heq]
      simp only [Jo,Jk,
        Kc,hp,mul_one]
      exact JU _ _
end Saturation
section uC
open scoped MatrixOrder
variable {ι:Type*} [Fintype ι]
theorem jh {W:Matrix ι ι ℝ} (hW:W.PosSemidef) :
    ∃ v:ι -> EuclideanSpace ℝ ι,∀ i j,W i j = ⟪v i,v j⟫_ℝ:=by
  classical
  obtain ⟨B,rfl⟩:=CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hW.nonneg
  refine ⟨fun i => WithLp.toLp 2 (fun k => B k i),?_⟩
  intro i j
  rw [EuclideanSpace.inner_toLp_toLp]
  simp [Matrix.mul_apply,Matrix.star_eq_conjTranspose,dotProduct,JU]
theorem gM [Nontrivial ι]
    {G:SimpleGraph ι} (hG:G.Preconnected)
    {W:Matrix ι ι ℝ} (hW:W.PosSemidef)
    (mU:∀ i j,G.Adj i j -> 0 < W i j ∧ W i j ^ 2 = W i i * W j j) :
    ∃ w:ι -> ℝ,(∀ i,0 < w i) ∧ ∀ i j,W i j = w i * w j:=by
  obtain ⟨v,hv⟩:=jh hW
  have bm (i:ι):0 < ‖v i‖:=by
    have hi:i ∈ G.support:=by rw [hG.support_eq_univ]; simp
    obtain ⟨j,hij⟩:=(SimpleGraph.mem_support G).mp hi
    have hp:=(mU i j hij).1
    rw [hv i j] at hp
    rw [norm_pos_iff]
    intro hzero
    simp [hzero] at hp
  have wd:∀ i j,G.Adj i j -> 0 < ⟪v i,v j⟫_ℝ ∧
      ⟪v i,v j⟫_ℝ ^ 2 = ⟪v i,v i⟫_ℝ * ⟪v j,v j⟫_ℝ:=by
    intro i j hij
    simpa only [hv] using mU i j hij
  exact ⟨fun i => ‖v i‖,bm,fun i j =>
    (hv i j).trans (iz v hG bm wd i j)⟩
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem fX [Nonempty ι] (U:ι -> E)
    {W:Matrix ι ι ℝ} {w:ι -> ℝ} (hw:∀ i,0 < w i)
    (qQ:∀ i j,W i j = w i * w j)
    (oo:∀ j,∑ i,W i j • U i = 0) :
    0 < (∑ i,w i) ∧ ∑ i,w i • U i = 0:=by
  classical
  have hi:ι:=Classical.choice ‹Nonempty ι›
  constructor
  · exact Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have hz:w hi • (∑ i,w i • U i) = 0:=by
    rw [Finset.smul_sum]
    refine (Finset.sum_congr rfl ?_).trans (oo hi)
    intro i _
    rw [qQ,JU (w i) (w hi),mul_smul]
  exact (smul_eq_zero.mp hz).resolve_left (KI (hw hi))
end uC
end ag
open scoped BigOperators InnerProductSpace ENNReal Topology
open Set MeasureTheory Filter
namespace ag
variable {d n:ℕ}
def mW (U:Fin n -> E d) (t:ℝ):Prop :=
  Pairwise fun i j => Disjoint (dA (U i) t) (dA (U j) t)
private theorem iA {u x:E d} {t:ℝ} :
    x ∈ dA u t ↔ ‖x‖ = 1 ∧ t < ⟪u,x⟫_ℝ:=by
  simp [dA]
theorem pk {u v:E d} {t:ℝ}
    (hu:‖u‖ = 1) (hv:‖v‖ = 1) (ht:0 <= t) :
    (dA u t ∩ dA v t).Nonempty ↔ 2 * t ^ 2 - 1 < ⟪u,v⟫_ℝ:=by
  have k2:‖u + v‖ ^ 2 = 2 + 2 * ⟪u,v⟫_ℝ:=by
    rw [JI,hu,hv]
    ring
  constructor
  · rintro ⟨x,rZ,vt⟩
    obtain ⟨hx,I2⟩:=iA.mp rZ
    obtain ⟨_,I3⟩:=iA.mp vt
    have fb:=KP (u + v) x
    rw [J4,hx,mul_one] at fb
    have wW:2 * t < ‖u + v‖:=by linarith
    have lH:=mul_pos (sub_pos.mpr wW)
      (show 0 < ‖u + v‖ + 2 * t by linarith)
    nlinarith
  · intro h
    have wW:2 * t < ‖u + v‖:=by
      by_contra! hle
      have lH:=Jx (sub_nonneg.mpr hle)
        (show 0 <= 2 * t + ‖u + v‖ by positivity)
      nlinarith
    have bE:0 < ‖u + v‖:=by linarith
    let x:E d:=‖u + v‖⁻¹ • (u + v)
    have hx:‖x‖ = 1:=by
      dsimp [x]
      rw [Jy,Real.norm_eq_abs,JL (inv_pos.mpr bE),
        JA bE.ne']
    have rZ:⟪u,x⟫_ℝ = ‖u + v‖ / 2:=by
      dsimp [x]
      rw [Jk,Jp,Jl,hu,
        <- JR,Li bE.ne']
      nlinarith
    have vt:⟪v,x⟫_ℝ = ‖u + v‖ / 2:=by
      dsimp [x]
      rw [Jk,Jp,Jl,hv,
        Jq u v,<- JR,Li bE.ne']
      nlinarith
    exact ⟨x,iA.mpr ⟨hx,by linarith⟩,
      iA.mpr ⟨hx,by linarith⟩⟩
theorem qF {U:Fin n -> E d} {t:ℝ}
    (hU:ai U) (ht:0 <= t) :
    mW U t ↔ ∀ i j,i ≠ j -> ⟪U i,U j⟫_ℝ <= 2 * t ^ 2 - 1:=by
  unfold mW Pairwise
  simp only [Set.disjoint_iff_inter_eq_empty,<- Set.not_nonempty_iff_eq_empty,
    pk (hU _) (hU _) ht,not_lt]
private theorem os (hn:3 <= n):0 < (n - 1:ℝ):=by
  have mX:(3:ℝ) <= n:=by exact_mod_cast hn
  linarith
theorem lI (hn:3 <= n):0 < bW n:=by
  have mX:(3:ℝ) <= n:=by exact_mod_cast hn
  apply Real.sqrt_pos.2
  exact div_pos (by linarith) (by linarith)
theorem fl (hn:3 <= n) :
    2 * bW n ^ 2 - 1 = -(1 / (n - 1:ℝ)):=by
  have mX:=os hn
  rw [bW,Real.sq_sqrt]
  · field_simp [mX.ne']
    ring
  · have h:(3:ℝ) <= n:=by exact_mod_cast hn
    exact JN (by linarith) (by linarith)
theorem f3 (hn:3 <= n):bW n < 1:=by
  have bE:=lI hn
  have I8:=fl hn
  have kj:=neg_lt_zero.mpr (one_div_pos.mpr (os hn))
  by_contra! h
  nlinarith [Jx (sub_nonneg.mpr h)
    (show 0 <= bW n + 1 by positivity)]
theorem rl {V:Fin n -> E d} (hn:3 <= n) (hV:IsRegular V)
    {t:ℝ} (ht:bW n <= t):mW V t:=by
  have bE:=lI hn
  apply (qF hV.1 (lt_of_lt_of_le bE ht).le).2
  intro i j hij
  rw [hV.2 i j hij,<- fl hn]
  nlinarith [Jx (sub_nonneg.mpr ht)
    (show 0 <= t + bW n by linarith)]
private theorem r0 (U:Fin n -> E d) (t:ℝ) :
    cdf U t =
      av d (Metric.sphere 0 1) - av d (covered U t) :=
  measure_diff (k1 U t) (dq U t).nullMeasurableSet
    (measure_ne_top _ _)
private theorem nB {U:Fin n -> E d} {t:ℝ}
    (h:mW U t) :
    av d (covered U t) = ∑ i,av d (dA (U i) t):=by
  simpa only [covered,tsum_fintype] using
    (measure_iUnion (μ:=av d) h fun _ => gT _ _)
theorem rm
    {U V:Fin n -> E d} {t:ℝ}
    (hV:mW V t)
    (hm:∀ i,av d (dA (V i) t) = av d (dA (U i) t)) :
    cdf V t <= cdf U t:=by
  rw [r0,r0]
  apply tsub_le_tsub_left
  rw [nB hV]
  simp_rw [hm]
  exact measure_iUnion_fintype_le _ _
theorem pW {U V:Fin n -> E d} (hn:3 <= n)
    (hU:ai U) (hV:IsRegular V) {t:ℝ} (ht:bW n <= t) :
    cdf V t <= cdf U t :=
  rm (rl hn hV ht)
    (fun i => og (hV.1 i) (hU i) t)
end ag
namespace ag
open Set Metric MeasureTheory Filter
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal
variable {n d:ℕ}
theorem pl {U:Fin n -> E d} (hU:ai U) {t:ℝ}
    (ht : |t| < 1):ContinuousAt (fun p:(Fin n -> E d) × ℝ => cdf p.1 p.2) (U,t):=by
  classical
  let A (p:(Fin n -> E d) × ℝ):=Metric.sphere (0:E d) 1 \ covered p.1 p.2
  have hA:∀ p,MeasurableSet (A p):=fun p =>
    cD.diff (dq p.1 p.2)
  unfold ContinuousAt
  change Tendsto (fun p => av d (A p)) (𝓝 (U,t)) (𝓝 (av d (A (U,t))))
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ (hA _) hA ?_
  have iw:av d (⋃ i,cZ (U i) t) = 0 :=
    measure_iUnion_null (fun i => c0 (hU i) ht)
  have yC:∀ᵐ x ∂av d,x ∉ ⋃ i,cZ (U i) t:=by
    rw [ae_iff]
    simpa only [not_not,Set.setOf_mem_eq] using iw
  filter_upwards [yC] with x hx
  by_cases hs:‖x‖ = 1
  · have hi:∀ i,⟪U i,x⟫_ℝ ≠ t:=by
      intro i he
      exact hx (mem_iUnion.mpr ⟨i,(by simpa [Metric.mem_sphere] using hs),he⟩)
    have A6:∀ i:Fin n,∀ᶠ p:(Fin n -> E d) × ℝ in 𝓝 (U,t),
        (⟪p.1 i,x⟫_ℝ <= p.2 ↔ ⟪U i,x⟫_ℝ <= t):=by
      intro i
      have hc:Continuous (fun p:(Fin n -> E d) × ℝ => ⟪p.1 i,x⟫_ℝ) :=
        ((Lx i).comp KW).inner Jm
      rcases Ky (hi i) with h | h
      · filter_upwards [hc.continuousAt.eventually_lt Lm.continuousAt h] with p hp
        exact Ld hp.le h.le
      · filter_upwards [Lm.continuousAt.eventually_lt hc.continuousAt h] with p hp
        exact K2 (KM hp) (KM h)
    filter_upwards [Filter.eventually_all.mpr A6] with p hp
    exact d6.trans ((JZ fun _ => KR hp).trans d6.symm)
  · exact Eventually.of_forall (fun p => by
      simp [A,hs])
theorem rK (t:ℝ) (ht : |t| < 1) :
    ContinuousOn (fun U:Fin n -> E d => cdf U t) {U | ai U}:=by
  intro U hU
  have hc:Continuous (fun X:Fin n -> E d => (X,t)):=JV.prodMk Jm
  have hc':ContinuousAt (fun X:Fin n -> E d => (X,t)) U:=hc.continuousAt
  exact ((pl hU ht).comp (x:=U) hc').continuousWithinAt
theorem pX :
    IsCompact ({U:Fin n -> E d | ai U}:Set (Fin n -> E d)):=by
  convert isCompact_pi_infinite (s:=fun _:Fin n => Metric.sphere (0:E d) 1)
    (fun _ => isCompact_sphere (0:E d) 1) using 1
  ext U
  simp [ai]
theorem exists_minimizer {V:Fin n -> E d} (hV:ai V) {t:ℝ} (ht : |t| < 1) :
    ∃ U:Fin n -> E d,ai U ∧
      ∀ U':Fin n -> E d,ai U' -> cdf U t <= cdf U' t :=
  pX.exists_isMinOn ⟨V,hV⟩ (rK t ht)
theorem j4 {U:Fin n -> E d} {t:ℝ}
    (hd:0 < d) (ht:t < 1)
    (cR:∀ V:Fin n -> E d,ai V -> cdf U t <= cdf V t)
    (hU:ai U) {x:E d}
    (hx:‖x‖ = 1) (tJ:∀ i,⟪U i,x⟫_ℝ < t):Function.Injective U:=by
  classical
  intro i j hij
  by_contra dg
  let V:=Function.update U i x
  have hV:ai V:=by
    intro k
    by_cases hk:k = i
    · subst k; simpa [V] using hx
    · simpa [V,Function.update_of_ne hk] using hU k
  let A:=Metric.sphere (0:E d) 1 \ covered U t
  let B:=Metric.sphere (0:E d) 1 \ covered V t
  let O:Set (E d):={y | t < ⟪x,y⟫_ℝ} ∩ ⋂ k:Fin n,{y | ⟪U k,y⟫_ℝ < t}
  let P:=Metric.sphere (0:E d) 1 ∩ O
  have ho:IsOpen O:=(J3 Jm
    (Jm.inner JV)).inter
    (isOpen_iInter_of_finite fun k => J3 (Jm.inner JV) Jm)
  have tK:x ∈ P:=by
    refine ⟨by simpa [Metric.mem_sphere] using hx,?_,?_⟩
    · have yr:⟪x,x⟫_ℝ = 1:=by rw [Jl,hx]; norm_num
      show t < ⟪x,x⟫_ℝ
      rw [yr]; exact ht
    · exact mem_iInter.mpr tJ
  have A7:0 < av d P :=
    pos_iff_ne_zero.mpr (iN hd ho ⟨x,tK⟩)
  have A8:B ⊆ A:=by
    intro y hy
    obtain ⟨yD,Ct⟩:=d6.mp hy
    refine d6.mpr ⟨yD,?_⟩
    intro k
    by_cases hk:k = i
    · subst k
      have jg:j ≠ i:=fun e => dg e.symm
      rw [hij]
      simpa [V,Function.update_of_ne jg] using Ct j
    · simpa [V,Function.update_of_ne hk] using Ct k
  have A9:P ⊆ A \ B:=by
    rintro y ⟨tI,Dv,hold⟩
    have yD:‖y‖ = 1:=by simpa [Metric.mem_sphere] using tI
    have E9:y ∉ B:=by
      intro hy
      have hi:=(d6.mp hy).2 i
      have A_:t < ⟪x,y⟫_ℝ:=Dv
      exact (KM A_) (by simpa [V] using hi)
    exact ⟨d6.mpr ⟨yD,fun k => (mem_iInter.mp hold k).le⟩,E9⟩
  have Ba:0 < av d (A \ B):=A7.trans_le (measure_mono A9)
  have yE:MeasurableSet B :=
    cD.diff (dq V t)
  have hsum:=measure_diff_add_inter (μ:=av d) A yE
  rw [inter_eq_right.mpr A8] at hsum
  have ky:av d B < av d A:=by
    rw [<- hsum]
    rw [add_comm]
    exact ENNReal.lt_add_right (measure_ne_top _ _) Ba.ne'
  exact Kr (cR V hV) ky
end ag
namespace ag
noncomputable section
open Set Matrix
open scoped BigOperators InnerProductSpace RealInnerProductSpace
variable {n d:ℕ}
structure qC (U:Fin n -> E d) (t:ℝ):Prop where
  first:du U t ((aS d Set.univ).toReal) (ak d U t)
  normal:∀ e:E d,(∀ i,⟪U i,e⟫_ℝ = 0) -> ‖e‖ = 1 ->
    fc U t ((aS d Set.univ).toReal) (ak d U t) e
  reflection:o8 U t (ak d U t)
private theorem ot {W:Matrix (Fin n) (Fin n) ℝ}
    (h:∀ i j,W i j = W j i):W.IsHermitian:=by
  ext i j
  simpa using h j i
private theorem pY {W:Matrix (Fin n) (Fin n) ℝ}
    {w:Fin n -> ℝ} (h:∀ i j,W i j = w i * w j):W.PosSemidef:=by
  have hW:W = Matrix.vecMulVec w (star w):=by
    ext i j
    simp [h,Matrix.vecMulVec]
  rw [hW]
  exact Matrix.posSemidef_vecMulVec_self_star w
theorem ju {U:Fin n -> E d} {t:ℝ}
    (hn:3 <= n) (ea:n <= d + 1) (ht:0 < t) (wY:t < bW n)
    (cR:cO U t) (hinj:Function.Injective U)
    (tJ:∃ x:E d,‖x‖ = 1 ∧ ∀ i,⟪U i,x⟫_ℝ < t)
    (ha:qC U t):IsRegular U:=by
  letI:Nontrivial (Fin n):=Fin.nontrivial_iff_two_le.mpr (by omega)
  letI:Nonempty (Fin n):=⟨⟨0,by omega⟩⟩
  let W:Matrix (Fin n) (Fin n) ℝ:=ak d U t
  let c:=a_ U
  let a:=2 * t ^ 2 - 1
  have fk (i j:Fin n):W i j = W j i:=by
    by_cases hij:i = j
    · subst j; rfl
    · have jg:j ≠ i:=fun h => hij h.symm
      simpa [W,ak,hij,jg] using d9 d U t i j
  have mC:∀ ⦃i j:Fin n⦄,i ≠ j -> 0 <= W i j:=by
    intro i j hij
    simpa [W,ak,hij] using pj d U t i j
  have ix (i:Fin n):W i i = -∑ j ∈ Finset.univ.erase i,c i j * W i j:=by
    simp only [W,ak,if_true,c,a_]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_neg (Finset.mem_erase.mp hj).1.symm]
  have heq:=gF cR ENNReal.toReal_nonneg ha.first ix
  have wZ (j:Fin n):∑ i,W i j • U i = 0:=by
    simpa only [fk _ j] using heq j
  have wh:bV c W a:={
    sU:=o7 U
    eP:=by
      intro i j hij
      exact dh U cR.1 hinj hij
    mT:=fk
    weight_nonneg:=mC
    ru:=ix
    rz:=pd U W heq
    pg:=by
      intro i j hij hc rW
      simpa [W,ak,hij,Jt] using
        kS cR.1 ht (dh U cR.1 hinj hij) hc rW
  }
  have hP:=fl hn
  have ou:a < -(1 / (n - 1:ℝ)):=by
    dsimp [a]
    nlinarith [mul_pos (sub_pos.mpr wY) (show 0 < bW n + t by linarith)]
  have I9:(3:ℝ) <= (n:ℝ):=by exact_mod_cast hn
  have kn:0 < (n:ℝ) - 1:=by linarith
  have kj:a < 0:=ou.trans (neg_neg_of_pos (one_div_pos.mpr kn))
  have Cu:=wh.s_ cR.1 (by omega) ou
  have w0:=wh.oj kj Cu
  have qi {G:SimpleGraph (Fin n)} (hG:G.Preconnected)
      (yF:∀ i j,G.Adj i j -> gw c i j)
      {w:Fin n -> ℝ} (hw:0 < ∑ i,w i) (kl:∑ i,w i • U i = 0):IsRegular U:=by
    refine ⟨cR.1,?_⟩
    have h:=gL (by simpa using (show 1 < n by omega))
      U cR.1 hG yF hw.ne' kl
    simpa [neg_div] using h
  by_cases eQ:Submodule.span ℝ (range U) = ⊤
  · have cS:n <= Module.finrank ℝ (Submodule.span ℝ (range U)) + 1:=by
      rw [eQ,LG,Jt,Fintype.card_fin]
      exact ea
    obtain ⟨w,hw,qQ⟩:=wh.qE kj Cu cS heq
    have jB:W.PosSemidef:=pY qQ
    obtain ⟨u7,kl⟩:=fX U hw qQ wZ
    have kR (i j:Fin n) (hij:i ≠ j):a8 W i j :=
      ⟨hij,by rw [qQ]; exact mul_pos (hw _) (hw _)⟩
    have Dw:n = d + 1:=by
      simpa [Jt] using
        eI hw kl eQ
          (by simpa [Jt] using ea)
    obtain ⟨x,hx,j_⟩:=tJ
    obtain ⟨l,y,hy,_,rb⟩:=gu
      hw kl eQ (by simpa [Jt] using Dw) ht hx j_
    let G:SimpleGraph (Fin n):={
      Adj:=fun i j => i ≠ j ∧ (i = l ∨ j = l)
      symm:=⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
      loopless:=⟨fun _ h => h.1 rfl⟩
    }
    have hG:G.Preconnected:=by
      have Cv (i:Fin n):G.Reachable i l:=by
        by_cases hi:i = l
        · subst i; exact SimpleGraph.Reachable.refl _
        · exact (show G.Adj i l from ⟨hi,Or.inr rfl⟩).reachable
      intro i j
      exact (Cv i).trans (Cv j).symm
    refine qi hG ?_ u7 kl
    intro i j tL k bk bC
    rcases tL.2 with hi | hj
    · have wj:iO U t j k :=
        ⟨y,⟨rb j (by simpa [hi] using tL.1.symm),
          rb k (by simpa [hi] using bk)⟩,hy⟩
      exact (ha.reflection.rJ jB j i (kR j i tL.1.symm) k bC bk
        (kR j k bC.symm) wj).symm
    · have wj:iO U t i k :=
        ⟨y,⟨rb i (by simpa [hj] using tL.1),
          rb k (by simpa [hj] using bC)⟩,hy⟩
      exact ha.reflection.rJ jB i j (kR i j tL.1) k bk bC
        (kR i k bk.symm) wj
  · let L:=Submodule.span ℝ (range U)
    have u5:Lᗮ ≠ ⊥:=fun h => eQ (Submodule.orthogonal_eq_bot_iff.mp h)
    obtain ⟨x,hx,Dx⟩:=(Submodule.ne_bot_iff _).mp u5
    let e:E d:=‖x‖⁻¹ • x
    have tK:0 < ‖x‖:=norm_pos_iff.mpr Dx
    have he:‖e‖ = 1:=by simp [e,Jy,tK.ne']
    have vu (i:Fin n):⟪U i,e⟫_ℝ = 0:=by
      have hi:=(L.mem_orthogonal x).mp hx (U i) (Submodule.subset_span (mem_range_self i))
      simp [e,Jk,hi]
    have jB:W.PosSemidef:=l6 cR ENNReal.toReal_nonneg
      (ot fk) vu (ha.normal e vu he)
    obtain ⟨w,hw,qQ⟩:=gM w0 jB
      (fun i j hij => ⟨hij.2,ha.reflection.minor jB i j hij⟩)
    obtain ⟨u7,kl⟩:=fX U hw qQ wZ
    refine qi w0 ?_ u7 kl
    intro i j hij k bk bC
    have pZ:a8 W i k:=⟨bk.symm,by rw [qQ]; exact mul_pos (hw _) (hw _)⟩
    have Dy:0 < ax d U t i k:=by
      simpa [W,ak,bk.symm] using pZ.2
    have hr:=(gV d U t i k Dy).mono inter_subset_left
    exact ha.reflection.rJ jB i j hij k bk bC pZ
      (lh eQ hr)
end
end ag
open scoped BigOperators InnerProductSpace
open Set
namespace ag
noncomputable section
variable {n d:ℕ} {U:Fin n -> E d}
theorem gW (hn:1 < n):0 < aL n:=by
  have mX:(1:ℝ) < n:=by exact_mod_cast hn
  exact div_pos J8 (sub_pos.mpr mX)
theorem eA (hn:1 < n) :
    aL n * ((n:ℝ) - 1) = 1:=by
  have mX:(1:ℝ) < n:=by exact_mod_cast hn
  unfold aL
  exact JF _ (sub_pos.mpr mX).ne'
theorem gx (hU:IsRegular U) (a:Fin n -> ℝ) (i:Fin n) :
    ⟪U i,∑ j,a j • U j⟫_ℝ =
      (1 + aL n) * a i - aL n * (∑ j,a j):=by
  classical
  rw [K6,Finset.mul_sum]
  rw [show (1 + aL n) * a i =
      ∑ j:Fin n,(if j = i then (1 + aL n) * a i else 0) by simp,
      <- Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h:j = i
  · subst j
    simp [Jk,Jl,hU.1 i]
    ring
  · simp [h,Jk,hU.2 i j (Ne.symm h),aL]
    ring
theorem qG (hn:1 < n) (hU:IsRegular U):∑ i,U i = 0:=by
  have h (i:Fin n):⟪U i,∑ j,U j⟫_ℝ = 0:=by
    have hsum:=gx hU (fun _ => 1) i
    simp at hsum
    rw [hsum]
    linarith [eA hn]
  apply (inner_self_eq_zero (𝕜:=ℝ)).mp
  rw [KX]
  exact Finset.sum_eq_zero (fun i _ => h i)
theorem fq (hn:1 < n) (hU:IsRegular U) (x:E d) :
    ∑ i,⟪U i,x⟫_ℝ = 0:=by
  rw [<- KX,qG hn hU,Ki]
theorem nT (hn:1 < n) (hU:IsRegular U)
    {a:Fin n -> ℝ} (ha:∑ i,a i • U i = 0) (i j:Fin n):a i = a j:=by
  have h:=fun k => gx hU a k
  simp only [ha,Lf] at h
  have hmul:(1 + aL n) * (a i - a j) = 0:=by linarith [h i,h j]
  have bE:=gW hn
  exact K8.mp ((mul_eq_zero.mp hmul).resolve_left (by linarith))
theorem rn {U:Fin (d + 1) -> E d} (hd:0 < d) (hU:IsRegular U) :
    Submodule.span ℝ (Set.range U) = ⊤:=by
  classical
  have qD:LinearIndependent ℝ (fun i:Fin d => U i.castSucc):=by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    let b:Fin (d + 1) -> ℝ:=Fin.snoc a 0
    have hb:∑ j,b j • U j = 0:=by
      rw [Fin.sum_univ_castSucc]
      simpa [b] using ha
    simpa [b] using nT (by omega:1 < d + 1) hU hb i.castSucc (Fin.last d)
  have ht:=qD.span_eq_top_of_card_eq_finrank' (by simp)
  apply top_unique
  rw [<- ht]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i.castSucc,rfl⟩
private theorem p0 (eQ:Submodule.span ℝ (Set.range U) = ⊤)
    {x y:E d} (h:∀ i,⟪U i,x⟫_ℝ = ⟪U i,y⟫_ℝ):x = y:=by
  have mV:x - y ∈ (Submodule.span ℝ (Set.range U))ᗮ:=by
    apply Submodule.sub_mem_orthogonal_of_inner_right
    intro v
    obtain ⟨v,hv⟩:=v
    simp only
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩:=hv
      exact h i
    | zero => simp
    | add u v _ _ hu hv => simp [J4,hu,hv]
    | smul c u _ hu => simp [Jo,hu]
  rw [eQ,Submodule.top_orthogonal_eq_bot,Submodule.mem_bot] at mV
  exact K8.mp mV
theorem td {U:Fin (d + 1) -> E d} (hd:0 < d) (hU:IsRegular U) (x:E d) :
    (∑ i,⟪U i,x⟫_ℝ • U i) = (1 + aL (d + 1)) • x:=by
  apply p0 (rn hd hU)
  intro i
  rw [gx hU,fq (by omega) hU,Jk]
  ring
theorem qj {U:Fin (d + 1) -> E d} (hd:0 < d) (hU:IsRegular U)
    {x:E d} (hx:‖x‖ = 1) :
    ∑ i,(⟪U i,x⟫_ℝ)^2 = 1 + aL (d + 1):=by
  have h:=congrArg (fun z:E d => ⟪z,x⟫_ℝ) (td hd hU x)
  simpa [KX,Jo,Jl,hx,pow_two] using h
theorem qH (hn:1 < n) (hU:IsRegular U) (x:E d) :
    ∃ i,0 <= ⟪U i,x⟫_ℝ:=by
  by_contra! h
  haveI:Nonempty (Fin n):=⟨⟨0,by omega⟩⟩
  have kj:∑ i,⟪U i,x⟫_ℝ < 0:=Finset.sum_neg (fun i _ => h i) Finset.univ_nonempty
  rw [fq hn hU] at kj
  exact (lt_irrefl 0) kj
theorem nU {U:Fin (d + 1) -> E d} (hd:0 < d) (hU:IsRegular U)
    {x:E d} (hx:‖x‖ = 1) :
    (∀ i,⟪U i,x⟫_ℝ <= aL (d + 1)) ↔ ∃ j,x = -U j:=by
  let c:=aL (d + 1)
  let p:Fin (d + 1) -> ℝ:=fun i => ⟪U i,x⟫_ℝ
  have I0:0 < c:=gW (by omega)
  have sZ:∑ i,p i = 0:=fq (by omega) hU x
  have yG:∑ i,(p i)^2 = 1 + c:=qj hd hU hx
  have vl:((d + 1:ℕ):ℝ) * c = 1 + c:=by
    have h:=eA (n:=d + 1) (by omega)
    change c * (((d + 1:ℕ):ℝ) - 1) = 1 at h
    linarith
  change (∀ i,p i <= c) ↔ ∃ j,x = -U j
  constructor
  · intro hp
    have yH (i) : -1 <= p i:=by
      have h:=JK (U i) x
      rw [hU.1 i,hx,mul_one] at h
      exact (abs_le.mp h).1
    have hs:∑ i,(c - p i) * (p i + 1) = 0:=by
      calc
        _ = ∑ i,(c + (c - 1) * p i - (p i)^2):=by
          apply Finset.sum_congr rfl
          intros
          ring
        _ = 0:=by
          rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,sZ,yG]
          simpa using K8.mpr vl
    have hz (i):(c - p i) * (p i + 1) = 0:=by
      apply Kl _ (Jx (sub_nonneg.mpr (hp i)) (by linarith [yH i]))
      have h:=Finset.single_le_sum (f:=fun j => (c - p j) * (p j + 1))
        (fun j _ => Jx (sub_nonneg.mpr (hp j)) (by linarith [yH j])) (Finset.mem_univ i)
      rwa [hs] at h
    have kj:∃ j,p j = -1:=by
      by_contra! H
      have hc':∀ j,p j = c:=by
        intro j
        rcases mul_eq_zero.mp (hz j) with h | h
        · linarith
        · exact False.elim (H j (by linarith))
      simp only [hc',Finset.sum_const,Finset.card_univ,Fintype.card_fin,LQ] at sZ
      linarith
    obtain ⟨j,hj⟩:=kj
    refine ⟨j,?_⟩
    have Fa:‖-U j‖ = 1:=by simpa only [norm_neg] using hU.1 j
    symm
    apply (Kg (𝕜:=ℝ) Fa hx).mp
    change ⟪-U j,x⟫_ℝ = 1
    rw [inner_neg_left]
    linarith
  · rintro ⟨j,rfl⟩ i
    by_cases h:i = j
    · subst i
      simp [p,K0,Jl,hU.1 j]
      linarith
    · simp [p,K0,hU.2 i j h,c,aL]
theorem mD {U:Fin (d + 1) -> E d} (hd:0 < d) (hU:IsRegular U)
    {x:E d} (hx:‖x‖ = 1):∃ i,aL (d + 1) <= ⟪U i,x⟫_ℝ:=by
  by_contra! h
  obtain ⟨j,rfl⟩:=(nU hd hU hx).mp (fun i => (h i).le)
  obtain ⟨i,hij⟩:=Fintype.exists_ne_of_one_lt_card (by simpa using hd) j
  have hi:=h i
  rw [K0,hU.2 i j hij,neg_neg] at hi
  exact (lt_irrefl _) hi
private theorem gb
    {t r:ℝ}
    (tM:∀ x:E d,‖x‖ = 1 -> ∃ i,r <= ⟪U i,x⟫_ℝ)
    (ht:t <= r)
    (hr:∀ i,av d
      (Metric.sphere 0 1 ∩ {x | ⟪U i,x⟫_ℝ = r}) = 0) :
    cdf U t = 0:=by
  unfold cdf
  apply MeasureTheory.measure_mono_null _ (MeasureTheory.measure_iUnion_null hr)
  intro x hx
  obtain ⟨yI,k4⟩:=d6.mp hx
  obtain ⟨i,hi⟩:=tM x yI
  exact Set.mem_iUnion.mpr ⟨i,⟨hx.1,Kl ((k4 i).trans ht) hi⟩⟩
theorem fU
    (hn:1 < n) (hU:IsRegular U) {t:ℝ} (ht:t <= 0)
    (hr:∀ i,av d
      (Metric.sphere 0 1 ∩ {x | ⟪U i,x⟫_ℝ = 0}) = 0) :
    cdf U t = 0 :=
  gb (fun x _ => qH hn hU x) ht hr
theorem h5
    {U:Fin (d + 1) -> E d} (hd:0 < d) (hU:IsRegular U)
    {t:ℝ} (ht:t <= aL (d + 1))
    (hr:∀ i,av d
      (Metric.sphere 0 1 ∩ {x | ⟪U i,x⟫_ℝ = aL (d + 1)}) = 0) :
    cdf U t = 0 :=
  gb (fun _ hx => mD hd hU hx) ht hr
theorem lJ (hn:1 < n) (hU:IsRegular U)
    {t:ℝ} (ht:t <= 0):cdf U t = 0 :=
  fU hn hU ht (fun i =>
    c0 (hU.1 i) (by norm_num))
theorem ov {U:Fin (d + 1) -> E d} (hd:2 <= d)
    (hU:IsRegular U) {t:ℝ} (ht:t <= aL (d + 1)) :
    cdf U t = 0:=by
  apply h5 (by omega) hU ht
  intro i
  apply c0 (hU.1 i)
  rw [JL (gW (by omega))]
  have tN:(2:ℝ) <= d:=by exact_mod_cast hd
  unfold aL
  push_cast
  apply (LH (by linarith:0 < ((d:ℝ) + 1 - 1))).mpr
  linarith
theorem mE (hn:1 < n) (hU:ai U)
    (β:Fin n -> ℝ) (ν:Fin n -> E d) (h:Fin n -> ℝ) (t:ℝ)
    (rg:∀ i,0 < β i) (rh:∑ i,β i = 1)
    (yJ:∑ i,β i • U i = 0) (hν:∀ i,‖ν i‖ = 1)
    (hf:∀ i j,j ≠ i -> ⟪U j,ν i⟫_ℝ = h i)
    (ht:∀ i,t <= h i) :
    t <= aL n ∧ (t = aL n -> IsRegular U):=by
  classical
  have uL (i:Fin n):∑ j ∈ Finset.univ.erase i,β j = 1 - β i:=by
    have h₁:=Finset.sum_erase_add Finset.univ β (Finset.mem_univ i)
    rw [rh] at h₁
    linarith
  have yK (i:Fin n):0 < 1 - β i:=by
    obtain ⟨j,jg⟩:=Fintype.exists_ne_of_one_lt_card (by simpa using hn) i
    rw [<- uL]
    refine Finset.sum_pos' (fun j _ => (rg j).le) ⟨j,?_,rg j⟩
    simp [jg]
  have uM (i:Fin n) :
      (1 - β i) * h i = -β i * ⟪U i,ν i⟫_ℝ:=by
    have h₁:=congrArg (fun x:E d => ⟪x,ν i⟫_ℝ) yJ
    simp only [KX,Jo,Ki] at h₁
    rw [<- Finset.sum_erase_add _ _ (Finset.mem_univ i)] at h₁
    have h₂:∑ j ∈ Finset.univ.erase i,β j * ⟪U j,ν i⟫_ℝ =
        ∑ j ∈ Finset.univ.erase i,β j * h i:=by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [hf i j (Finset.ne_of_mem_erase hj)]
    rw [h₂,<- Finset.sum_mul,uL] at h₁
    linarith
  have bI (i:Fin n):(1 - β i) * h i <= β i:=by
    have hp:=JK (U i) (ν i)
    rw [hU i,hν i,mul_one] at hp
    have hl:=(abs_le.mp hp).1
    rw [uM]
    nlinarith [Jx (rg i).le (show 0 <= ⟪U i,ν i⟫_ℝ + 1 by linarith)]
  have yL (i:Fin n):(1 - β i) * t <= β i :=
    (Jn (ht i) (yK i).le).trans (bI i)
  have hsum:(∑ i,(1 - β i) * t) = ((n:ℝ) - 1) * t:=by
    rw [<- Finset.sum_mul,Finset.sum_sub_distrib,rh]
    simp
  have Fb:((n:ℝ) - 1) * t <= 1:=by
    calc
      _ = (∑ i,(1 - β i) * t):=hsum.symm
      _ <= ∑ i,β i:=Finset.sum_le_sum (fun i _ => yL i)
      _ = 1:=rh
  have mX:(1:ℝ) < n:=by exact_mod_cast hn
  refine ⟨(KD (sub_pos.mpr mX)).mpr (by simpa only [JU] using Fb),?_⟩
  intro Cw
  have r2 (i:Fin n):(1 - β i) * t = β i:=by
    have hz:∑ j,(β j - (1 - β j) * t) = 0:=by
      rw [Finset.sum_sub_distrib,rh,hsum,Cw,JU,
        eA hn,Ks]
    have hm:=Finset.single_le_sum (f:=fun j => β j - (1 - β j) * t)
      (fun j _ => sub_nonneg.mpr (yL j)) (Finset.mem_univ i)
    rw [hz] at hm
    linarith [yL i]
  have hh (i:Fin n):h i = t:=by
    have kj:(1 - β i) * (h i - t) <= 0:=by linarith [bI i,r2 i]
    have h':=nonpos_of_mul_nonpos_right kj (yK i)
    linarith [ht i]
  have Fc (i:Fin n):ν i = -U i:=by
    have h₁:=uM i
    rw [hh i,r2 i] at h₁
    have h2:β i * (⟪U i,ν i⟫_ℝ + 1) = 0:=by linarith
    have h3:=(mul_eq_zero.mp h2).resolve_left (rg i).ne'
    have bm:‖-U i‖ = 1:=by simpa using hU i
    symm
    apply (Kg (𝕜:=ℝ) bm (hν i)).mp
    rw [inner_neg_left]
    linarith
  refine ⟨hU,?_⟩
  intro i j hij
  have h₁:=hf j i hij
  rw [Fc j,K0,hh j,Cw] at h₁
  have k3:⟪U i,U j⟫_ℝ = -(aL n):=by linarith
  exact k3
private def j5 (U:Fin n -> E d):E d →ₗ[ℝ] (Fin n -> ℝ) :=
  LinearMap.pi (fun i => innerₗ (E d) (U i))
@[simp] private theorem wk (U:Fin n -> E d) (x:E d) (i:Fin n) :
    j5 U x i = ⟪U i,x⟫_ℝ:=rfl
private theorem e6 {t:ℝ} (ht:0 < t)
    (hc:∀ x:E d,‖x‖ = 1 -> ∃ i,t <= ⟪U i,x⟫_ℝ)
    {x:E d} (hx:x ≠ 0):∃ i,0 < ⟪U i,x⟫_ℝ:=by
  have hp:0 < ‖x‖:=norm_pos_iff.mpr hx
  have bm:‖‖x‖⁻¹ • x‖ = 1:=by
    rw [Jy,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),JA hp.ne']
  obtain ⟨i,hi⟩:=hc _ bm
  rw [Jk] at hi
  exact ⟨i,KH (ht.trans_le hi) (inv_nonneg.mpr hp.le)⟩
private theorem gd {t:ℝ} (ht:0 < t)
    (hc:∀ x:E d,‖x‖ = 1 -> ∃ i,t <= ⟪U i,x⟫_ℝ) :
    Function.Injective (j5 U):=by
  apply LinearMap.ker_eq_bot.mp
  apply Kl _ bot_le
  intro x hx
  rw [Submodule.mem_bot]
  by_contra qR
  obtain ⟨i,hi⟩:=e6 ht hc qR
  have hzero:=congrFun (LinearMap.mem_ker.mp hx) i
  simp at hzero
  linarith
theorem lK (hn:0 < n) {t:ℝ} (ht:0 < t)
    (hc:∀ x:E d,‖x‖ = 1 -> ∃ i,t <= ⟪U i,x⟫_ℝ):d < n:=by
  classical
  have hi:=gd ht hc
  have h:d <= n:=by
    simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi
  by_contra! h'
  have heq:d = n:=Kl h h'
  have hs:Function.Surjective (j5 U) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [heq])).mp hi
  obtain ⟨x,hx⟩:=hs (fun _ => -1)
  have qR:x ≠ 0:=by
    intro h0
    subst x
    let i:Fin n:=⟨0,hn⟩
    have xV:=congrFun hx i
    simp at xV
  obtain ⟨i,hi⟩:=e6 ht hc qR
  have k4:=congrFun hx i
  simp at k4
  linarith
theorem ow {U:Fin (d + 1) -> E d} (hd:0 < d)
    (hU:ai U) {t:ℝ} (ht:0 < t)
    (hc:∀ x:E d,‖x‖ = 1 -> ∃ i,t <= ⟪U i,x⟫_ℝ) :
    t <= aL (d + 1) ∧ (t = aL (d + 1) -> IsRegular U):=by
  classical
  let F:(Fin (d + 1) -> ℝ) →ₗ[ℝ] E d:={
    toFun:=fun z => ∑ i,z i • U i
    map_add':=fun a b => by simp [Pi.add_apply,Lj,Finset.sum_add_distrib]
    map_smul':=fun r a => by simp [Pi.smul_apply,JH,Finset.smul_sum] }
  have hF:¬ Function.Injective F:=by
    intro h
    have hf:d + 1 <= d:=by
      simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective h
    omega
  obtain ⟨z,w,vv,dg⟩:=Function.not_injective_iff.mp hF
  let a:=z - w
  have ha:a ≠ 0:=sub_ne_zero.mpr dg
  have Fd:F a = 0:=by simp [a,vv]
  obtain ⟨k,hk⟩:∃ k,a k ≠ 0:=by
    by_contra! H
    exact ha (funext H)
  let s:ℝ:=if 0 < a k then 1 else -1
  let b:Fin (d + 1) -> ℝ:=s • a
  have w1:∑ i,b i • U i = 0:=by
    change F b = 0
    simp [b,Fd]
  have vw:0 < b k:=by
    change 0 < s * a k
    by_cases h:0 < a k
    · simp [s,h]
    · simpa [s,h] using (JQ (LU h) hk:a k < 0)
  let Q:(Fin (d + 1) -> ℝ) →ₗ[ℝ] ℝ:={
    toFun:=fun z => ∑ i,b i * z i
    map_add':=fun a c => by simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    map_smul':=fun r a => by
      simp [Pi.smul_apply,Finset.mul_sum,Lb] }
  have yM:Function.Surjective Q:=by
    intro y
    refine ⟨fun i => if i = k then y / b k else 0,?_⟩
    change ∑ i,b i * (if i = k then y / b k else 0) = y
    rw [Fintype.sum_eq_single k]
    · simp [Kz,Lb,J_ vw.ne']
    · intro i hi
      simp [hi]
  have yN:Module.finrank ℝ (LinearMap.range Q) = 1:=by
    rw [LinearMap.range_eq_top.mpr yM]
    simp
  have Bb:Module.finrank ℝ (LinearMap.ker Q) = d:=by
    have hh:=LinearMap.finrank_range_add_finrank_ker Q
    rw [yN] at hh
    simp only [Module.finrank_pi,Fintype.card_fin] at hh
    omega
  have sA:(LinearMap.range (j5 U)) = (LinearMap.ker Q):=by
    apply Submodule.eq_of_le_of_finrank_le
    · intro v hv
      obtain ⟨x,rfl⟩:=LinearMap.mem_range.mp hv
      apply LinearMap.mem_ker.mpr
      change ∑ i,b i * ⟪U i,x⟫_ℝ = 0
      simpa only [KX,Jo,Ki] using
        congrArg (fun y:E d => ⟪y,x⟫_ℝ) w1
    · rw [Bb,LinearMap.finrank_range_of_inj (gd ht hc)]
      simp
  have tk (i:Fin (d + 1)):0 < b i:=by
    by_contra! hi
    have pZ:i ≠ k:=by
      intro h
      subst i
      linarith
    let p:Fin (d + 1) -> ℝ:=fun j =>
      (if j = i then -b k else 0) + (if j = k then b i else 0)
    have Fe:p ∈ (LinearMap.ker Q):=by
      apply LinearMap.mem_ker.mpr
      change ∑ j,b j * ((if j = i then -b k else 0) + (if j = k then b i else 0)) = 0
      have hsum (l:Fin (d + 1)) (y:ℝ) :
          ∑ j,b j * (if j = l then y else 0) = b l * y:=by
        rw [Fintype.sum_eq_single l]
        · simp
        · intro j hj
          simp [hj]
      simp only [mul_add,Finset.sum_add_distrib,hsum]
      ring
    have dB:p ∈ (LinearMap.range (j5 U)):=by rwa [sA]
    obtain ⟨x,hx⟩:=LinearMap.mem_range.mp dB
    have qR:x ≠ 0:=by
      intro h0
      subst x
      have k4:=congrFun hx i
      simp [p,pZ] at k4
      linarith
    obtain ⟨j,hj⟩:=e6 ht hc qR
    have kj:p j <= 0:=by
      unfold p
      split_ifs <;> linarith
    have k4:=congrFun hx j
    simp at k4
    linarith
  let B:=∑ j,b j
  have hB:0 < B :=
    Finset.sum_pos (fun j _ => tk j) Finset.univ_nonempty
  let β:Fin (d + 1) -> ℝ:=fun j => B⁻¹ * b j
  have rg (j):0 < β j:=mul_pos (inv_pos.mpr hB) (tk j)
  have rh:∑ j,β j = 1:=by
    simp only [β,<- Finset.mul_sum]
    exact JA hB.ne'
  have yJ:∑ j,β j • U j = 0:=by
    simp only [β,<- JH,<- Finset.smul_sum,w1,Lz]
  have hex (i:Fin (d + 1)) :
      ∃ ν:E d,∃ h:ℝ,
        ‖ν‖ = 1 ∧ (∀ j,j ≠ i -> ⟪U j,ν⟫_ℝ = h) ∧ t <= h:=by
    let p:Fin (d + 1) -> ℝ:=fun j => 1 - (if j = i then B / b i else 0)
    have Fe:p ∈ (LinearMap.ker Q):=by
      apply LinearMap.mem_ker.mpr
      change ∑ j,b j * (1 - (if j = i then B / b i else 0)) = 0
      have xW:∑ j,b j * (if j = i then B / b i else 0) = B:=by
        rw [Fintype.sum_eq_single i]
        · simp [Kz,Lb,J_ (tk i).ne']
        · intro j hj
          simp [hj]
      simp only [mul_sub,mul_one,Finset.sum_sub_distrib,xW]
      exact Ks B
    have dB:p ∈ (LinearMap.range (j5 U)):=by rwa [sA]
    obtain ⟨x,hx⟩:=LinearMap.mem_range.mp dB
    have k4 (j):⟪U j,x⟫_ℝ = p j:=congrFun hx j
    have qR:x ≠ 0:=by
      intro h0
      obtain ⟨j,hj⟩:=Fintype.exists_ne_of_one_lt_card (by simpa using hd) i
      subst x
      have jg:=k4 j
      simp [p,hj] at jg
    have tK:=norm_pos_iff.mpr qR
    let ν:=‖x‖⁻¹ • x
    have hν:‖ν‖ = 1:=by
      simp [ν,Jy,Real.norm_of_nonneg (inv_nonneg.mpr tK.le),tK.ne']
    refine ⟨ν,‖x‖⁻¹,hν,?_,?_⟩
    · intro j hj
      simp [ν,Jk,k4 j,p,hj]
    · obtain ⟨j,hj⟩:=hc ν hν
      apply hj.trans
      change ⟪U j,‖x‖⁻¹ • x⟫_ℝ <= ‖x‖⁻¹
      rw [Jk,k4 j]
      have hp:p j <= 1:=by
        apply sub_le_self
        by_cases h:j = i
        · simp [h,JN hB.le (tk i).le]
        · simp [h]
      simpa using Jn hp (inv_nonneg.mpr tK.le)
  choose ν h hν hf pP using hex
  exact mE (by omega) hU β ν h t rg rh yJ hν hf pP
theorem nV (hn:3 <= n) (ea:n <= d + 1)
    (hU:ai U) {t:ℝ} (ht:0 < t)
    (Bc:n = d + 1 -> aL n < t) :
    ∃ x:E d,‖x‖ = 1 ∧ ∀ i,⟪U i,x⟫_ℝ < t:=by
  by_contra! hc
  have mX:=lK (by omega) ht hc
  have dg:n = d + 1:=by omega
  have pP:=Bc dg
  subst n
  have hbound:=(ow (by omega) hU ht hc).1
  linarith
end
end ag
open scoped BigOperators InnerProductSpace
open Set MeasureTheory
namespace ag
noncomputable section
variable {d n:ℕ}
theorem qk {U V:Fin n -> E d}
    (h:∀ i j,⟪U i,U j⟫_ℝ = ⟪V i,V j⟫_ℝ) :
    ∃ A:E d ≃ₗᵢ[ℝ] E d,∀ i,A (U i) = V i:=by
  let f:=Fintype.linearCombination ℝ U
  let g:=Fintype.linearCombination ℝ V
  have hn:∀ a,‖g a‖ = ‖f a‖:=by
    intro a
    rw [La,La]
    congr 1
    simp only [f,g,Fintype.linearCombination_apply,K6,KX,
      Jo,Jk,h]
  have oo:LinearMap.ker f <= LinearMap.ker g:=by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    have he:=hn a
    rw [ha,norm_zero] at he
    exact norm_eq_zero.mp he
  let L:=((LinearMap.ker f).liftQ g oo).comp (f.quotKerEquivRange.symm.toLinearMap)
  have hL (a:Fin n -> ℝ) (ha:f a ∈ LinearMap.range f) :
      L ⟨f a,ha⟩ = g a:=by
    simp only [L,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  let A₀:LinearMap.range f →ₗᵢ[ℝ] E d :=
    { toLinearMap:=L
      norm_map':=by
        rintro ⟨x,hx⟩
        obtain ⟨a,rfl⟩:=LinearMap.mem_range.mp hx
        rw [hL a hx]
        exact hn a }
  let A₁:=A₀.extend
  let A:=LinearIsometryEquiv.ofSurjective A₁
    (LinearMap.injective_iff_surjective.mp A₁.injective)
  refine ⟨A,?_⟩
  intro i
  let a:Fin n -> ℝ:=Pi.single i 1
  have ha:f a = U i:=by simp [f,a]
  have hb:g a = V i:=by simp [g,a]
  rw [<- ha,<- hb]
  change A₀.extend (f a) = g a
  rw [<- hL a (LinearMap.mem_range_self f a)]
  exact A₀.extend_apply ⟨f a,LinearMap.mem_range_self f a⟩
theorem p3 {U V:Fin n -> E d} (hV:IsRegular V) :
    IsRegular U ↔ ∃ A:E d ≃ₗᵢ[ℝ] E d,∀ i,A (U i) = V i:=by
  constructor
  · intro hU
    apply qk
    intro i j
    by_cases h:i = j
    · subst j
      simp [Jl,hU.1 i,hV.1 i]
    · exact (hU.2 i j h).trans (hV.2 i j h).symm
  · rintro ⟨A,hA⟩
    refine ⟨fun i => ?_,fun i j hij => ?_⟩
    · rw [<- A.norm_map,hA]
      exact hV.1 i
    · rw [<- A.inner_map_map,hA,hA]
      exact hV.2 i j hij
theorem qI {U V:Fin n -> E d}
    (A:E d ≃ₗᵢ[ℝ] E d) (hA:∀ i,A (U i) = V i) (t:ℝ) :
    cdf U t = cdf V t:=by
  let S (W:Fin n -> E d):=Metric.sphere (0:E d) 1 \ covered W t
  have i6:A ⁻¹' S V = S U:=by
    ext x
    simp only [mem_preimage,S,d6,A.norm_map]
    simp_rw [<- hA,A.inner_map_map]
  change av d (S U) = av d (S V)
  rw [<- i6]
  exact fW A (cD.diff (dq V t))
theorem nP {U V:Fin n -> E d} (hU:IsRegular U)
    (hV:IsRegular V) (t:ℝ):cdf U t = cdf V t:=by
  obtain ⟨A,hA⟩:=(p3 hV).1 hU
  exact qI A hA t
end
end ag
namespace ag
noncomputable section
open Set Metric MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal
variable {n d:ℕ}
def bY (n d:ℕ) (t:ℝ):Prop :=
  0 < t ∧ t < bW n ∧ (n = d + 1 -> aL n < t)
def c8:Prop :=
  ∀ {n d:ℕ} {U:Fin n -> E d} {t:ℝ},3 <= n -> n <= d + 1 ->
    bY n d t -> cO U t -> Function.Injective U -> qC U t
def cL:Prop :=
  ∀ {n d:ℕ} (I_:3 <= n) (I4:n <= d + 1) {V:Fin n -> E d},
    IsRegular V -> ∀ t:ℝ,-1 <= t -> t <= 1 ->
      (∀ U:Fin n -> E d,ai U -> cdf V t <= cdf U t)
theorem h6 {U:Fin n -> E d} {t:ℝ}
    (hn:3 <= n) (ea:n <= d + 1) (hU:ai U)
    (ht:bY n d t) :
    ∃ x:E d,‖x‖ = 1 ∧ ∀ i,⟪U i,x⟫_ℝ < t :=
  nV hn ea hU ht.1 ht.2.2
theorem ko {U V:Fin n -> E d} {t:ℝ}
    (hn:3 <= n) (ea:n <= d + 1) (hU:ai U) (hV:IsRegular V)
    (ht:¬ bY n d t):cdf V t <= cdf U t:=by
  by_cases wY:bW n <= t
  · exact pW hn hU hV wY
  by_cases tO:t <= 0
  · rw [lJ (by omega) hV tO]
    exact zero_le
  have yO:n = d + 1 ∧ t <= aL n:=by
    by_contra H
    push_neg at H
    exact ht ⟨KO tO,KO wY,H⟩
  obtain ⟨heq,yO⟩:=yO
  subst n
  rw [ov (by omega) hV yO]
  exact zero_le
theorem gN (H:c8)
    {U V:Fin n -> E d} {t:ℝ}
    (hn:3 <= n) (ea:n <= d + 1) (hU:ai U) (hV:IsRegular V)
    (ht:bY n d t) :
    cdf V t <= cdf U t ∧ (cdf U t = cdf V t ↔ IsRegular U):=by
  have gf:t < 1:=ht.2.1.trans (f3 hn)
  have Bd : |t| < 1:=by simpa [JL ht.1] using gf
  have d2 {X:Fin n -> E d} (hm:cO X t):IsRegular X:=by
    have tJ:=h6 hn ea hm.1 ht
    obtain ⟨x,hx,j_⟩:=tJ
    have hi:=j4 (by omega) gf hm.2 hm.1 hx j_
    exact ju hn ea ht.1 ht.2.1 hm hi
      ⟨x,hx,j_⟩ (H hn ea ht hm hi)
  obtain ⟨X,hX,cR⟩:=exists_minimizer hV.1 Bd
  have Cx:=nP (d2 ⟨hX,cR⟩) hV t
  have hc:cdf V t <= cdf U t:=Cx ▸ cR U hU
  refine ⟨hc,?_⟩
  constructor
  · intro heq
    exact d2 ⟨hU,fun Y hY => by
      rw [heq,<- Cx]
      exact cR Y hY⟩
  · intro h
    exact nP h hV t
theorem h7 (H:c8)
    {U V:Fin n -> E d} {t:ℝ}
    (hn:3 <= n) (ea:n <= d + 1) (hU:ai U) (hV:IsRegular V) :
    cdf V t <= cdf U t:=by
  by_cases ht:bY n d t
  · exact (gN H hn ea hU hV ht).1
  · exact ko hn ea hU hV ht
theorem i7 (H:c8) :
    cL:=by
  intro n d hn ea V hV t _ _
  exact fun U hU => h7 H hn ea hU hV
theorem gO:bW 3 = aL 3:=by
  rw [bW]
  have h:((3:ℝ) - 2) / (2 * ((3:ℝ) - 1)) = (1 / 2:ℝ) ^ 2:=by norm_num
  rw [show (((3:ℕ):ℝ) - 2) / (2 * (((3:ℕ):ℝ) - 1)) = (1 / 2:ℝ) ^ 2 by
    exact h,Real.sqrt_sq (by norm_num:0 <= (1 / 2:ℝ))]
  norm_num [aL]
end
end ag
namespace ag
noncomputable section
open Set Metric MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal
theorem nC {d:ℕ} {s:Set (E d)} (hs:MeasurableSet s) :
    av d (Metric.sphere 0 1 ∩ s) = av d s:=by
  rw [cJ (cD.inter hs),cJ hs,<- inter_assoc,
    inter_self]
theorem sB (P:cL) {d:ℕ} (hd:2 <= d)
    (a b:Fin (d+1) -> E d) (r:ℝ) (hr:0 < r) (ha:∀ i,‖a i‖ = 1)
    (d2:∀ i j,i ≠ j -> ⟪a i,a j⟫_ℝ = -(1 / (d:ℝ))) (hb:∀ i,‖b i‖ = 1) (x:E d) :
    av d {y | ‖x‖ • y ∈ {z:E d | ∃ i,r < ⟪b i,z⟫_ℝ}} <=
      av d {y | ‖x‖ • y ∈ {z:E d | ∃ i,r < ⟪a i,z⟫_ℝ}}:=by
  have tP:0 < d:=by omega
  rcases (Jw x).eq_or_lt with hx | hx
  · have h0:{y:E d | ‖x‖ • y ∈ {z:E d | ∃ i,r < ⟪b i,z⟫_ℝ}} = ∅:=by
      ext y
      simp only [<- hx,zero_smul,Lf,mem_setOf_eq,mem_empty_iff_false,
        iff_false,not_exists,not_lt]
      exact fun _ => hr.le
    rw [h0,measure_empty]
    exact zero_le
  have key:∀ U:Fin (d+1) -> E d,
      av d {y | ‖x‖ • y ∈ {z:E d | ∃ i,r < ⟪U i,z⟫_ℝ}} =
        av d (covered U (r / ‖x‖)):=by
    intro U
    have hm:MeasurableSet {y:E d | ‖x‖ • y ∈ {z:E d | ∃ i,r < ⟪U i,z⟫_ℝ}}:=by
      have:{y:E d | ‖x‖ • y ∈ {z:E d | ∃ i,r < ⟪U i,z⟫_ℝ}} =
          ⋃ i,{y:E d | r < ⟪U i,‖x‖ • y⟫_ℝ}:=by
        ext y; simp
      rw [this]
      exact MeasurableSet.iUnion fun i =>
        (J3 Jm (by fun_prop:Continuous fun y:E d => ⟪U i,‖x‖ • y⟫_ℝ)).measurableSet
    rw [<- nC hm]
    congr 1
    ext y
    simp only [covered,dA,mem_inter_iff,mem_setOf_eq,mem_iUnion,Jk]
    constructor
    · rintro ⟨hy,i,hi⟩
      exact ⟨i,hy,by rwa [LH hx,JU]⟩
    · rintro ⟨i,hy,hi⟩
      exact ⟨hy,i,by rwa [LH hx,JU] at hi⟩
  rw [key,key]
  by_cases ht:r / ‖x‖ <= 1
  · have hV:IsRegular a:=by
      refine ⟨ha,fun i j hij => ?_⟩
      rw [d2 i j hij]
      push_cast
      ring_nf
    have h1:=(P (n:=d+1) (d:=d) (by omega) le_rfl hV (r / ‖x‖)
      (by linarith [div_pos hr hx]) ht) b hb
    have e1:=o6 tP a (r / ‖x‖)
    have e2:=o6 tP b (r / ‖x‖)
    by_contra ky
    push_neg at ky
    have dC:cdf a (r / ‖x‖) ≠ ⊤:=by
      intro h; rw [h,top_add] at e1; exact ENNReal.top_ne_one e1
    have:=ENNReal.add_lt_add_of_le_of_lt dC h1 ky
    rw [e1,e2] at this
    exact lt_irrefl _ this
  · have h0:covered b (r / ‖x‖) = ∅:=by
      ext y
      simp only [covered,dA,mem_iUnion,mem_inter_iff,mem_setOf_eq,mem_empty_iff_false,
        iff_false,not_exists,not_and,Metric.mem_sphere,Kj]
      intro i hy ky
      have:=KP (b i) y
      rw [hb i,hy,one_mul] at this
      linarith
    simp [h0]
end
end ag
namespace ag
noncomputable section
open Set Filter
open scoped Topology
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
noncomputable def bg (ξ:V →ₗ[ℝ] ℝ) (z:V):V :=
  (ξ z)⁻¹ • z
theorem fY (ξ:V →ₗ[ℝ] ℝ) {y:V}
    (hy:0 < ξ y) (cK:‖y‖ <= ξ y) :
    ‖bg ξ y‖ <= 1:=by
  rw [bg,Jy,Real.norm_eq_abs,JL (inv_pos.mpr hy)]
  calc
    (ξ y)⁻¹ * ‖y‖ <= (ξ y)⁻¹ * ξ y :=
      Jn cK (inv_nonneg.mpr hy.le)
    _ = 1:=JA hy.ne'
theorem nW (ξ ℓ:V →ₗ[ℝ] ℝ) :
    Set.InjOn (bg ξ) {y | ℓ y = 1 ∧ 0 < ξ y}:=by
  intro y hy y' eu h
  have h':(ξ y)⁻¹ = (ξ y')⁻¹:=by
    simpa only [bg,map_smul,Ju,hy.1,eu.1,mul_one]
      using congrArg ℓ h
  have hz:ξ y = ξ y':=inv_injective h'
  calc
    y = ξ y • bg ξ y:=by
      simp [bg,JH,(KI hy.2)]
    _ = ξ y' • bg ξ y':=by rw [hz,h]
    _ = y':=by simp [bg,JH,(KI eu.2)]
theorem lk (ξ ℓ:V →ₗ[ℝ] ℝ)
    {y y' z:V} {a b:ℝ} (ha:0 < a) (hb:0 < b) (hab:a + b = 1)
    (hy:0 < ξ y) (eu:0 < ξ y') (hℓ:ℓ y = 1) (yP:ℓ y' = 1)
    (cK:‖y‖ <= ξ y) (qS:‖y'‖ <= ξ y')
    (hz:z = a • y + b • y') (rL:‖z‖ = ξ z) :
    y = z ∧ y' = z:=by
  have Cy:ξ z = a * ξ y + b * ξ y':=by
    simp only [hz,map_add,map_smul,Ju]
  have qm:0 < ξ z:=by rw [Cy]; positivity
  let A:=a * ξ y / ξ z
  let B:=b * ξ y' / ξ z
  have hA:0 < A:=div_pos (mul_pos ha hy) qm
  have hB:0 < B:=div_pos (mul_pos hb eu) qm
  have o9:A + B = 1:=by
    dsimp only [A,B]
    rw [<- add_div,<- Cy,K3 qm.ne']
  have qT:bg ξ z =
      A • bg ξ y + B • bg ξ y':=by
    have ou:(ξ z)⁻¹ * a = A * (ξ y)⁻¹:=by
      dsimp only [A]
      field_simp [qm.ne',hy.ne']
    have pU:(ξ z)⁻¹ * b = B * (ξ y')⁻¹:=by
      dsimp only [B]
      field_simp [qm.ne',eu.ne']
    simp only [bg,JH]
    calc
      (ξ z)⁻¹ • z = (ξ z)⁻¹ • (a • y + b • y'):=congrArg ((ξ z)⁻¹ • ·) hz
      _ = (A * (ξ y)⁻¹) • y + (B * (ξ y')⁻¹) • y':=by
        rw [K9,JH,JH,ou,pU]
  have bm:‖bg ξ z‖ = 1:=by
    rw [bg,Jy,Real.norm_eq_abs,JL (inv_pos.mpr qm),
      rL,JA qm.ne']
  have heq:bg ξ y = bg ξ y':=by
    by_contra dg
    have ky:=norm_combo_lt_of_ne (fY ξ hy cK)
      (fY ξ eu qS) dg hA hB o9
    rw [<- qT,bm] at ky
    exact (lt_irrefl _ ky)
  have yQ:y = y':=nW ξ ℓ ⟨hℓ,hy⟩ ⟨yP,eu⟩ heq
  have Cz:z = y:=by rw [hz,<- yQ,<- Lj,hab,Kt]
  exact ⟨Cz.symm,yQ.symm.trans Cz.symm⟩
theorem nX {θ δ w:ℝ}
    (hθ:θ ∈ Ioo (0:ℝ) 1)
    (hw:0 <= w) (ox:0 <= w + δ)
    (heq:w + θ * δ = 0) :
    δ = 0:=by
  have hsum:(1 - θ) * w + θ * (w + δ) = 0:=by linarith only [heq]
  have hp:0 < 1 - θ:=sub_pos.mpr hθ.2
  have h0:w = 0:=by
    by_contra hn
    have Bf:=JQ hw (Ne.symm hn)
    have qn:=mul_pos hp Bf
    have tQ:=Jx hθ.1.le ox
    linarith only [hsum,qn,tQ]
  rw [h0,Kk] at heq
  exact (mul_eq_zero.mp heq).resolve_left hθ.1.ne'
theorem jC (ξ ℓ:V →ₗ[ℝ] ℝ)
    (wall:V -> ℝ) {y y' z:V} {θ δ:ℝ} (hθ:θ ∈ Ioo (0:ℝ) 1)
    (hy:0 < ξ y) (eu:0 < ξ y') (hℓ:ℓ y = 1) (yP:ℓ y' = 1)
    (cK:‖y‖ <= ξ y) (qS:‖y'‖ <= ξ y')
    (hz:z = (1 - θ) • y + θ • y') (rL:‖z‖ = ξ z)
    (hw:0 <= wall y) (ox:0 <= wall y' + δ)
    (heq:wall z + θ * δ = 0) :
    δ = 0:=by
  have tn:=lk ξ ℓ (sub_pos.mpr hθ.2) hθ.1
    (JO 1 θ) hy eu hℓ yP cK qS hz rL
  exact nX hθ (tn.1 ▸ hw) (tn.2 ▸ ox) heq
theorem l7 {C:Set V} (hC:Convex ℝ C)
    {p q:V} (hp:p ∈ C) (hq:q ∈ C) (tR:‖p‖ <= 1) (tS:1 <= ‖q‖) :
    ∃ x ∈ C,‖x‖ = 1:=by
  let f:ℝ -> ℝ:=fun θ => ‖(1 - θ) • p + θ • q‖
  have hf:Continuous f:=by
    dsimp only [f]
    fun_prop
  have tn:1 ∈ Icc (f 0) (f 1):=by
    simpa [f] using And.intro tR tS
  obtain ⟨θ,hθ,a6⟩:=intermediate_value_Icc J9 hf.continuousOn tn
  exact ⟨(1 - θ) • p + θ • q,
    hC hp hq (sub_nonneg.mpr hθ.2) hθ.1 (JO 1 θ),a6⟩
def bR (wall shared:V →L[ℝ] ℝ) (t θ δ:ℝ) (x:V):ℝ :=
  t - wall x + θ * δ * (t - shared x)
theorem k5 (wall shared:V →L[ℝ] ℝ)
    (t θ δ:ℝ) (x:V) :
    bR wall shared t θ δ x =
      t * (1 + θ * δ) - (wall + (θ * δ) • shared) x:=by
  simp only [bR,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,Ju]
  ring
theorem gg
    {ι:Type*} [Finite ι]
    (facet wall shared:V →L[ℝ] ℝ) (other:ι -> V →L[ℝ] ℝ)
    (delta:ι -> ℝ) {t δ:ℝ} {p e:V} {U:Set V}
    (hU:IsOpen U) (Fh:p ∈ U)
    (p4:facet p = t) (qU:wall p = t) (s0:shared p < t)
    (vx:∀ k,other k p < t) (oe:facet e = 0) (oy:wall e ≠ 0) :
    ∀ᶠ θ:ℝ in 𝓝 0,∃ y ∈ U,
      facet y = t ∧ shared y < t ∧
      bR wall shared t θ δ y = 0 ∧
      ∀ k,0 < bR (other k) shared t θ (delta k) y:=by
  let d:ℝ -> ℝ:=fun θ => wall e + θ * δ * shared e
  let c:ℝ -> ℝ:=fun θ => θ * δ * (t - shared p) / d θ
  let y:ℝ -> V:=fun θ => p + c θ • e
  have hd:Continuous d:=by
    dsimp [d]
    fun_prop
  have tP:d 0 = wall e:=by simp [d]
  have DB:∀ᶠ θ in 𝓝 0,d θ ≠ 0 :=
    hd.continuousAt.eventually_ne (by rw [tP]; exact oy)
  have hc:ContinuousAt c 0:=by
    apply ContinuousAt.div _ hd.continuousAt (by rw [tP]; exact oy)
    fun_prop
  have hy:ContinuousAt y 0:=by
    exact Jv.add (hc.smul Jv)
  have uN:y 0 = p:=by simp [y,c]
  have Fi:∀ᶠ θ in 𝓝 0,y θ ∈ U:=hy.eventually_mem (hU.mem_nhds (by simpa only [uN] using Fh))
  have tI:∀ᶠ θ in 𝓝 0,shared (y θ) < t :=
    (shared.continuous.continuousAt.comp hy).eventually_lt Jv (by
      change shared (y 0) < t
      rwa [uN])
  have Fj:∀ᶠ θ in 𝓝 0,∀ k,0 < bR (other k) shared t θ (delta k) (y θ):=by
    apply Filter.eventually_all.mpr
    intro k
    have e3:ContinuousAt (fun θ => bR (other k) shared t θ (delta k) (y θ)) 0:=by
      unfold bR
      fun_prop
    apply Jv.eventually_lt e3
    simpa [bR,uN] using sub_pos.mpr (vx k)
  filter_upwards [DB,Fi,tI,Fj] with θ Fk Fl Fm Fn
  refine ⟨y θ,Fl,?_,Fm,?_,Fn⟩
  · simp [y,map_add,map_smul,p4,oe]
  · have uO:c θ * d θ = θ * δ * (t - shared p) :=
      JF _ Fk
    simp only [bR,y,map_add,map_smul,Ju,qU]
    dsimp only [d] at uO
    linear_combination -uO
theorem jD
    {ι:Type*} [Finite ι]
    (facet wall shared:V →L[ℝ] ℝ) (other:ι -> V →L[ℝ] ℝ)
    (delta:ι -> ℝ) {t δ:ℝ} {p q e:V}
    (tR:‖p‖ < 1) (tS:1 < ‖q‖)
    (p4:facet p = t) (sE:facet q = t)
    (qU:wall p = t) (tT:wall q = t)
    (s0:shared p < t) (uP:shared q < t)
    (vx:∀ k,other k p < t) (yR:∀ k,other k q < t)
    (oe:facet e = 0) (oy:wall e ≠ 0) :
    ∀ᶠ θ:ℝ in 𝓝 0,∃ x:V,
      (facet x = t ∧ shared x < t ∧ bR wall shared t θ δ x = 0 ∧
        (∀ k,0 < bR (other k) shared t θ (delta k) x)) ∧ ‖x‖ = 1:=by
  have Fo:=gg facet wall shared other delta
    (δ:=δ) (U:={x | ‖x‖ < 1}) (J3 JM Jm)
    tR p4 qU s0 vx oe oy
  have Fp:=gg facet wall shared other delta
    (δ:=δ) (U:={x | 1 < ‖x‖}) (J3 Jm JM)
    tS sE tT uP yR oe oy
  filter_upwards [Fo,Fp] with θ Fq Fs
  obtain ⟨p',DC,DE,DF,DG,DH⟩:=Fq
  obtain ⟨q',DI,DJ,DK,DL,DM⟩:=Fs
  let C:Set V:={x | facet x = t ∧ shared x < t ∧ bR wall shared t θ δ x = 0 ∧
                        ∀ k,0 < bR (other k) shared t θ (delta k) x}
  have hC:Convex ℝ C:=by
    apply (convex_hyperplane facet.toLinearMap.isLinear t).inter
    apply (convex_halfSpace_lt shared.toLinearMap.isLinear t).inter
    have hm:{x | bR wall shared t θ δ x = 0} =
        {x | (wall + (θ * δ) • shared) x = t * (1 + θ * δ)}:=by
      ext x
      simp only [Set.mem_setOf_eq,k5,K8]
      exact eq_comm
    have Ft (k:ι):{x | 0 < bR (other k) shared t θ (delta k) x} =
        {x | (other k + (θ * delta k) • shared) x < t * (1 + θ * delta k)}:=by
      ext x
      simp only [Set.mem_setOf_eq,k5,sub_pos]
    have Fu:Convex ℝ {x | bR wall shared t θ δ x = 0}:=by
      rw [hm]
      exact convex_hyperplane (wall + (θ * δ) • shared).toLinearMap.isLinear _
    refine Fu.inter ?_
    have hI:Convex ℝ (⋂ k,{x | 0 < bR (other k) shared t θ (delta k) x}):=by
      apply convex_iInter
      intro k
      rw [Ft]
      exact convex_halfSpace_lt (other k + (θ * delta k) • shared).toLinearMap.isLinear _
    have heq:(⋂ k,{x | 0 < bR (other k) shared t θ (delta k) x}) =
        {x | ∀ k,0 < bR (other k) shared t θ (delta k) x}:=by
      ext x
      simp
    rw [heq] at hI
    exact hI
  exact l7 hC ⟨DE,DF,DG,DH⟩
    ⟨DJ,DK,DL,DM⟩ (Lo DC) (Lo DI)
def aC (facet shared:V →L[ℝ] ℝ):V →ₗ[ℝ] ℝ :=
  facet.toLinearMap - shared.toLinearMap
noncomputable def ck (facet:V →L[ℝ] ℝ) (t:ℝ):V →ₗ[ℝ] ℝ :=
  t⁻¹ • facet.toLinearMap
def c9 {ι:Type*} (facet wall shared:V →L[ℝ] ℝ)
    (other:ι -> V →L[ℝ] ℝ) (delta:ι -> ℝ) (t δ θ:ℝ):Set V :=
  {z | aC facet shared z = 1 ∧
       0 < ck facet t z ∧ ‖z‖ <= ck facet t z ∧
       0 <= aC facet wall z + θ * δ ∧
       ∀ k,0 <= aC facet (other k) z + θ * delta k}
theorem iQ {ι:Type*}
    (facet wall shared:V →L[ℝ] ℝ) (other:ι -> V →L[ℝ] ℝ)
    (delta:ι -> ℝ) {t δ α β a b:ℝ} {y y':V}
    (ha:0 < a) (hb:0 < b) (hab:a + b = 1)
    (hy:y ∈ c9 facet wall shared other delta t δ α)
    (eu:y' ∈ c9 facet wall shared other delta t δ β) :
    a • y + b • y' ∈ c9 facet wall shared other delta t δ (a * α + b * β):=by
  rcases hy with ⟨hs,hξ,hn,hw,ho⟩
  rcases eu with ⟨nQ,Fv,mX,ox,Fw⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [map_add,map_smul,Ju,hs,nQ,mul_one] using hab
  · simp only [map_add,map_smul,Ju]
    exact add_pos (mul_pos ha hξ) (mul_pos hb Fv)
  · simp only [map_add,map_smul,Ju]
    calc
      ‖a • y + b • y'‖ <= ‖a • y‖ + ‖b • y'‖:=norm_add_le _ _
      _ = a * ‖y‖ + b * ‖y'‖:=by
        simp only [Jy,Real.norm_eq_abs,JL ha,JL hb]
      _ <= a * ck facet t y + b * ck facet t y' :=
        Kn (Jn hn ha.le) (Jn mX hb.le)
  · simp only [map_add,map_smul,Ju]
    have h:=KU (Jx ha.le hw) (Jx hb.le ox)
    nlinarith only [h]
  · intro k
    simp only [map_add,map_smul,Ju]
    have h:=KU (Jx ha.le (ho k)) (Jx hb.le (Fw k))
    nlinarith only [h]
theorem k6 {ι:Type*}
    (facet wall shared:V →L[ℝ] ℝ) (other:ι -> V →L[ℝ] ℝ)
    (delta:ι -> ℝ) (t δ θ:ℝ) :
    Convex ℝ (c9 facet wall shared other delta t δ θ):=by
  intro y hy y' eu a b ha hb hab
  rcases K5 ha with lL | lL
  · have vy:b = 1:=by linarith only [hab,lL]
    simpa [<- lL,vy] using eu
  rcases K5 hb with r3 | r3
  · have vz:a = 1:=by linarith only [hab,r3]
    simpa [vz,<- r3] using hy
  have hθ:a * θ + b * θ = θ:=by rw [<- add_mul,hab,one_mul]
  simpa only [hθ] using iQ facet wall shared other delta lL r3 hab hy eu
theorem cP {ι:Type*}
    (facet wall shared:V →L[ℝ] ℝ) (other:ι -> V →L[ℝ] ℝ)
    (delta:ι -> ℝ) (t δ θ:ℝ) :
    IsClosed (c9 facet wall shared other delta t δ θ):=by
  have k7 (l:V →L[ℝ] ℝ):Continuous (aC facet l) :=
    (facet - l).continuous
  have hh:Continuous (ck facet t):=(t⁻¹ • facet).continuous
  have wm:IsClosed {z | aC facet shared z = 1} :=
    JX (k7 shared) Jm
  have wq:IsClosed {z | ‖z‖ <= ck facet t z} :=
    JG JM hh
  have wt:IsClosed {z | 0 <= aC facet wall z + θ * δ} :=
    JG Jm ((k7 wall).add Jm)
  have wu:IsClosed (⋂ k,{z | 0 <= aC facet (other k) z + θ * delta k}):=by
    apply KZ
    intro k
    exact JG Jm ((k7 (other k)).add Jm)
  have vA:=wm.inter (wq.inter (wt.inter wu))
  convert vA using 1
  ext z
  constructor
  · intro h
    exact ⟨h.1,h.2.2.1,h.2.2.2.1,Set.mem_iInter.mpr h.2.2.2.2⟩
  · rintro ⟨ha,hn,hw,ho⟩
    have bE:0 < ck facet t z:=by
      by_contra! DN
      have hz:z = 0:=norm_eq_zero.mp (Kl (hn.trans DN) (Jw z))
      change aC facet shared z = 1 at ha
      simp [hz] at ha
    exact ⟨ha,bE,hn,hw,Set.mem_iInter.mp ho⟩
theorem lM {ι:Type*} (facet wall shared:V →L[ℝ] ℝ)
    (other:ι -> V →L[ℝ] ℝ) (delta:ι -> ℝ) {t θ δ:ℝ} {x:V}
    (ht:0 < t) (qV:facet x = t) (xX:shared x < t)
    (cb:bR wall shared t θ δ x = 0)
    (tU:∀ k,0 <= bR (other k) shared t θ (delta k) x)
    (a6:‖x‖ = 1) :
    ∃ z ∈ c9 facet wall shared other delta t δ θ,
      ‖z‖ = ck facet t z ∧ aC facet wall z + θ * δ = 0:=by
  let s:=t - shared x
  have hs:0 < s:=sub_pos.mpr xX
  let z:=s⁻¹ • x
  have hA:∀ l:V →L[ℝ] ℝ,aC facet l z = (t - l x) / s:=by
    intro l
    change (facet.toLinearMap - l.toLinearMap) (s⁻¹ • x) = _
    simp only [map_smul,Ju,LinearMap.sub_apply,ContinuousLinearMap.coe_coe,
      qV,JR]
  have hξ:ck facet t z = s⁻¹:=by
    change (t⁻¹ • facet.toLinearMap) (s⁻¹ • x) = _
    simp only [LinearMap.smul_apply,map_smul,Ju,ContinuousLinearMap.coe_coe,qV]
    field_simp [ht.ne',hs.ne']
  have hn:‖z‖ = ck facet t z:=by
    rw [hξ]
    change ‖s⁻¹ • x‖ = s⁻¹
    rw [Jy,Real.norm_eq_abs,JL (inv_pos.mpr hs),a6,mul_one]
  have r4 (l:V →L[ℝ] ℝ) (ε:ℝ) :
      aC facet l z + θ * ε = bR l shared t θ ε x / s:=by
    rw [hA,bR]
    change (t - l x) / s + θ * ε = (t - l x + θ * ε * s) / s
    field_simp [hs.ne']
  have hm:=(r4 wall δ).trans (by rw [cb,zero_div])
  refine ⟨z,⟨?_,?_,hn.le,hm.ge,?_⟩,hn,hm⟩
  · rw [hA shared]
    exact K3 hs.ne'
  · rw [hξ]
    exact inv_pos.mpr hs
  · intro k
    rw [r4]
    exact JN (tU k) hs.le
theorem h8
    {ι:Type*} [Finite ι]
    (facet wall shared:V →L[ℝ] ℝ) (other:ι -> V →L[ℝ] ℝ)
    (delta:ι -> ℝ) {t δ:ℝ} {p q e:V} (ht:0 < t)
    (tR:‖p‖ < 1) (tS:1 < ‖q‖)
    (p4:facet p = t) (sE:facet q = t)
    (qU:wall p = t) (tT:wall q = t)
    (s0:shared p < t) (uP:shared q < t)
    (vx:∀ k,other k p < t) (yR:∀ k,other k q < t)
    (oe:facet e = 0) (oy:wall e ≠ 0)
    (qT:∀ θ ∈ Ioo (0:ℝ) 1,∀ z ∈ c9 facet wall shared other delta t δ θ,
      ∃ y ∈ c9 facet wall shared other delta t δ 0,
      ∃ y' ∈ c9 facet wall shared other delta t δ 1,
        z = (1 - θ) • y + θ • y') :
    δ = 0:=by
  have h:=jD facet wall shared other delta
    (δ:=δ) tR tS p4 sE qU tT s0 uP vx yR oe oy
  have vA:(0:ℝ) ∈ closure (Ioo (0:ℝ) 1):=by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl,J9⟩
  obtain ⟨θ,hx,hθ⟩:=(nhdsWithin_neBot.mp (mem_closure_iff_nhdsWithin_neBot.mp vA)) h
  obtain ⟨x,⟨Fx,yS,uQ,Fy⟩,mY⟩:=hx
  obtain ⟨z,hz,Fz,vv⟩:=lM facet wall shared other delta
    ht Fx yS uQ (fun k => (Fy k).le) mY
  obtain ⟨y,hy,y',eu,Bg⟩:=qT θ hθ z hz
  exact jC (ck facet t)
    (aC facet shared) (aC facet wall) hθ
    hy.2.1 eu.2.1 hy.1 eu.1 hy.2.2.1 eu.2.2.1 Bg Fz
    (by simpa using hy.2.2.2.1) (by simpa using eu.2.2.2.1) vv
end
end ag
namespace ag
open Set MeasureTheory Filter
open scoped Topology
theorem mZ {q:ℝ -> ℝ} {a b w:ℝ}
    (hw:0 < w) (hb:0 < b) (jB:w ^ 2 <= a * b)
    (hq:ConvexOn ℝ (Icc (0:ℝ) 1) q) (s4:q 0 = 1) (I6:0 < q 1)
    (w2:HasDerivWithinAt q (a / w - 1) (Icc (0:ℝ) 1) 0)
    (Bh:HasDerivWithinAt q (q 1 * (1 - b / w)) (Icc (0:ℝ) 1) 1) :
    w ^ 2 = a * b ∧
      ∀ θ ∈ Icc (0:ℝ) 1,q θ = (1 - θ) + θ * q 1:=by
  have h0:(0:ℝ) ∈ Icc 0 1:=⟨le_rfl,J9⟩
  have h1:(1:ℝ) ∈ Icc 0 1:=⟨J9,le_rfl⟩
  have hL:=hq.le_slope_of_hasDerivWithinAt h0 h1 J8 w2
  have hR:=hq.slope_le_of_hasDerivWithinAt h0 h1 J8 Bh
  simp only [LA,K7,div_one,s4] at hL hR
  have CA:a <= q 1 * w:=(Km hw).mp (by linarith only [hL])
  have FA:q 1 * b <= w:=by
    have hdiv:q 1 * b / w <= 1:=by
      rw [mul_div_assoc]
      nlinarith only [hR]
    simpa using (Km hw).mp hdiv
  have wv:a * b <= q 1 * w * b:=Jr CA hb.le
  have om:q 1 * w * b <= w ^ 2:=calc
    q 1 * w * b = (q 1 * b) * w:=by ring
    _ <= w * w:=Jr FA hw.le
    _ = w ^ 2:=by ring
  have hab:w ^ 2 = a * b:=Kl jB (wv.trans om)
  have ha:a = q 1 * w:=by
    apply Kl CA
    exact le_of_mul_le_mul_right (om.trans jB) hb
  refine ⟨hab,?_⟩
  intro θ hθ
  have CB:=hq.2 h0 h1 (sub_nonneg.mpr hθ.2) hθ.1 (JO 1 θ)
  simp only [Ju,mul_zero,mul_one,Kk,s4] at CB
  rcases K5 hθ.1 with heq | bE
  · simp [<- heq,s4]
  have wx:=hq.le_slope_of_hasDerivWithinAt h0 hθ bE w2
  simp only [LA,K7,s4] at wx
  rw [ha,mul_div_cancel_right₀ _ hw.ne'] at wx
  have hr:=(KD bE).mp wx
  exact Kl CB (by nlinarith only [hr])
theorem fJ {m:ℝ -> ℝ} {a b w:ℝ}
    (hw:0 < w) (hb:0 < b) (jB:w ^ 2 <= a * b)
    (s5:m 0 = 0)
    (qo:ConvexOn ℝ (Icc (0:ℝ) 1) (fun θ => Real.exp (-m θ / w)))
    (yT:HasDerivWithinAt m (w - a) (Icc (0:ℝ) 1) 0)
    (yU:HasDerivWithinAt m (b - w) (Icc (0:ℝ) 1) 1) :
    w ^ 2 = a * b ∧ ∀ θ ∈ Icc (0:ℝ) 1,
      Real.exp (-m θ / w) = (1 - θ) + θ * Real.exp (-m 1 / w):=by
  apply mZ hw hb jB qo
  · simp [s5]
  · exact Real.exp_pos _
  · convert (yT.neg.div_const w).exp using 1
    any_goals rfl
    change a / w - 1 = Real.exp (-m 0 / w) * (-(w-a) / w)
    rw [s5,LO,zero_div,Real.exp_zero,one_mul]
    field_simp [hw.ne']
    <;> ring
  · convert (yU.neg.div_const w).exp using 1
    any_goals rfl
    change Real.exp (-m 1 / w) * (1 - b / w) = Real.exp (-m 1 / w) * (-(b-w) / w)
    field_simp [hw.ne']
    <;> ring
theorem kz
    {I₀ I₁ I₂ Iₘ:ℝ -> ℝ} {a b v w m:ℝ}
    (hw:0 < w) (hv:0 < v)
    (hA:Tendsto (fun H => I₁ (a * H) - I₀ H) atTop (𝓝 0))
    (hB:Tendsto (fun H => I₂ (b * H) - I₀ H) atTop (𝓝 0))
    (hM:Tendsto (fun H => Iₘ (v * H) - I₀ H) atTop (𝓝 (m + w * Real.log v)))
    (yV:∀ᶠ H in atTop,min (I₁ (a * H)) (I₂ (b * H)) <= Iₘ (v * H)) :
    Real.exp (-m / w) <= v:=by
  have cR:Tendsto (fun H => min (I₁ (a * H) - I₀ H) (I₂ (b * H) - I₀ H))
      atTop (𝓝 0):=by simpa using hA.min hB
  have yW:0 <= m + w * Real.log v:=by
    apply le_of_tendsto_of_tendsto cR hM
    filter_upwards [yV] with H hH
    rw [min_sub_sub_right]
    exact sub_le_sub_right hH _
  calc
    Real.exp (-m / w) <= Real.exp (Real.log v):=by
      apply Real.exp_le_exp.mpr
      apply (Km hw).mpr
      nlinarith only [yW]
    _ = v:=Real.exp_log hv
section tV
variable {X:Type*} [MeasurableSpace X]
noncomputable def ay (μ:Measure X) (base A:Set X):ℝ :=
  μ.real (A \ base) - μ.real (base \ A)
theorem iR (μ:Measure X) {A B base:Set X}
    (hA:MeasurableSet A) (hB:MeasurableSet B) (gQ:MeasurableSet base)
    (cB:B ⊆ A) (tq:μ (A \ base) ≠ ⊤) (tu:μ (base \ B) ≠ ⊤) :
    μ (A \ B) ≠ ⊤ ∧ ay μ base A - ay μ base B = μ.real (A \ B):=by
  have h₀:A \ B ⊆ (A \ base) ∪ (base \ B):=by
    intro x hx
    by_cases h:x ∈ base
    · exact Or.inr ⟨h,hx.2⟩
    · exact Or.inl ⟨hx.1,h⟩
  have vB:=measure_ne_top_of_subset h₀ (measure_union_ne_top tq tu)
  have h₁:=measureReal_diff_add_inter (μ:=μ) (s:=A \ base)
    (hB.diff gQ) tq
  have hi:(A \ base) ∩ (B \ base) = B \ base :=
    inter_eq_right.mpr fun _ x => ⟨cB x.1,x.2⟩
  have hd:(A \ base) \ (B \ base) = (A \ B) \ base:=by
    ext x
    simp only [Set.mem_diff]
    tauto
  rw [hi,hd] at h₁
  have h₂:=measureReal_diff_add_inter (μ:=μ) (s:=base \ B) hA tu
  have FC:(base \ B) \ A = base \ A:=by
    ext x
    simp only [Set.mem_diff]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,fun hx => h.2 (cB hx)⟩,h.2⟩
  have FD:(base \ B) ∩ A = (A \ B) ∩ base:=by
    ext x
    simp only [Set.mem_diff,Set.mem_inter_iff]
    tauto
  rw [FC,FD] at h₂
  have h₃:=measureReal_diff_add_inter (μ:=μ) (s:=A \ B) gQ vB
  refine ⟨vB,?_⟩
  unfold ay
  linarith only [h₁,h₂,h₃]
end tV
section Chord
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
def c_ (θ:ℝ) (A B:Set V):Set V :=
  {z | ∃ y ∈ A,∃ y' ∈ B,z = (1 - θ) • y + θ • y'}
theorem kA [ProperSpace V]
    {A B:Set V} {θ:ℝ} {ξ:V -> ℝ}
    (hA:IsClosed A) (hB:IsClosed B) (hθ:θ ∈ Ioo (0:ℝ) 1)
    (hξ:Continuous ξ)
    (CD:∀ y ∈ A,‖y‖ <= ξ y) (CF:∀ y ∈ B,‖y‖ <= ξ y)
    (Bi:∀ y ∈ A,∀ y' ∈ B,
      ξ ((1 - θ) • y + θ • y') = (1 - θ) * ξ y + θ * ξ y') :
    IsClosed (c_ θ A B):=by
  have ha:0 < 1 - θ:=sub_pos.mpr hθ.2
  have hb:0 < θ:=hθ.1
  apply closure_subset_iff_isClosed.mp
  intro z hz
  obtain ⟨u,hu,kT⟩:=mem_closure_iff_seq_limit.mp hz
  let H:=ξ z + 1
  have ky:∀ᶠ n in atTop,ξ (u n) < H :=
    (hξ.continuousAt.tendsto.comp kT).eventually_lt KC (by dsimp [H]; linarith)
  let K:=A ∩ Metric.closedBall (0:V) (H / (1 - θ))
  let L:=B ∩ Metric.closedBall (0:V) (H / θ)
  let f:V × V -> V:=fun p => (1 - θ) • p.1 + θ • p.2
  have hf:Continuous f:=by dsimp [f]; fun_prop
  have hK:IsCompact K:=(isCompact_closedBall _ _).of_isClosed_subset
    (hA.inter Metric.isClosed_closedBall) inter_subset_right
  have hL:IsCompact L:=(isCompact_closedBall _ _).of_isClosed_subset
    (hB.inter Metric.isClosed_closedBall) inter_subset_right
  have FE:IsClosed (f '' (K ×ˢ L)):=((hK.prod hL).image hf).isClosed
  have ht:∀ᶠ n in atTop,u n ∈ f '' (K ×ˢ L):=by
    filter_upwards [ky] with n hn
    obtain ⟨y,hy,y',eu,heq⟩:=hu n
    rw [heq,Bi y hy y' eu] at hn
    have FF:=(Jw y).trans (CD y hy)
    have DQ:=(Jw y').trans (CF y' eu)
    have bm:‖y‖ <= H / (1 - θ):=by
      apply (KD ha).mpr
      have mC:=Jx hb.le DQ
      have hmul:=Jr (CD y hy) ha.le
      nlinarith only [hn,mC,hmul]
    have yX:‖y'‖ <= H / θ:=by
      apply (KD hb).mpr
      have mC:=Jx ha.le FF
      have hmul:=Jr (CF y' eu) hb.le
      nlinarith only [hn,mC,hmul]
    exact ⟨(y,y'),⟨⟨hy,mem_closedBall_zero_iff.mpr bm⟩,
      ⟨eu,mem_closedBall_zero_iff.mpr yX⟩⟩,heq.symm⟩
  obtain ⟨⟨y,y'⟩,hy,w4⟩:=FE.mem_of_tendsto kT ht
  exact ⟨y,hy.1.1,y',hy.2.1,w4.symm⟩
end Chord
end ag
namespace ag
noncomputable section
open Set Matrix
open scoped InnerProductSpace RealInnerProductSpace
variable {n d:ℕ}
def bt (U:Fin n -> E d) (i j k:Fin n):ℝ :=
  (a_ U i k - a_ U j k) / (1 - a_ U i j)
def e4 (U:Fin n -> E d) (t:ℝ) (i j k:Fin n) (θ:ℝ):Set (E d) :=
  c9
    (innerSL ℝ (U i)) (innerSL ℝ (U k)) (innerSL ℝ (U j))
    (fun l:{l:Fin n // l ≠ i ∧ l ≠ j ∧ l ≠ k} => innerSL ℝ (U l))
    (fun l:{l:Fin n // l ≠ i ∧ l ≠ j ∧ l ≠ k} => bt U i j l)
    t (bt U i j k) θ
structure eS (U:Fin n -> E d) (t:ℝ)
    (W:Matrix (Fin n) (Fin n) ℝ) (i j:Fin n):Prop where
  data:∃ m:ℝ -> ℝ,
    m 0 = 0 ∧ ConvexOn ℝ (Icc (0:ℝ) 1) (fun θ => Real.exp (-m θ / W i j)) ∧
    HasDerivWithinAt m (W i j - W i i) (Icc (0:ℝ) 1) 0 ∧
    HasDerivWithinAt m (W j j - W i j) (Icc (0:ℝ) 1) 1 ∧
    (∀ k,k ≠ i -> k ≠ j -> ∀ θ ∈ Ioo (0:ℝ) 1,
      Real.exp (-m θ / W i j) = (1 - θ) + θ * Real.exp (-m 1 / W i j) ->
      e4 U t i j k θ =
        c_ θ (e4 U t i j k 0) (e4 U t i j k 1))
private theorem oz {W:Matrix (Fin n) (Fin n) ℝ}
    (jB:W.PosSemidef) {i j:Fin n} (hw:0 < W i j) :
    0 < W j j ∧ W i j ^ 2 <= W i i * W j j:=by
  obtain ⟨v,hv⟩:=jh jB
  have FH:v j ≠ 0:=by
    intro h
    rw [hv i j,h,Lf] at hw
    exact (lt_irrefl 0) hw
  have hle:=KP (v i) (v j)
  rw [<- hv i j] at hle
  refine ⟨?_,?_⟩
  · rw [hv,Jl]
    exact LM (norm_pos_iff.mpr FH)
  · rw [hv i i,hv j j,Jl,Jl,<- mul_pow]
    exact Kw hw.le hle _
private theorem l8
    {U:Fin n -> E d} (hU:ai U) (hinj:Function.Injective U)
    {t:ℝ} {i k:Fin n} (pZ:a8 (ak d U t) i k) :
    ∃ e:E d,⟪U i,e⟫_ℝ = 0 ∧ ⟪U k,e⟫_ℝ ≠ 0:=by
  let c:=a_ U i k
  have i4:0 < ax d U t i k:=by
    simpa [ak,pZ.1] using pZ.2
  have DR:=dh U hU hinj pZ.1
  have DS:c ≠ -1:=by
    intro hc
    have:⟪U i,U k⟫_ℝ = -1:=hc
    simp [ax,this] at i4
  have xY : -1 <= c:=by
    have h:=JK (U i) (U k)
    rw [hU i,hU k,one_mul] at h
    exact (abs_le.mp h).1
  have wy:=JQ xY (Ne.symm DS)
  let e:=U k - c • U i
  refine ⟨e,?_,?_⟩
  · simp [e,c,a_,Js,Jk,
      Jl,hU i]
  · have hv:⟪U k,U i⟫_ℝ = c:=Jq _ _
    have bE:0 < (1 - c) * (1 + c):=mul_pos (sub_pos.mpr DR) (by linarith only [wy])
    have Bj:⟪U k,e⟫_ℝ = 1 - c * c:=by
      simp [e,hv,Js,Jk,Jl,hU k]
    rw [Bj]
    exact (show 0 < 1 - c * c by nlinarith only [bE]).ne'
theorem jv
    {U:Fin n -> E d} (hU:ai U) (hinj:Function.Injective U)
    {t:ℝ} (ht:0 < t)
    (w5:∀ i j,a8 (ak d U t) i j ->
      eS U t (ak d U t) i j)
    (eH:∀ i k,a8 (ak d U t) i k ->
      ∃ p ∈ di U t i k,‖p‖ < 1 ∧
        ∀ l,l ≠ i -> l ≠ k -> 0 < aj U t l p) :
    o8 U t (ak d U t):=by
  constructor
  · intro jB i j hij
    obtain ⟨m,s5,qo,wz,wA,_⟩:=(w5 i j hij).data
    obtain ⟨hb,tW⟩:=oz jB hij.2
    exact (fJ hij.2 hb tW s5 qo wz wA).1
  · intro jB i j hij k bk bC pZ hex
    obtain ⟨m,s5,qo,wz,wA,qT⟩:=(w5 i j hij).data
    obtain ⟨hb,tW⟩:=oz jB hij.2
    have sF:=(fJ hij.2 hb tW s5 qo wz wA).2
    obtain ⟨p,hp,tR,s0⟩:=eH i k pZ
    obtain ⟨q,hq,tS,uP⟩:=km hp s0 hex
    obtain ⟨_,FJ,FK⟩:=bD.mp hp
    obtain ⟨_,FL,FM⟩:=bD.mp hq
    obtain ⟨e,rY,FN⟩:=l8 hU hinj pZ
    let other:=fun l:{l:Fin n // l ≠ i ∧ l ≠ j ∧ l ≠ k} => innerSL ℝ (U l)
    let delta:=fun l:{l:Fin n // l ≠ i ∧ l ≠ j ∧ l ≠ k} => bt U i j l
    have hzero:bt U i j k = 0:=by
      apply h8 (innerSL ℝ (U i))
        (innerSL ℝ (U k)) (innerSL ℝ (U j)) other delta ht (p:=p) (q:=q) (e:=e)
        tR tS FJ FL FK FM
      · exact sub_pos.mp (s0 j hij.1.symm bC.symm)
      · exact sub_pos.mp (uP j hij.1.symm bC.symm)
      · intro l
        exact sub_pos.mp (s0 l l.2.1 l.2.2.2)
      · intro l
        exact sub_pos.mp (uP l l.2.1 l.2.2.2)
      · exact rY
      · exact FN
      · intro θ hθ z hz
        have hh:=qT k bk bC θ hθ (sF θ ⟨hθ.1.le,hθ.2.le⟩)
        change z ∈ e4 U t i j k θ at hz
        rw [hh] at hz
        exact hz
    have kn:=sub_pos.mpr (dh U hU hinj hij.1)
    exact K8.mp ((div_eq_zero_iff.mp hzero).resolve_right kn.ne')
end
end ag
namespace ag
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology
variable {n d:ℕ}
def aM (U:Fin n -> E d) (i j:Fin n):Set (E d) :=
  {z | aC (innerSL ℝ (U i)) (innerSL ℝ (U j)) z = 1}
def aB (U:Fin n -> E d) (t:ℝ) (i:Fin n):(E d) →ₗ[ℝ] ℝ :=
  ck (innerSL ℝ (U i)) t
def aP (U:Fin n -> E d) (t:ℝ) (i j:Fin n):Set (E d) :=
  {z | z ∈ aM U i j ∧
      0 < aB U t i z ∧ ‖z‖ <= aB U t i z}
def aA (U:Fin n -> E d) (t:ℝ) (i j:Fin n) (θ:ℝ):Set (E d) :=
  {z | z ∈ aP U t i j ∧
      ∀ k,k ≠ i -> k ≠ j ->
        0 <= aC (innerSL ℝ (U i)) (innerSL ℝ (U k)) z + θ * bt U i j k}
theorem bF (U:Fin n -> E d) (t:ℝ)
    {i j k:Fin n} (bk:k ≠ i) (bC:k ≠ j) (θ:ℝ) :
    e4 U t i j k θ = aA U t i j θ:=by
  ext z
  constructor
  · rintro ⟨oA,bE,hbound,yY,tU⟩
    refine ⟨⟨oA,bE,hbound⟩,?_⟩
    intro l qD rC
    by_cases h:l = k
    · simpa [h] using yY
    · exact tU ⟨l,qD,rC,h⟩
  · rintro ⟨⟨oA,bE,hbound⟩,cb⟩
    exact ⟨oA,bE,hbound,cb k bk bC,fun l => cb l l.2.1 l.2.2.1⟩
def ao (U:Fin n -> E d) (t:ℝ) (i j:Fin n):Measure (E d) :=
  ((al (V:=E d) (d - 1)).restrict (aM U i j)).withDensity
    (fun z => if 0 < aB U t i z then
      ENNReal.ofReal (((aB U t i z) ^ (d - 1))⁻¹ / (t * ‖U i - U j‖))
      else 0)
def aZ (U:Fin n -> E d) (t:ℝ) (i j:Fin n):Set (E d) :=
  {x | aj U t i x = 0 ∧ 0 < aj U t j x}
def aE (U:Fin n -> E d) (t:ℝ) (i j:Fin n):Measure (E d) :=
  ((al (V:=E d) (d - 1)).restrict (aZ U t i j)).withDensity
    (fun x => ENNReal.ofReal ((aj U t j x)⁻¹))
def aU (U:Fin n -> E d) (t:ℝ) (j:Fin n) (x:E d):E d :=
  (aj U t j x)⁻¹ • x
def dw (U:Fin n -> E d) (t:ℝ) (i j:Fin n):Prop :=
  (aE U t i j).map (aU U t j) =
    ao U t i j
def aJ (U:Fin n -> E d) (t:ℝ) (i j:Fin n) (θ:ℝ):ℝ :=
  ay (ao U t i j) (aA U t i j 0) (aA U t i j θ)
@[simp] theorem m0 (U:Fin n -> E d) (t:ℝ) (i j:Fin n) :
    aJ U t i j 0 = 0:=by
  simp [aJ,ay]
def bJ (U:Fin n -> E d) (t:ℝ) (i j:Fin n)
    (A:Set (E d)) (H:ℝ):ℝ :=
  (ao U t i j).real (A ∩ {z | aB U t i z <= H})
def bL (U:Fin n -> E d) (t:ℝ) (i j:Fin n)
    (w:ℝ):Prop :=
  ∀ A:Set (E d),MeasurableSet A -> A ⊆ aP U t i j ->
    ao U t i j (A \ aA U t i j 0) ≠ ⊤ ->
    ao U t i j (aA U t i j 0 \ A) ≠ ⊤ ->
    ∀ v:ℝ,0 < v ->
      Tendsto (fun H:ℝ => bJ U t i j A (v * H) -
        bJ U t i j (aA U t i j 0) H) atTop
        (𝓝 (ay (ao U t i j) (aA U t i j 0) A +
            w * Real.log v))
def cN (U:Fin n -> E d) (t:ℝ) (i j:Fin n):Prop :=
  ∀ A B:Set (E d),IsCompact A -> IsCompact B -> Convex ℝ A -> Convex ℝ B ->
    A ⊆ aP U t i j -> B ⊆ aP U t i j ->
    0 < ao U t i j A -> 0 < ao U t i j B ->
    ∀ θ ∈ Ioo (0:ℝ) 1,
      min (ao U t i j A) (ao U t i j B) <=
        ao U t i j (c_ θ A B)
def dN (U:Fin n -> E d) (t:ℝ) (i j:Fin n):Prop :=
  HasDerivWithinAt (aJ U t i j)
    (ak d U t i j - ak d U t i i) (Icc (0:ℝ) 1) 0 ∧
  HasDerivWithinAt (aJ U t i j)
    (ak d U t j j - ak d U t i j) (Icc (0:ℝ) 1) 1
theorem ll (U:Fin n -> E d) (t:ℝ) (i j:Fin n)
    (kQ:dN U t i j)
    (qo:ConvexOn ℝ (Icc (0:ℝ) 1)
      (fun θ => Real.exp (-aJ U t i j θ / ak d U t i j)))
    (r2:∀ θ ∈ Ioo (0:ℝ) 1,
      Real.exp (-aJ U t i j θ / ak d U t i j) =
        (1 - θ) + θ * Real.exp (-aJ U t i j 1 / ak d U t i j) ->
      aA U t i j θ = c_ θ (aA U t i j 0) (aA U t i j 1)) :
    eS U t (ak d U t) i j:=by
  refine ⟨⟨aJ U t i j,m0 U t i j,
    qo,kQ.1,kQ.2,?_⟩⟩
  intro k bk bC θ hθ FO
  simp only [bF U t bk bC]
  exact r2 θ hθ FO
end
end ag
namespace ag
noncomputable section
open Set MeasureTheory Filter Metric
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal
variable {n d:ℕ}
structure eb (U:Fin n -> E d) (t:ℝ) (i j:Fin n):Prop where
  cr:∀ θ ∈ Icc (0:ℝ) 1,
    ao U t i j (aA U t i j θ \ aA U t i j 0) ≠ ⊤ ∧
    ao U t i j (aA U t i j 0 \ aA U t i j θ) ≠ ⊤
  qW:∀ H:ℝ,
    ao U t i j
      (aP U t i j ∩ {z | aB U t i z <= H}) ≠ ⊤
  mF:∀ θ ∈ Icc (0:ℝ) 1,∃ H:ℝ,
    0 < ao U t i j
      (aA U t i j θ ∩ {z | aB U t i z <= H})
  lN:∀ θ ∈ Icc (0:ℝ) 1,∀ O:Set (E d),IsOpen O ->
    (aA U t i j θ ∩ O).Nonempty ->
    0 < ao U t i j (aA U t i j θ ∩ O)
set_option maxHeartbeats 1500000 in
theorem jE
    {U:Fin n -> E d} {t:ℝ} {i j k:Fin n} (bk:k ≠ i) (bC:k ≠ j)
    (d2:eb U t i j) {w:ℝ} (hw:0 < w)
    (gX:bL U t i j w)
    (pn:cN U t i j)
    {α β θ:ℝ} (hα:α ∈ Icc (0:ℝ) 1) (hβ:β ∈ Icc (0:ℝ) 1)
    (hθ:θ ∈ Ioo (0:ℝ) 1) :
    let C:=aA U t i j
    let μ:=ao U t i j
    let q:=fun A => Real.exp (-ay μ (C 0) A / w)
    let M:=c_ θ (C α) (C β)
    q (C ((1 - θ) * α + θ * β)) <= q M ∧
      q M <= (1 - θ) * q (C α) + θ * q (C β) ∧
      M ⊆ C ((1 - θ) * α + θ * β) ∧ IsClosed M ∧ μ (C 0 \ M) ≠ ⊤:=by
  let C:=aA U t i j
  let μ:=ao U t i j
  let ξ:=aB U t i
  let K:=aP U t i j
  let γ:=(1 - θ) * α + θ * β
  let M:=c_ θ (C α) (C β)
  let q:=fun A => Real.exp (-ay μ (C 0) A / w)
  let cut (A:Set (E d)) (H:ℝ):=A ∩ {z | ξ z <= H}
  have hγ:γ ∈ Icc (0:ℝ) 1:=by
    dsimp [γ]
    simpa only [Ju] using
      (LK (𝕜:=ℝ) (0:ℝ) 1) hα hβ (sub_nonneg.mpr hθ.2.le)
        hθ.1.le (JO 1 θ)
  have tX (a:ℝ):e4 U t i j k a = C a :=
    bF U t bk bC a
  have oB (a:ℝ):IsClosed (C a):=by
    rw [<- tX a]
    exact cP ..
  have vC (a:ℝ):Convex ℝ (C a):=by
    rw [<- tX a]
    exact k6 ..
  have k8 (a:ℝ):C a ⊆ K:=fun _ h => h.1
  have yZ:∀ z ∈ K,‖z‖ <= ξ z:=fun _ h => h.2.2
  have hξ:Continuous ξ:=((t⁻¹:ℝ) • innerSL ℝ (U i)).continuous
  have cB:M ⊆ C γ:=by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    rw [<- tX γ]
    rw [<- tX α] at hx
    rw [<- tX β] at hy
    exact iQ _ _ _ _ _ (sub_pos.mpr hθ.2) hθ.1 (JO 1 θ) hx hy
  have CH:=cB.trans (k8 γ)
  have r6:IsClosed M:=by
    apply kA (oB _) (oB _) hθ hξ
    · exact fun z hz => yZ z (k8 _ hz)
    · exact fun z hz => yZ z (k8 _ hz)
    · intros
      simp only [map_add,map_smul,Ju]
  have y0:μ (M \ C 0) ≠ ⊤:=by
    apply measure_ne_top_of_subset _ (d2.cr γ hγ).1
    exact fun _ hz => ⟨cB hz.1,hz.2⟩
  have y3:C α ∩ C β ⊆ M:=by
    intro z hz
    refine ⟨z,hz.1,z,hz.2,?_⟩
    rw [<- Lj,JO,Kt]
  have tY:μ (C 0 \ M) ≠ ⊤:=by
    apply measure_ne_top_of_subset _ (measure_union_ne_top (d2.cr α hα).2
      (d2.cr β hβ).2)
    intro z hz
    by_cases hx:z ∈ C α
    · exact Or.inr ⟨hz.1,fun hy => hz.2 (y3 ⟨hx,hy⟩)⟩
    · exact Or.inl ⟨hz.1,hx⟩
  have nY:=iR μ (oB γ).measurableSet r6.measurableSet
    (oB 0).measurableSet cB (d2.cr γ hγ).1 tY
  have y4:ay μ (C 0) M <= ay μ (C 0) (C γ):=by
    exact sub_nonneg.mp (nY.2 ▸ ENNReal.toReal_nonneg)
  have Bk:q (C γ) <= q M :=
    Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hw).mpr (neg_le_neg y4))
  let a:=q (C α)
  let b:=q (C β)
  let v:=(1 - θ) * a + θ * b
  have ha:0 < a:=Real.exp_pos _
  have hb:0 < b:=Real.exp_pos _
  have hv:0 < v:=add_pos (mul_pos (sub_pos.mpr hθ.2) ha) (mul_pos hθ.1 hb)
  have DT (A:Set (E d)):Real.log (q A) = -ay μ (C 0) A / w:=Real.log_exp _
  have wB (A:Set (E d)):ay μ (C 0) A + w * Real.log (q A) = 0:=by
    rw [DT]
    field_simp [hw.ne']; ring
  have Bl:Tendsto (fun H => bJ U t i j (C α) (a * H) -
      bJ U t i j (C 0) H) atTop (𝓝 0):=by
    have h:=gX (C α) (oB α).measurableSet (k8 α)
      (d2.cr α hα).1 (d2.cr α hα).2 a ha
    change Tendsto _ atTop (𝓝 (ay μ (C 0) (C α) + w * Real.log (q (C α)))) at h
    rwa [wB] at h
  have Bm:Tendsto (fun H => bJ U t i j (C β) (b * H) -
      bJ U t i j (C 0) H) atTop (𝓝 0):=by
    have h:=gX (C β) (oB β).measurableSet (k8 β)
      (d2.cr β hβ).1 (d2.cr β hβ).2 b hb
    change Tendsto _ atTop (𝓝 (ay μ (C 0) (C β) + w * Real.log (q (C β)))) at h
    rwa [wB] at h
  have Bn:=gX M r6.measurableSet CH y0 tY v hv
  have sG {A:Set (E d)} (tZ:A ⊆ K) (H:ℝ):μ (cut A H) ≠ ⊤:=by
    apply measure_ne_top_of_subset _ (d2.qW H)
    exact fun _ hz => ⟨tZ hz.1,hz.2⟩
  have vD (s H:ℝ):Convex ℝ (cut (C s) H) :=
    (vC s).inter (convex_halfSpace_le ξ.isLinear H)
  have rD (s H:ℝ):IsCompact (cut (C s) H):=by
    apply (isCompact_closedBall (0:E d) H).of_isClosed_subset
      ((oB s).inter (JG hξ Jm))
    exact fun z hz => mem_closedBall_zero_iff.mpr ((yZ z (k8 s hz.1)).trans hz.2)
  obtain ⟨Hα,FT⟩:=d2.mF α hα
  obtain ⟨Hβ,FV⟩:=d2.mF β hβ
  have u9:∀ᶠ H in atTop,
      min (bJ U t i j (C α) (a * H)) (bJ U t i j (C β) (b * H)) <=
        bJ U t i j M (v * H):=by
    filter_upwards [eventually_ge_atTop (Hα / a),eventually_ge_atTop (Hβ / b)] with H FW FX
    let X:=cut (C α) (a * H)
    let Y:=cut (C β) (b * H)
    have DU:Hα <= a * H:=by simpa [JU] using (Km ha).mp FW
    have DV:Hβ <= b * H:=by simpa [JU] using (Km hb).mp FX
    have Bo:0 < μ X:=FT.trans_le (measure_mono fun _ hz => ⟨hz.1,hz.2.trans DU⟩)
    have Bq:0 < μ Y:=FV.trans_le (measure_mono fun _ hz => ⟨hz.1,hz.2.trans DV⟩)
    have FY:X ⊆ K:=fun _ hz => k8 α hz.1
    have FZ:Y ⊆ K:=fun _ hz => k8 β hz.1
    have yV:=pn X Y (rD α (a * H)) (rD β (b * H))
      (vD α (a * H)) (vD β (b * H))
      FY FZ Bo Bq θ hθ
    have wC:c_ θ X Y ⊆ cut M (v * H):=by
      rintro _ ⟨x,hx,y,hy,rfl⟩
      refine ⟨⟨x,hx.1,y,hy.1,rfl⟩,?_⟩
      change ξ ((1 - θ) • x + θ • y) <= v * H
      simp only [map_add,map_smul,Ju]
      have h1:=Jn hx.2 (sub_nonneg.mpr hθ.2.le)
      have h2:=Jn hy.2 hθ.1.le
      dsimp only [v]
      nlinarith only [h1,h2]
    change min (μ X).toReal (μ Y).toReal <= (μ (cut M (v * H))).toReal
    rw [<- ENNReal.toReal_min (sG (k8 α) _) (sG (k8 β) _)]
    exact ENNReal.toReal_mono (sG CH _) (yV.trans (measure_mono wC))
  have DW:=kz hw hv Bl Bm Bn u9
  exact ⟨Bk,DW,cB,r6,tY⟩
theorem l9
    {U:Fin n -> E d} {t:ℝ} {i j k:Fin n} (bk:k ≠ i) (bC:k ≠ j)
    (d2:eb U t i j) {w:ℝ} (hw:0 < w)
    (gX:bL U t i j w)
    (pn:cN U t i j) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (fun θ => Real.exp (-aJ U t i j θ / w)):=by
  refine ⟨LK _ _,?_⟩
  intro α hα β hβ a b ha hb hab
  rcases K5 ha with lL | lL
  · have vy:b = 1:=by linarith only [hab,lL]
    simp [<- lL,vy]
  rcases K5 hb with r3 | r3
  · have vz:a = 1:=by linarith only [hab,r3]
    simp [vz,<- r3]
  have vy:b < 1:=by linarith only [hab,lL]
  have vz:1 - b = a:=by linarith only [hab]
  have h:=jE bk bC d2 hw gX pn hα hβ ⟨r3,vy⟩
  simpa only [aJ,Ju,vz] using h.1.trans h.2.1
theorem ln
    {U:Fin n -> E d} {t:ℝ} {i j k:Fin n} (bk:k ≠ i) (bC:k ≠ j)
    (d2:eb U t i j) {w:ℝ} (hw:0 < w)
    (gX:bL U t i j w)
    (pn:cN U t i j) {θ:ℝ} (hθ:θ ∈ Ioo (0:ℝ) 1)
    (sF:Real.exp (-aJ U t i j θ / w) =
      (1 - θ) + θ * Real.exp (-aJ U t i j 1 / w)) :
    aA U t i j θ =
      c_ θ (aA U t i j 0) (aA U t i j 1):=by
  let C:=aA U t i j
  let μ:=ao U t i j
  let M:=c_ θ (C 0) (C 1)
  have h0:(0:ℝ) ∈ Icc 0 1:=⟨le_rfl,J9⟩
  have h1:(1:ℝ) ∈ Icc 0 1:=⟨J9,le_rfl⟩
  have ht:θ ∈ Icc (0:ℝ) 1:=⟨hθ.1.le,hθ.2.le⟩
  have hh:=jE bk bC d2 hw gX pn h0 h1 hθ
  simp only [mul_zero,mul_one,Kk] at hh
  have r7:Real.exp (-ay μ (C 0) M / w) <=
      (1 - θ) + θ * Real.exp (-ay μ (C 0) (C 1) / w):=by
    have h:=hh.2.1
    change Real.exp (-ay μ (C 0) M / w) <=
      (1 - θ) * Real.exp (-ay μ (C 0) (C 0) / w) +
        θ * Real.exp (-ay μ (C 0) (C 1) / w) at h
    have gQ:ay μ (C 0) (C 0) = 0:=by simp [ay]
    simpa only [gQ,LO,zero_div,Real.exp_zero,mul_one] using h
  change Real.exp (-ay μ (C 0) (C θ) / w) =
    (1 - θ) + θ * Real.exp (-ay μ (C 0) (C 1) / w) at sF
  rw [<- sF,Real.exp_le_exp,div_le_div_iff_of_pos_right hw,neg_le_neg_iff] at r7
  obtain ⟨cB,r6,dC⟩:=hh.2.2
  change M ⊆ C θ at cB
  change IsClosed M at r6
  change μ (C 0 \ M) ≠ ⊤ at dC
  have w6 (a:ℝ):MeasurableSet (C a):=by
    change MeasurableSet (aA U t i j a)
    rw [<- bF U t bk bC a]
    exact (cP ..).measurableSet
  have nY:=iR μ (w6 θ) r6.measurableSet
    (w6 0) cB (d2.cr θ ht).1 dC
  have y5:(μ (C θ \ M)).toReal = 0:=by
    apply Kl _ ENNReal.toReal_nonneg
    change μ.real (C θ \ M) <= 0
    rw [<- nY.2]
    exact sub_nonpos.mpr r7
  have iw:μ (C θ \ M) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp y5).resolve_right nY.1
  apply Subset.antisymm _ cB
  intro z hz
  by_contra F0
  have bE:=d2.lN θ ht Mᶜ r6.isOpen_compl ⟨z,hz,F0⟩
  change 0 < μ (C θ \ M) at bE
  rw [iw] at bE
  exact (lt_irrefl 0) bE
theorem kB
    {U:Fin n -> E d} {t:ℝ} {i j k:Fin n} (bk:k ≠ i) (bC:k ≠ j)
    (hw:0 < ak d U t i j)
    (d2:eb U t i j)
    (gX:bL U t i j (ak d U t i j))
    (pn:cN U t i j)
    (kQ:dN U t i j) :
    eS U t (ak d U t) i j :=
  ll U t i j kQ
    (l9 bk bC d2 hw gX pn)
    (fun _ hθ sF => ln bk bC d2 hw gX pn hθ sF)
end
end ag
namespace ag
noncomputable section
open Set MeasureTheory Filter Metric
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal
variable {n d:ℕ}
private theorem m1 {v x:E d} (hv:v ≠ 0)
    (hx:⟪v,x⟫_ℝ = 1) (R:ℝ) :
    al (V:=E d) (d - 1)
      ({z | ⟪v,z⟫_ℝ = 1} ∩ closedBall 0 R) < ⊤:=by
  let T:Submodule ℝ (E d):=(ℝ ∙ v)ᗮ
  have cS:Module.finrank ℝ T = d - 1:=by
    have h:=(ℝ ∙ v:Submodule ℝ (E d)).finrank_add_finrank_orthogonal
    rw [JY hv,Jt,Fintype.card_fin] at h
    change 1 + Module.finrank ℝ T = d at h
    omega
  let e:T -> E d:=fun y => (y:E d) + x
  have he:Isometry e:=Isometry.of_dist_eq (by
    intro a b
    change dist ((a:E d) + x) ((b:E d) + x) = dist (a:E d) (b:E d)
    simp)
  have cB:{z | ⟪v,z⟫_ℝ = 1} ∩ closedBall 0 R ⊆
      e '' closedBall (0:T) (R + ‖x‖):=by
    intro z hz
    have F1:z - x ∈ T:=by
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      have F2:⟪v,z⟫_ℝ = 1:=hz.1
      rw [Js,F2,hx,Ks]
    refine ⟨⟨z - x,F1⟩,?_,by simp [e]⟩
    change dist (z - x) 0 <= R + ‖x‖
    rw [Kj]
    exact (KK z x).trans (Kn (mem_closedBall_zero_iff.mp hz.2) le_rfl)
  unfold al
  rw [Measure.smul_apply,Ju]
  apply ENNReal.mul_lt_top (ka (d - 1))
  refine (measure_mono cB).trans_lt ?_
  rw [he.hausdorffMeasure_image (Or.inl (by positivity)),<- cS]
  exact (isCompact_closedBall _ _).measure_lt_top
theorem cX
    {U:Fin n -> E d} {t:ℝ} {i j:Fin n} (ht:0 < t) (H:ℝ) :
    ao U t i j
      (aP U t i j ∩ {z | aB U t i z <= H}) ≠ ⊤:=by
  let ξ:=aB U t i
  let P:=aM U i j
  let v:=U i - U j
  let A:=aP U t i j ∩ {z | ξ z <= H}
  have hP:P = {z | ⟪v,z⟫_ℝ = 1}:=by
    ext z
    simp [P,aM,aC,v,JC]
  have hξ:Continuous ξ:=((t⁻¹:ℝ) • innerSL ℝ (U i)).continuous
  have dj:MeasurableSet A:=by
    have vE:MeasurableSet P :=
      hP ▸ (JX ((innerSL ℝ v).continuous) Jm).measurableSet
    exact (vE.inter ((J3 Jm hξ).measurableSet.inter
      (JG JM hξ).measurableSet)).inter
        (JG hξ Jm).measurableSet
  by_cases qX:A.Nonempty
  · obtain ⟨x,hx⟩:=qX
    have t3:∀ z ∈ A,⟪v,z⟫_ℝ = 1:=by
      intro z hz
      have hh:z ∈ P:=hz.1.1
      rw [hP] at hh
      exact hh
    have hv:v ≠ 0:=by
      intro he
      have hh:=t3 x hx
      simp [he] at hh
    have t4:0 < ‖v‖:=norm_pos_iff.mpr hv
    have hm:al (V:=E d) (d - 1) A < ⊤ :=
      (measure_mono (show A ⊆ {z | ⟪v,z⟫_ℝ = 1} ∩ closedBall 0 H from
        fun z hz => ⟨t3 z hz,mem_closedBall_zero_iff.mpr (hz.1.2.2.trans hz.2)⟩)).trans_lt
          (m1 hv (t3 x hx) H)
    let f:E d -> ℝ≥0∞:=fun z => if 0 < ξ z then
      ENNReal.ofReal (((ξ z) ^ (d - 1))⁻¹ / (t * ‖v‖)) else 0
    have hbound (z:E d) (hz:z ∈ A) :
        f z <= ENNReal.ofReal (((‖v‖⁻¹) ^ (d - 1))⁻¹ / (t * ‖v‖)):=by
      have hh:=KP v z
      rw [t3 z hz] at hh
      have hle:‖v‖⁻¹ <= ξ z:=by
        rw [<- one_div,Km t4]
        exact hh.trans (by simpa [JU] using
          Jn                        hz.1.2.2 t4.le )
      have hp:0 < ξ z:=hz.1.2.1
      unfold f
      rw [if_pos hp]
      exact ENNReal.ofReal_le_ofReal (J1
        (LD (pow_pos (inv_pos.mpr t4) _) (Kw
          (inv_nonneg.mpr t4.le) hle _)) (Jx ht.le t4.le))
    change (((al (V:=E d) (d - 1)).restrict P).withDensity f) A ≠ ⊤
    rw [withDensity_apply _ dj,Measure.restrict_restrict_of_subset (fun z hz => hz.1.1)]
    apply ne_of_lt
    refine (lintegral_mono_ae (g:=fun _ =>
      ENNReal.ofReal (((‖v‖⁻¹) ^ (d - 1))⁻¹ / (t * ‖v‖))) ?_).trans_lt ?_
    · filter_upwards [ae_restrict_mem dj] with z hz
      exact hbound z hz
    · rw [lintegral_const,Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm
  · have t5:A = ∅:=Set.not_nonempty_iff_eq_empty.mp qX
    change ao U t i j A ≠ ⊤
    simp [t5]
theorem lq
    {U:Fin n -> E d} {t:ℝ} {i j:Fin n} (ht:0 < t)
    {O:Set (E d)} (hO:IsOpen O) {x:E d}
    (rB:x ∈ aM U i j) (y6:x ∈ O)
    (y7:0 < aB U t i x) :
    0 < ao U t i j
      (aM U i j ∩ (O ∩ {z | 0 < aB U t i z})):=by
  let ξ:=aB U t i
  let P:=aM U i j
  let v:=U i - U j
  let B:=O ∩ {z | 0 < ξ z}
  let A:=P ∩ B
  have hP:P = {z | ⟪v,z⟫_ℝ = 1}:=by
    ext z
    simp [P,aM,aC,v,JC]
  have CJ:⟪v,x⟫_ℝ = 1:=by
    change x ∈ P at rB
    rw [hP] at rB
    exact rB
  have hv:v ≠ 0:=by
    intro he
    simp [he] at CJ
  have t4:0 < ‖v‖:=norm_pos_iff.mpr hv
  let T:Submodule ℝ (E d):=(ℝ ∙ v)ᗮ
  have cS:Module.finrank ℝ T = d - 1:=by
    have h:=(ℝ ∙ v:Submodule ℝ (E d)).finrank_add_finrank_orthogonal
    rw [JY hv,Jt,Fintype.card_fin] at h
    change 1 + Module.finrank ℝ T = d at h
    omega
  let e:T -> E d:=fun y => (y:E d) + x
  have he:Isometry e:=Isometry.of_dist_eq (by
    intro a b
    change dist ((a:E d) + x) ((b:E d) + x) = dist (a:E d) (b:E d)
    simp)
  have hξ:Continuous ξ:=((t⁻¹:ℝ) • innerSL ℝ (U i)).continuous
  have hB:IsOpen B:=hO.inter (J3 Jm hξ)
  have i6:=hB.preimage he.continuous
  have h0:(0:T) ∈ e ⁻¹' B:=by
    change e 0 ∈ B
    have hh:e 0 = x:=by simp [e]
    rw [hh]
    exact ⟨y6,y7⟩
  obtain ⟨r,hr,jf⟩:=Metric.isOpen_iff.mp i6 _ h0
  have cB:e '' ball (0:T) r ⊆ A:=by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨?_,jf hz⟩
    rw [hP]
    change ⟪v,(z:E d) + x⟫_ℝ = 1
    rw [Jp,Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property,
      Kk,CJ]
  let ν:=al (V:=E d) (d - 1)
  have F3:0 < ν A:=by
    let α:=c5 (d - 1)
    have hα:α ≠ 0:=jA (d - 1)
    change 0 < (α • (μH[((d - 1:ℕ):ℝ)]:Measure (E d))) A
    rw [Measure.smul_apply,Ju]
    have F4:0 < (μH[((d - 1:ℕ):ℝ)]:Measure (E d)) (e '' ball (0:T) r):=by
      rw [he.hausdorffMeasure_image (Or.inl (by positivity)),<- cS]
      exact isOpen_ball.measure_pos _ ⟨0,mem_ball_self hr⟩
    exact ENNReal.mul_pos hα (F4.trans_le (measure_mono cB)).ne'
  let f:E d -> ℝ≥0∞:=fun z => if 0 < ξ z then
    ENNReal.ofReal (((ξ z) ^ (d - 1))⁻¹ / (t * ‖v‖)) else 0
  have hf:Measurable f:=by
    exact (hξ.measurable.pow_const (d - 1)).inv.div_const _ |>.ennreal_ofReal.ite
      (J3 Jm hξ).measurableSet JE
  change 0 < (ν.restrict P).withDensity f A
  refine pos_iff_ne_zero.mpr ?_
  intro hz
  have iw:=(withDensity_apply_eq_zero hf).mp hz
  have dj:MeasurableSet A:=by
    have vE:MeasurableSet P :=
      hP ▸ (JX ((innerSL ℝ v).continuous) Jm).measurableSet
    exact vE.inter hB.measurableSet
  have Br (z:E d) (rE:z ∈ A):f z ≠ 0:=by
    have hp:0 < ξ z:=rE.2.2
    have hh:0 < (((ξ z) ^ (d - 1))⁻¹ / (t * ‖v‖)) :=
      div_pos (inv_pos.mpr (pow_pos hp _)) (mul_pos ht t4)
    unfold f
    rw [if_pos hp]
    exact (ENNReal.ofReal_pos.mpr hh).ne'
  have wC:A ⊆ {z | f z ≠ 0} ∩ A:=fun z rE => ⟨Br z rE,rE⟩
  have y8:(ν.restrict P) A = 0:=measure_mono_null wC iw
  rw [Measure.restrict_apply dj,inter_eq_left.mpr inter_subset_left] at y8
  exact F3.ne' y8
theorem kU
    {U:Fin n -> E d} {t:ℝ} {i j:Fin n} (ht:0 < t)
    {C:Set (E d)} (hC:Convex ℝ C) (k8:C ⊆ aP U t i j)
    {O₀:Set (E d)} (y9:IsOpen O₀) {p:E d}
    (uK:p ∈ aM U i j) (w7:p ∈ O₀)
    (hint:aM U i j ∩ O₀ ⊆ C)
    {O:Set (E d)} (hO:IsOpen O) (dg:(C ∩ O).Nonempty) :
    0 < ao U t i j (C ∩ O):=by
  obtain ⟨x,y_,y6⟩:=dg
  have rB:x ∈ aM U i j:=(k8 y_).1
  let y (s:ℝ):=(1 - s) • x + s • p
  have hy:Continuous y :=
    ((Jm.sub JV).smul Jm).add
      (JV.smul Jm)
  have F5:∀ᶠ s:ℝ in 𝓝[>] (0:ℝ),y s ∈ O :=
    (hy.continuousAt.eventually_mem (hO.mem_nhds (by simpa [y] using y6))).filter_mono
      Jz
  have yv:∀ᶠ s:ℝ in 𝓝[>] (0:ℝ),s < 1 :=
    (continuousAt_id.eventually_lt Jm.continuousAt J8).filter_mono
      Jz
  have yw:∀ᶠ s:ℝ in 𝓝[>] (0:ℝ),0 < s:=J5
  obtain ⟨s,F6,vq,sY⟩:=(F5.and (yv.and yw)).exists
  have za:y s ∈ C :=
    hC y_ (hint ⟨uK,w7⟩) (sub_nonneg.mpr vq.le) sY.le (JO 1 s)
  let k (z:E d):=s⁻¹ • (z - (1-s) • x)
  let O':=O ∩ k ⁻¹' O₀
  have hk:Continuous k:=by
    show Continuous (fun z:E d => s⁻¹ • (z - (1-s) • x))
    fun_prop
  have F8:IsOpen O':=hO.inter (y9.preimage hk)
  have DX:y s ∈ O':=by
    refine ⟨F6,?_⟩
    change k (y s) ∈ O₀
    have heq:k (y s) = p:=by
      dsimp [k,y]
      rw [add_comm ((1 - s) • x),Lk,JH,JA sY.ne',Kt]
    exact heq ▸ w7
  have bE:=lq ht F8 (k8 za).1 DX (k8 za).2.1
  apply bE.trans_le
  apply measure_mono
  rintro z ⟨zb,⟨F9,Ga⟩,_⟩
  refine ⟨?_,F9⟩
  let L:=aC (innerSL ℝ (U i)) (innerSL ℝ (U j))
  have Gb:L x = 1:=rB
  have Gc:L z = 1:=zb
  have Gd:k z ∈ aM U i j:=by
    change L (s⁻¹ • (z - (1 - s) • x)) = 1
    simp only [map_smul,map_sub,Gc,Gb,Ju,mul_one,sub_sub_cancel,
      JA sY.ne']
  have Bs:(1-s) • x + s • k z = z:=by
    dsimp only [k]
    rw [JH,J_ sY.ne',Kt]
    abel
  exact Bs ▸ hC y_ (hint ⟨Gd,Ga⟩) (sub_nonneg.mpr vq.le) sY.le (JO 1 s)
theorem oQ
    {U:Fin n -> E d} {t:ℝ} {i j:Fin n}
    {C:Set (E d)} (hC:Convex ℝ C) (k8:C ⊆ aP U t i j)
    (hc:0 < ao U t i j C) :
    ∃ O:Set (E d),IsOpen O ∧
      (aM U i j ∩ O).Nonempty ∧ aM U i j ∩ O ⊆ C:=by
  let P:=aM U i j
  let v:=U i - U j
  have hP:P = {z | ⟪v,z⟫_ℝ = 1}:=by
    ext z
    simp [P,aM,aC,v,JC]
  have zc (z:E d) (hz:z ∈ C):⟪v,z⟫_ℝ = 1:=by
    have hh:z ∈ P:=(k8 hz).1
    rw [hP] at hh
    exact hh
  have dg:C.Nonempty:=by
    by_contra! he
    simp [he] at hc
  obtain ⟨x,hx⟩:=dg
  have hv:v ≠ 0:=by
    intro he
    have hh:=zc x hx
    simp [he] at hh
  let T:Submodule ℝ (E d):=(ℝ ∙ v)ᗮ
  have cS:Module.finrank ℝ T = d - 1:=by
    have h:=(ℝ ∙ v:Submodule ℝ (E d)).finrank_add_finrank_orthogonal
    rw [JY hv,Jt,Fintype.card_fin] at h
    change 1 + Module.finrank ℝ T = d at h
    omega
  let e:T -> E d:=fun y => (y:E d) + x
  have he:Isometry e:=Isometry.of_dist_eq (by
    intro a b
    change dist ((a:E d) + x) ((b:E d) + x) = dist (a:E d) (b:E d)
    simp)
  let S:=e ⁻¹' C
  have Ge (y:T):e y ∈ P:=by
    rw [hP]
    change ⟪v,(y:E d) + x⟫_ℝ = 1
    rw [Jp,Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property,
      Kk,zc _ hx]
  have w8 {z:E d} (hz:z ∈ P):∃ y:T,e y = z:=by
    rw [hP] at hz
    have zd:z - x ∈ T:=by
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      have rE:⟪v,z⟫_ℝ = 1:=hz
      rw [Js,rE,zc _ hx,Ks]
    exact ⟨⟨z - x,zd⟩,by simp [e]⟩
  have Gf:e '' S = C:=by
    refine Kh (image_preimage_subset e C) ?_
    intro z hz
    obtain ⟨y,rfl⟩:=w8 (k8 hz).1
    exact ⟨y,hz,rfl⟩
  have Gg:Convex ℝ S:=(hC.translate_preimage_left x).linear_preimage T.subtype
  let μ:Measure T:=μH[Module.finrank ℝ T]
  have Gh:μ S ≠ 0:=by
    intro hzero
    have hH:(μH[((d-1:ℕ):ℝ)]:Measure (E d)) C = 0:=by
      rw [<- Gf,he.hausdorffMeasure_image (Or.inl (by positivity)),<- cS]
      exact hzero
    have hν:al (V:=E d) (d-1) C = 0:=by
      simp [al,Measure.smul_apply,hH]
    have Gi:((al (V:=E d) (d-1)).restrict P) C = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_le_self (s:=P)) C |>.trans hν.le)
    exact hc.ne' (withDensity_absolutelyContinuous _ _ Gi)
  have eQ:affineSpan ℝ S = ⊤:=by
    by_contra hn
    exact Gh (measure_mono_null (subset_affineSpan ℝ S) (Measure.addHaar_affineSubspace μ _ hn))
  obtain ⟨p,hp⟩:=Gg.interior_nonempty_iff_affineSpan_eq_top.mpr eQ
  obtain ⟨r,hr,cB⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  refine ⟨ball (e p) r,isOpen_ball,⟨e p,Ge p,mem_ball_self hr⟩,?_⟩
  rintro z ⟨zb,ze⟩
  obtain ⟨y,rfl⟩:=w8 zb
  apply cB
  simpa only [mem_ball,he.dist_eq] using ze
theorem iS
    {U:Fin n -> E d} {t:ℝ} {i j:Fin n} (ht:0 < t)
    {C:Set (E d)} (hC:Convex ℝ C) (k8:C ⊆ aP U t i j)
    (hc:0 < ao U t i j C)
    {O:Set (E d)} (hO:IsOpen O) (dg:(C ∩ O).Nonempty) :
    0 < ao U t i j (C ∩ O):=by
  obtain ⟨O₀,y9,⟨p,uK,w7⟩,hint⟩:=oQ hC k8 hc
  exact kU ht hC k8 y9 uK w7 hint hO dg
end
end ag
namespace ag
open Set Metric MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal Pointwise
variable {d n:ℕ}
theorem kb (hd:2 <= d) (x:E d) :
    av d {x} = 0:=by
  have x0:(ℝ ∙ x:Submodule ℝ (E d)) ≠ ⊤:=by
    intro h
    have om:Module.finrank ℝ (⊤:Submodule ℝ (E d)) = d:=by simp
    by_cases hx:x = 0
    · have cS:Module.finrank ℝ (ℝ ∙ x) = 0:=by simp [hx]
      rw [h,om] at cS
      omega
    · have cS:Module.finrank ℝ (ℝ ∙ x) = 1 :=
        JY hx
      rw [h,om] at cS
      omega
  have cB:bX {x} ⊆ (ℝ ∙ x:Submodule ℝ (E d)):=by
    rintro _ ⟨r,_,y,⟨_,hy⟩,rfl⟩
    have he:y = x:=mem_singleton_iff.mp hy
    subst y
    exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self x)
  have iw:=measure_mono_null cB
    (Measure.addHaar_submodule (volume:Measure (E d)) (ℝ ∙ x) x0)
  rw [cJ (measurableSet_singleton x)]
  change (aS d univ)⁻¹ * ((d:ℝ≥0∞) * volume (bX {x})) = 0
  simp only [iw,mul_zero]
private theorem po {u:E d} (hu:‖u‖ = 1) :
    cZ u 1 ⊆ {u}:=by
  rintro x ⟨hx,fb⟩
  have j_:‖x‖ = 1:=by simpa [Metric.mem_sphere] using hx
  exact mem_singleton_iff.mpr
    ((Kg (𝕜:=ℝ) hu j_).mp fb).symm
private theorem nD {u:E d} (hu:‖u‖ = 1) :
    cZ u (-1) ⊆ {-u}:=by
  rintro x ⟨hx,fb⟩
  have j_:‖-x‖ = 1:=by simpa [Metric.mem_sphere] using hx
  have he:⟪u,-x⟫_ℝ = 1:=by
    change ⟪u,x⟫_ℝ = -1 at fb
    rw [K0,fb]
    norm_num
  have h:u = -x:=(Kg (𝕜:=ℝ) hu j_).mp he
  exact mem_singleton_iff.mpr (by simpa using (congrArg (fun z:E d => -z) h).symm)
theorem lO {u:E d} (hd:2 <= d) (hu:‖u‖ = 1)
    {t:ℝ} (ht : |t| <= 1):av d (cZ u t) = 0:=by
  rcases lt_or_eq_of_le ht with h | h
  · exact c0 hu h
  by_cases bE:0 <= t
  · rw [JW bE] at h
    rw [h]
    exact measure_mono_null (po hu) (kb hd u)
  · rw [abs_of_nonpos (le_of_not_ge bE)] at h
    have pP:t = -1:=by linarith
    rw [pP]
    exact measure_mono_null (nD hu) (kb hd (-u))
end ag
namespace ag
noncomputable section
open Set Metric MeasureTheory
open scoped BigOperators InnerProductSpace RealInnerProductSpace ENNReal
variable {V ι:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]
theorem iT
    [Fintype ι] [FiniteDimensional ℝ V]
    {U:ι -> V} {t:ℝ} {i j:ι}
    (a6:∀ k,‖U k‖ = 1) (hinj:Function.Injective U)
    (dg:i ≠ j) (ht:0 < t)
    (i4:0 < ax (Module.finrank ℝ V) U t i j) :
    ∃ x ∈ di U t i j,‖x‖ < 1 ∧
      ∀ k,k ≠ i -> k ≠ j -> 0 < aj U t k x:=by
  classical
  have bH : -1 < ⟪U i,U j⟫_ℝ:=by
    have pc:=JK (U i) (U j)
    rw [a6,a6,mul_one,abs_le] at pc
    apply JQ pc.1
    intro he
    simp [ax,<- he] at i4
  have bI:⟪U i,U j⟫_ℝ < 1:=by
    have hp:=sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hinj.ne dg)))
    rw [Kx,a6,a6] at hp
    linarith
  let T:=ah (U i) (U j)
  let m:=Module.finrank ℝ V - 2
  have cS:Module.finrank ℝ T = m :=
    bn (a6 i) (a6 j) bH bI
  let μ:Measure T:=Measure.hausdorffMeasure (m:ℝ)
  letI:μ.IsAddHaarMeasure:=by
    dsimp [μ]
    rw [<- cS]
    infer_instance
  let A:Set V:=di U t i j ∩ ball 0 1
  obtain ⟨x,hx⟩:=gV (Module.finrank ℝ V) U t i j i4
  let e:T -> V:=fun z => (z:V) + x
  have rY:Isometry e:=Isometry.of_dist_eq (by intro a b; change dist ((a:V) + x) ((b:V) + x) = dist (a:V) (b:V); simp)
  let B:Set T:=e ⁻¹' A
  have ga:e '' B = A:=by
    refine Kh (image_preimage_subset e A) ?_
    intro y hy
    have hz:y - x ∈ T:=by
      apply aH.mpr
      rw [Js,Js,(bD.mp hy.1).2.1,(bD.mp hy.1).2.2,
        (bD.mp hx.1).2.1,(bD.mp hx.1).2.2,Ks]
      exact ⟨rfl,rfl⟩
    refine ⟨⟨y - x,hz⟩,?_,?_⟩ <;> simp [B,e,hy]
  have bE:μ B ≠ 0:=by
    intro hz
    have hzero:(μH[(m:ℝ)]:Measure V) A = 0:=by
      rw [<- ga,rY.hausdorffMeasure_image (Or.inl (by positivity))]
      exact hz
    have lF:al (V:=V) m A = 0:=by
      simp [al,Measure.smul_apply,hzero]
    unfold ax at i4
    rw [if_neg bH.ne'] at i4
    change 0 < (al (V:=V) m A).toReal / _ at i4
    simp [lF] at i4
  let F (k:ι):Set T:={z | k ≠ i ∧ k ≠ j ∧ ⟪U k,e z⟫_ℝ = t}
  have hF (k:ι):μ (F k) = 0:=by
    by_cases t6:k ≠ i ∧ k ≠ j
    · by_cases CK:(F k).Nonempty
      · obtain ⟨p,hp⟩:=CK
        have zf (j':ι) (sV:j' = i ∨ j' = j):⟪U j',e p⟫_ℝ = t:=by
          dsimp only [e]
          rw [Jp]
          rcases sV with (rfl | rfl)
          · rw [(aH.mp p.property).1,Kk]
            exact (bD.mp hx.1).2.1
          · rw [(aH.mp p.property).2,Kk]
            exact (bD.mp hx.1).2.2
        obtain ⟨z,hz⟩:=dI ht
          (a6 i) (a6 j) (a6 k) (hinj.ne t6.1) (hinj.ne t6.2) bI
          (zf i (Or.inl rfl)) (zf j (Or.inr rfl)) hp.2.2
        let L:T →ₗ[ℝ] ℝ:=(innerSL ℝ (U k)).toLinearMap.comp T.subtype
        have hL (a:T):L a = ⟪U k,(a:V)⟫_ℝ:=rfl
        have w9:Function.Surjective L:=by
          have Gj:L z ≠ 0:=hz
          intro a
          exact ⟨(a / L z) • z,by simp [JF _ Gj]⟩
        obtain ⟨c,_,hc⟩:=L.exists_map_addHaar_eq_smul_addHaar μ volume w9
        have iw:μ (L ⁻¹' {t - ⟪U k,x⟫_ℝ}) = 0:=by
          rw [<- Measure.map_apply L.continuous_of_finiteDimensional.measurable
            (measurableSet_singleton _),hc,Measure.smul_apply,measure_singleton,Lz]
        convert iw using 2
        ext y
        change (k ≠ i ∧ k ≠ j ∧ ⟪U k,e y⟫_ℝ = t) ↔ L y = t - ⟪U k,x⟫_ℝ
        rw [hL]
        have heq:⟪U k,e y⟫_ℝ = ⟪U k,(y:V)⟫_ℝ + ⟪U k,x⟫_ℝ:=by
          dsimp only [e]
          rw [Jp]
        rw [heq]
        constructor
        · intro h
          exact eq_sub_iff_add_eq.mpr h.2.2
        · intro h
          exact ⟨t6.1,t6.2,eq_sub_iff_add_eq.mp h⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp CK,measure_empty]
    · have t7:F k = ∅:=by
        ext z; exact ⟨fun hz => (t6 ⟨hz.1,hz.2.1⟩).elim,False.elim⟩
      rw [t7,measure_empty]
  have iw:μ (⋃ k,F k) = 0:=measure_iUnion_null hF
  have DZ:(B \ ⋃ k,F k).Nonempty:=by
    by_contra he
    exact bE (by
      have cB:B ⊆ ⋃ k,F k:=diff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp he)
      exact measure_mono_null cB iw)
  obtain ⟨z,hz⟩:=DZ
  have vG:e z ∈ A:=hz.1
  refine ⟨e z,vG.1,by simpa [Metric.mem_ball,Kj] using vG.2,?_⟩
  intro k bk bC
  apply sub_pos.mpr
  refine JQ (bb.mp (bD.mp vG.1).1 k) ?_
  intro iU
  exact hz.2 (Set.mem_iUnion.mpr ⟨k,bk,bC,iU⟩)
end
end ag
namespace ag
open Set Filter Matrix
open scoped Topology BigOperators InnerProductSpace
theorem h9 {f g:ℝ -> ℝ} {v:ℝ}
    (hf:ContinuousAt f 0)
    (kp:∀ᶠ x:ℝ in 𝓝[≠] (0:ℝ),HasDerivAt f (g x * x) x)
    (hg:Tendsto g (𝓝[≠] (0:ℝ)) (𝓝 v)) :
    Tendsto (fun x => (f x - f 0) / x ^ 2) (𝓝[≠] (0:ℝ)) (𝓝 (v / 2)):=by
  have dg:∀ᶠ x:ℝ in 𝓝[≠] (0:ℝ),x ≠ 0 :=
    J5
  have hd:∀ᶠ x:ℝ in 𝓝[≠] (0:ℝ),
      HasDerivAt (fun y:ℝ => y ^ 2) (2 * x) x:=by
    apply Eventually.of_forall
    intro x
    simpa using (Ka x).fun_pow 2
  have hz:Tendsto (fun x => f x - f 0) (𝓝[≠] (0:ℝ)) (𝓝 0):=by
    simpa using ((hf.tendsto.mono_left Jz).sub_const (f 0))
  have hpow:Tendsto (fun x:ℝ => x ^ 2) (𝓝[≠] (0:ℝ)) (𝓝 0):=by
    simpa using
      ((continuous_pow 2).continuousAt.tendsto.mono_left Jz :
        Tendsto (fun x:ℝ => x ^ 2) (𝓝[≠] (0:ℝ)) (𝓝 ((id (0:ℝ))^2)))
  have hr:Tendsto (fun x => g x * x / (2*x)) (𝓝[≠] (0:ℝ)) (𝓝 (v/2)):=by
    refine (hg.div_const 2).congr' ?_
    filter_upwards [dg] with x hx
    field_simp
  exact HasDerivAt.lhopital_zero_nhdsNE (kp.mono fun _ hx => hx.sub_const _)
    hd (dg.mono fun _ hx => mul_ne_zero (by norm_num) hx) hz hpow hr
theorem f6 {ι:Type*}
    (s:Finset ι) {f:ℝ -> ℝ} {w c:ι -> ℝ -> ℝ} {w₀ c₀:ι -> ℝ}
    (hf:ContinuousAt f 0)
    (kp:∀ᶠ x:ℝ in 𝓝[≠] (0:ℝ),
      HasDerivAt f (∑ i ∈ s,w i x * (c i x * x)) x)
    (hw:∀ i ∈ s,Tendsto (w i) (𝓝[≠] (0:ℝ)) (𝓝 (w₀ i)))
    (hc:∀ i ∈ s,Tendsto (c i) (𝓝[≠] (0:ℝ)) (𝓝 (c₀ i))) :
    Tendsto (fun x => (f x - f 0) / x ^ 2) (𝓝[≠] (0:ℝ))
      (𝓝 ((∑ i ∈ s,w₀ i * c₀ i) / 2)):=by
  refine h9
    (g:=fun x => ∑ i ∈ s,w i x * c i x) hf ?_ ?_
  · filter_upwards [kp] with x hx
    simpa only [Finset.sum_mul,Kd] using hx
  · exact tendsto_finset_sum s fun i hi => (hw i hi).mul (hc i hi)
noncomputable def gR (c a b s:ℝ):ℝ :=
  (c + s*a*b) / (Real.sqrt (1 + s*a^2) * Real.sqrt (1 + s*b^2))
noncomputable def dL (c a b s:ℝ):ℝ :=
  let A:=Real.sqrt (1 + s*a^2)
  let B:=Real.sqrt (1 + s*b^2)
  (a*b*(A*B) - (c+s*a*b)*(a^2/(2*A)*B + A*(b^2/(2*B)))) / (A*B)^2
theorem mG (c a b:ℝ) {s:ℝ}
    (ha:0 < 1 + s*a^2) (hb:0 < 1 + s*b^2) :
    HasDerivAt (gR c a b) (dL c a b s) s:=by
  have hM (r:ℝ):HasDerivAt (fun x:ℝ => 1 + x*r) r s:=by
    simpa using (((Ka s).mul_const r).const_add 1)
  have h1:=(hM (a^2)).sqrt ha.ne'
  have h2:=(hM (b^2)).sqrt hb.ne'
  have hN:HasDerivAt (fun x:ℝ => c+x*a*b) (a*b) s:=by
    simpa using ((((Ka s).mul_const a).mul_const b).const_add c)
  exact hN.div (h1.mul h2)
    (mul_ne_zero (Real.sqrt_pos.mpr ha).ne' (Real.sqrt_pos.mpr hb).ne')
theorem qr (c a b:ℝ) :
    2 * dL c a b 0 = 2*a*b - c*(a^2+b^2):=by
  simp only [dL,zero_mul,add_zero,Real.sqrt_one,mul_one,one_mul,one_pow,div_one]
  ring
theorem lr (c a b h:ℝ) :
    HasDerivAt (fun x => gR c a b (x^2))
      ((2 * dL c a b (h^2)) * h) h:=by
  have h1:0 < 1 + h^2*a^2:=by positivity
  have h2:0 < 1 + h^2*b^2:=by positivity
  have tP:HasDerivAt (fun x:ℝ => x ^ 2) (2*h) h:=by
    simpa using (Ka h).fun_pow 2
  have hd:=(mG c a b (s:=h^2) h1 h2).comp_of_eq h tP rfl
  simpa [Function.comp_def,Kd,JU,Lb] using hd
theorem ia (c a b:ℝ) :
    Tendsto (fun h => 2 * dL c a b (h^2)) (𝓝[≠] (0:ℝ))
      (𝓝 (2*a*b - c*(a^2+b^2))):=by
  rw [<- qr]
  have ht:ContinuousAt (fun h => 2 * dL c a b (h^2)) 0:=by
    unfold dL
    fun_prop (disch:=simp)
  simpa only [zero_pow (by decide:2 ≠ 0)] using ht.tendsto.mono_left Jz
theorem m2 {ι:Type*} [Fintype ι]
    (C W:Matrix ι ι ℝ) (η:ι -> ℝ)
    (hC:∀ i j,C i j = C j i) (hW:∀ i j,W i j = W j i)
    (tF:∀ i,∑ j,W i j * C i j = 0) :
    (∑ p:ι × ι,(W p.1 p.2 / 2) *
      (2 * η p.1 * η p.2 - C p.1 p.2 * (η p.1 ^ 2 + η p.2 ^ 2))) =
      η ⬝ᵥ (W *ᵥ η):=by
  classical
  have vH:∑ i,∑ j,W i j * C i j * (η i ^ 2 / 2) = 0:=by
    simp_rw [<- Finset.sum_mul,tF,zero_mul,Finset.sum_const_zero]
  have Gk:∑ i,∑ j,W i j * C i j * (η j ^ 2 / 2) = 0:=by
    rw [Finset.sum_comm]
    convert vH using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hC i j,hW i j]
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i,∑ j,(η i * (W i j * η j) - W i j * C i j * (η i ^ 2 / 2) -
        W i j * C i j * (η j ^ 2 / 2)):=by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i,∑ j,η i * (W i j * η j):=by
      simp only [Finset.sum_sub_distrib,vH,Gk,K7]
    _ = _:=by simp [Finset.mul_sum,Matrix.mulVec,dotProduct]
theorem pq {ι:Type*} [Fintype ι] [DecidableEq ι]
    {C W:Matrix ι ι ℝ} (hC:∀ i,C i i = 1)
    (ix:∀ i,W i i = -∑ j ∈ Finset.univ.erase i,C i j * W i j) :
    ∀ i,∑ j,W i j * C i j = 0:=by
  intro i
  rw [<- Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),hC,mul_one,ix]
  simp_rw [JU (W i _) (C i _)]
  exact add_neg_cancel _
theorem j6 {n d:ℕ} {U:Fin n -> E d}
    (hU:ai U) (η:Fin n -> ℝ) {e:E d}
    (he:∀ k,⟪U k,e⟫_ℝ = 0) (m3:‖e‖ = 1) (h:ℝ) (i j:Fin n) :
    ⟪cE U η e h i,cE U η e h j⟫_ℝ =
      gR ⟪U i,U j⟫_ℝ (η i) (η j) (h ^ 2):=by
  let A (k:Fin n):E d:=U k + (h * η k) • e
  have x3 (k:Fin n):‖A k‖ ^ 2 = 1 + h ^ 2 * η k ^ 2:=by
    dsimp only [A]
    rw [JI,hU,Jk,he,Jy,
      Real.norm_eq_abs,m3,mul_one,sq_abs,mul_pow]
    ring
  have bm (k:Fin n):‖A k‖ = Real.sqrt (1 + h ^ 2 * η k ^ 2):=by
    rw [<- x3,Real.sqrt_sq_eq_abs,JW (Jw _)]
  have sH (k:Fin n):⟪e,U k⟫_ℝ = 0:=(Jq (U k) e).trans (he k)
  have lG:⟪e,e⟫_ℝ = 1:=by rw [Jl,m3]; norm_num
  have Bt:⟪A i,A j⟫_ℝ = ⟪U i,U j⟫_ℝ + h ^ 2 * η i * η j:=by
    simp only [A,J4,Jp,Jo,Jk,
      he,sH,lG,mul_zero,add_zero,Kk,mul_one]
    ring
  have w_ (k:Fin n):cE U η e h k = ‖A k‖⁻¹ • A k:=by
    simp [cE,tilted,A,JH]
  rw [w_,w_,Jo,Jk,bm,bm,Bt]
  unfold gR
  rw [Kz,mul_inv]
  ring
def gY {n d:ℕ} (U:Fin n -> E d) (t fI:ℝ)
    (A:(Fin n -> ℝ) -> ℝ -> Matrix (Fin n) (Fin n) ℝ) (e:E d):Prop :=
  ∀ η:Fin n -> ℝ,∀ᶠ h in 𝓝 (0:ℝ),
    HasDerivAt (fun x => fI * (cdf (cE U η e x) t).toReal)
      (∑ p:Fin n × Fin n,(A η h p.1 p.2 / 2) *
        deriv (fun x => ⟪cE U η e x p.1,cE U η e x p.2⟫_ℝ) h) h
theorem gZ {n d:ℕ} {U:Fin n -> E d}
    {t fI:ℝ} {e:E d} {W:Matrix (Fin n) (Fin n) ℝ}
    (hu:ai U) (he:∀ i,⟪U i,e⟫_ℝ = 0) (m3:‖e‖ = 1)
    (fk:∀ i j,W i j = W j i)
    (ix:∀ i,W i i = -∑ j ∈ Finset.univ.erase i,⟪U i,U j⟫_ℝ * W i j)
    {A:(Fin n -> ℝ) -> ℝ -> Matrix (Fin n) (Fin n) ℝ}
    (e3:∀ η i j,Tendsto (fun h => A η h i j) (𝓝[≠] (0:ℝ)) (𝓝 (W i j)))
    (nt:gY U t fI A e):fc U t fI W e:=by
  intro η
  let f:ℝ -> ℝ:=fun x => fI * (cdf (cE U η e x) t).toReal
  let C:Matrix (Fin n) (Fin n) ℝ:=fun i j => ⟪U i,U j⟫_ℝ
  let w:Fin n × Fin n -> ℝ -> ℝ:=fun p h => A η h p.1 p.2 / 2
  let c:Fin n × Fin n -> ℝ -> ℝ :=
    fun p h => 2 * dL (C p.1 p.2) (η p.1) (η p.2) (h^2)
  let c₀:Fin n × Fin n -> ℝ :=
    fun p => 2 * η p.1 * η p.2 - C p.1 p.2 * (η p.1 ^ 2 + η p.2 ^ 2)
  have hf:ContinuousAt f 0:=(nt η).self_of_nhds.continuousAt
  have hv:∀ᶠ h in 𝓝[≠] (0:ℝ),
      HasDerivAt f (∑ p:Fin n × Fin n,w p h * (c p h * h)) h:=by
    filter_upwards [(nt η).filter_mono Jz] with h hh
    have kp (p:Fin n × Fin n) :
        deriv (fun x => ⟪cE U η e x p.1,cE U η e x p.2⟫_ℝ) h =
          c p h * h:=by
      simp only [j6 hu η he m3,c,C,
        (lr _ _ _ h).deriv]
    simpa only [kp,w] using hh
  have hb:=f6 Finset.univ hf hv
    (w₀:=fun p => W p.1 p.2 / 2) (c₀:=c₀)
    (fun p _ => (e3 η p.1 p.2).div_const 2)
    (fun p _ => ia (C p.1 p.2) (η p.1) (η p.2))
  have zg (i:Fin n):C i i = 1:=by
    change ⟪U i,U i⟫_ℝ = 1
    rw [Jl,hu]
    norm_num
  have hc:(∑ p:Fin n × Fin n,(W p.1 p.2 / 2) * c₀ p) = η ⬝ᵥ (W *ᵥ η) :=
    m2 C W η (fun _ _ => Jq _ _) fk
      (pq zg ix)
  have h0:cE U η e 0 = U:=by
    ext i
    simp [cE,tilted_zero (hu i)]
  rw [hc] at hb
  simpa only [f,h0,<- mul_sub] using hb
end ag
namespace ag
noncomputable section
open Set Matrix Filter MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal
structure k9:Prop where
  first:∀ {n d:ℕ} {U:Fin n -> E d} {t:ℝ},3 <= n -> n <= d + 1 ->
    bY n d t -> cO U t -> Function.Injective U ->
    du U t ((aS d univ).toReal) (ak d U t)
  normal:∀ {n d:ℕ} {U:Fin n -> E d} {t:ℝ},3 <= n -> n <= d + 1 ->
    bY n d t -> cO U t -> Function.Injective U ->
    ∀ e:E d,(∀ i,⟪U i,e⟫_ℝ = 0) -> ‖e‖ = 1 ->
      fc U t ((aS d univ).toReal) (ak d U t) e
  Bu:∀ {n d:ℕ} {U:Fin n -> E d} {t:ℝ},3 <= n -> n <= d + 1 ->
    bY n d t -> cO U t -> Function.Injective U ->
    ∀ i j,a8 (ak d U t) i j ->
      eS U t (ak d U t) i j
theorem i8 (H:k9) :
    c8:=by
  intro n d U t hn ea ht cR hinj
  refine ⟨H.first hn ea ht cR hinj,H.normal hn ea ht cR hinj,?_⟩
  apply jv cR.1 hinj ht.1 (H.Bu hn ea ht cR hinj)
  intro i j hij
  have hW:0 < ax d U t i j:=by
    simpa [ak,hij.1] using hij.2
  exact iT cR.1 hinj hij.1 ht.1
    (by simpa [Jt] using hW)
theorem f7 (H:k9) :
    cL :=
  i7 (i8 H)
def jF {n d:ℕ} (U:Fin n -> E d) (t:ℝ) (e:E d)
    (η:Fin n -> ℝ) (h:ℝ):Matrix (Fin n) (Fin n) ℝ :=
  ak d (cE U η e h) t
structure eD {n d:ℕ} (U:Fin n -> E d) (t:ℝ):Prop where
  single:du U t ((aS d univ).toReal) (ak d U t)
  u_:∀ e:E d,(∀ i,⟪U i,e⟫_ℝ = 0) -> ‖e‖ = 1 ->
    gY U t ((aS d univ).toReal) (jF U t e) e
  pv:∀ e:E d,(∀ i,⟪U i,e⟫_ℝ = 0) -> ‖e‖ = 1 ->
    ∀ η i j,Tendsto (fun h => jF U t e η h i j)
      (𝓝[≠] (0:ℝ)) (𝓝 (ak d U t i j))
theorem eD.normal {n d:ℕ} {U:Fin n -> E d} {t:ℝ}
    (H:eD U t) (hU:ai U)
    (e:E d) (he:∀ i,⟪U i,e⟫_ℝ = 0) (m3:‖e‖ = 1) :
    fc U t ((aS d univ).toReal) (ak d U t) e:=by
  apply gZ hU he m3
    (A:=jF U t e) _ _ (H.pv e he m3)
      (H.u_ e he m3)
  · intro i j
    by_cases h:i = j
    · subst j; rfl
    · have h':j ≠ i:=fun e => h e.symm
      simpa [ak,h,h'] using d9 d U t i j
  · intro i
    simp only [ak,if_true]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_neg (Finset.mem_erase.mp hj).1.symm]
theorem ft
    (nt:∀ {n d:ℕ} {U:Fin n -> E d} {t:ℝ},3 <= n -> n <= d + 1 ->
      bY n d t -> cO U t -> Function.Injective U ->
      eD U t)
    (zh:∀ {n d:ℕ} {U:Fin n -> E d} {t:ℝ},3 <= n -> n <= d + 1 ->
      bY n d t -> cO U t -> Function.Injective U ->
      ∀ i j,a8 (ak d U t) i j ->
        eS U t (ak d U t) i j):cL:=by
  apply f7
  refine ⟨fun hn ea ht hm hi => (nt hn ea ht hm hi).single,?_,@zh⟩
  intro n d U t hn ea ht hm hi
  exact (nt hn ea ht hm hi).normal hm.1
structure oR {n d:ℕ} (U:Fin n -> E d)
    (t:ℝ) (i j:Fin n):Prop where
  cr:∀ θ ∈ Icc (0:ℝ) 1,
    ao U t i j (aA U t i j θ \ aA U t i j 0) ≠ ⊤ ∧
    ao U t i j (aA U t i j 0 \ aA U t i j θ) ≠ ⊤
  vI:bL U t i j (ak d U t i j)
  uD:cN U t i j
  D0:dN U t i j
theorem i9
    {n d:ℕ} {U:Fin n -> E d} {t θ w:ℝ} {i j k:Fin n}
    (bk:k ≠ i) (bC:k ≠ j) (hw:0 < w)
    (CL:ao U t i j (aA U t i j θ \ aA U t i j 0) ≠ ⊤)
    (CM:ao U t i j (aA U t i j 0 \ aA U t i j θ) ≠ ⊤)
    (gX:bL U t i j w) :
    ∃ H:ℝ,0 < ao U t i j
      (aA U t i j θ ∩ {z | aB U t i z <= H}):=by
  have dj:IsClosed (aA U t i j θ):=by
    rw [<- bF U t bk bC θ]
    exact cP ..
  have hSub:aA U t i j θ ⊆ aP U t i j:=fun _ hx => hx.1
  have h1:=gX _ dj.measurableSet hSub CL CM 1 J8
  have h2:=gX _ dj.measurableSet hSub CL CM 2 (by norm_num)
  by_contra! h
  have hzero (H:ℝ):bJ U t i j (aA U t i j θ) H = 0:=by
    have hz:=Kl (h H) (zero_le)
    simp [bJ,measureReal_def,hz]
  simp only [hzero,Real.log_one,mul_zero,add_zero] at h1
  simp only [hzero] at h2
  have hh:=tendsto_nhds_unique h1 h2
  have hp:0 < w * Real.log 2:=mul_pos hw (Real.log_pos (by norm_num))
  linarith
private theorem qY {n:ℕ} (hn:3 <= n) (i j:Fin n) :
    ∃ k:Fin n,k ≠ i ∧ k ≠ j:=by
  classical
  let S:Finset (Fin n):={i,j}
  have zi:S.card <= 2:=by
    have h:=Finset.card_insert_le j ({i}:Finset (Fin n))
    simpa [S,Finset.pair_comm] using h
  by_contra! h
  have cB:(Finset.univ:Finset (Fin n)) ⊆ S:=by
    intro k _
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    by_cases hk:k = i
    · exact Or.inl hk
    · exact Or.inr (h k hk)
  have ti:=Finset.card_le_card cB
  rw [Finset.card_univ,Fintype.card_fin] at ti
  omega
theorem jG
    (va:∀ {n d:ℕ} {U:Fin n -> E d} {t:ℝ},3 <= n -> n <= d + 1 ->
      bY n d t -> cO U t -> Function.Injective U ->
      eD U t)
    (uE:∀ {n d:ℕ} {U:Fin n -> E d} {t:ℝ},3 <= n -> n <= d + 1 ->
      bY n d t -> cO U t -> Function.Injective U ->
      ∀ i j,a8 (ak d U t) i j -> oR U t i j) :
    cL:=by
  apply ft @va
  intro n d U t hn ea ht cR hinj i j hij
  obtain ⟨k,bk,bC⟩:=qY hn i j
  have hd:=uE hn ea ht cR hinj i j hij
  have s6 θ (hθ:θ ∈ Icc (0:ℝ) 1) :=
    i9 bk bC hij.2
      (hd.cr θ hθ).1 (hd.cr θ hθ).2 hd.vI
  have d2:eb U t i j:={
    cr:=hd.cr
    qW:=fun H => cX ht.1 H
    mF:=s6
    lN:=by
      intro θ hθ O hO dg
      have hC:Convex ℝ (aA U t i j θ):=by
        rw [<- bF U t bk bC θ]
        exact k6 ..
      obtain ⟨H,hH⟩:=s6 θ hθ
      have bE:0 < ao U t i j (aA U t i j θ) :=
        hH.trans_le (measure_mono inter_subset_left)
      exact iS ht.1 hC
        (fun _ hx => hx.1) bE hO dg
  }
  exact kB bk bC hij.2
    d2 hd.vI hd.uD hd.D0
end
end ag
namespace ag
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace RealInnerProductSpace
variable {d n:ℕ}
variable {X:Type*} [TopologicalSpace X] {x₀:X}
private def cG (u:E d):E d ≃ₗᵢ[ℝ] E d :=
  (ℝ ∙ u)ᗮ.reflection
set_option maxHeartbeats 1000000 in
private theorem mj (u x:E d) :
    cG u x = x - (2 * (⟪u,x⟫_ℝ / ‖u‖ ^ 2)) • u:=by
  unfold cG
  rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,
    neg_sub]
  congr 1
  simp [two_smul ℕ,<- Lj,<- two_mul]
private theorem iV {f g:X -> E d}
    (hf:ContinuousAt f x₀) (hg:ContinuousAt g x₀) (h0:f x₀ ≠ 0) :
    ContinuousAt (fun h => cG (f h) (g h)) x₀:=by
  simp_rw [mj]
  apply hg.sub
  refine ContinuousAt.smul (f:=fun h => 2 * (⟪f h,g h⟫_ℝ / ‖f h‖ ^ 2)) ?_ hf
  refine Jv.mul ((hf.inner hg).div (hf.norm.pow 2) ?_)
  exact LB _ (norm_ne_zero_iff.mpr h0)
private def cT (a b:E d):E d ≃ₗᵢ[ℝ] E d :=
  (cG a).trans (cG (a+b))
private theorem o_ {a b:E d} (hab:‖a‖ = ‖b‖) :
    cT a b a = b:=by
  have h₁:cG a a = -a:=Submodule.reflection_orthogonalComplement_singleton_eq_neg a
  have h₂:cG (a+b) a = -b:=by
    have hs:‖a‖ = ‖-b‖:=by simpa using hab
    simpa [cG,sub_neg_eq_add] using Submodule.reflection_sub hs
  change cG (a+b) (cG a a) = b
  rw [h₁,map_neg,h₂,neg_neg]
private theorem fe {a b x:E d} (ha:⟪a,x⟫_ℝ = 0)
    (hb:⟪b,x⟫_ℝ = 0):cT a b x = x:=by
  change cG (a+b) (cG a x) = x
  simp [mj,J4,ha,hb]
set_option maxHeartbeats 1000000 in
private theorem fK {a b g:X -> E d}
    (ha:ContinuousAt a x₀) (hb:ContinuousAt b x₀) (hg:ContinuousAt g x₀)
    (lL:a x₀ ≠ 0) (Gl:a x₀ + b x₀ ≠ 0) :
    ContinuousAt (fun h => cT (a h) (b h) (g h)) x₀:=by
  change ContinuousAt (fun h => cG (a h+b h) (cG (a h) (g h))) x₀
  exact iV (ha.add hb) (iV ha hg lL) Gl
private def bQ (a b:E d):E d :=
  b - ⟪a,b⟫_ℝ • a
private def bw (a b:E d):E d :=
  ‖bQ a b‖⁻¹ • bQ a b
private theorem kC {a b:E d} (ha:‖a‖ = 1) (hb:‖b‖ = 1)
    (bH : -1 < ⟪a,b⟫_ℝ) (bI:⟪a,b⟫_ℝ < 1):bQ a b ≠ 0:=by
  intro h
  have heq:b = ⟪a,b⟫_ℝ • a:=K8.mp h
  have hh:=congrArg norm heq
  rw [hb,Jy,ha,mul_one,Real.norm_eq_abs] at hh
  linarith [abs_lt.mpr ⟨bH,bI⟩]
private theorem kq {a b:E d} (h:bQ a b ≠ 0) :
    ‖bw a b‖ = 1:=by
  have hp:=norm_pos_iff.mpr h
  simp [bw,Jy,hp.ne']
private theorem ff {a b:E d} (ha:‖a‖ = 1) :
    ⟪a,bw a b⟫_ℝ = 0:=by
  simp [bw,bQ,Js,Jk,
    Jl,ha]
private theorem nZ {a b:X -> E d}
    (ha:ContinuousAt a x₀) (hb:ContinuousAt b x₀)
    (h:bQ (a x₀) (b x₀) ≠ 0) :
    ContinuousAt (fun s => bw (a s) (b s)) x₀:=by
  have hr:ContinuousAt (fun s => bQ (a s) (b s)) x₀:=hb.sub ((ha.inner (𝕜:=ℝ) hb).smul ha)
  exact (hr.norm.inv₀ (norm_ne_zero_iff.mpr h)).smul hr
private theorem ec {a b z:E d}
    (hp:bQ a b ≠ 0) :
    z ∈ ah a b ↔ ⟪a,z⟫_ℝ = 0 ∧ ⟪bw a b,z⟫_ℝ = 0:=by
  rw [aH]
  have x4:‖bQ a b‖⁻¹ ≠ 0:=inv_ne_zero (norm_ne_zero_iff.mpr hp)
  constructor <;> rintro ⟨ha,hb⟩ <;> refine ⟨ha,?_⟩
  · simp [bw,bQ,Jo,JC,ha,hb]
  · simp only [bw,Jo] at hb
    have hh:=(mul_eq_zero.mp hb).resolve_left x4
    simpa [bQ,Jo,JC,ha] using hh
private def jH (a₀ b₀ a b:E d):E d ≃ₗᵢ[ℝ] E d :=
  let Q:=cT a₀ a
  Q.trans (cT (Q (bw a₀ b₀)) (bw a b))
private theorem sI {a₀ b₀ a b:E d}
    (lL:‖a₀‖ = 1) (ha:‖a‖ = 1)
    (xb:bQ a₀ b₀ ≠ 0) (hp:bQ a b ≠ 0) :
    jH a₀ b₀ a b a₀ = a ∧
      jH a₀ b₀ a b (bw a₀ b₀) = bw a b:=by
  let Q:=cT a₀ a
  let p:=Q (bw a₀ b₀)
  let q:=bw a b
  have hQ:Q a₀ = a:=o_ (lL.trans ha.symm)
  have uR:⟪p,a⟫_ℝ = 0:=by
    change ⟪Q (bw a₀ b₀),a⟫_ℝ = 0
    rw [<- hQ,Q.inner_map_map,Jq a₀]
    exact ff lL
  have sW:⟪q,a⟫_ℝ = 0:=(Jq a q).trans (ff ha)
  constructor
  · change cT p q (Q a₀) = a
    rw [hQ]
    exact fe uR sW
  · change cT p q p = q
    apply o_
    simp [p,q,kq xb,kq hp]
private theorem r9 {a b z:E d} (a6:‖a‖ = 1) (hp:bQ a b ≠ 0)
    (hz:z ∈ ah a b) :
    jH a b a b z = z:=by
  obtain ⟨ha,hb⟩:=(ec hp).mp hz
  have sZ:cT a a (bw a b) = bw a b :=
    fe (ff a6) (ff a6)
  change cT (cT a a (bw a b)) (bw a b)
    (cT a a z) = z
  rw [fe ha ha,sZ]
  exact fe hb hb
set_option maxHeartbeats 1500000 in
private theorem pw {a b:X -> E d} (ha:ContinuousAt a x₀)
    (hb:ContinuousAt b x₀) (lL:‖a x₀‖ = 1)
    (hp:bQ (a x₀) (b x₀) ≠ 0) (z:E d) :
    ContinuousAt (fun s => jH (a x₀) (b x₀) (a s) (b s) z) x₀:=by
  let u:=a x₀
  let v:=bw (a x₀) (b x₀)
  have hu:u ≠ 0:=by exact norm_ne_zero_iff.mp (by simp [u,lL])
  have hv:‖v‖ = 1:=kq hp
  have pT:v ≠ 0:=norm_ne_zero_iff.mp (by simp [hv])
  have qX {x:E d} (hh:x ≠ 0):x + x ≠ 0:=by
    rw [<- two_smul ℝ]
    exact smul_ne_zero (by norm_num) hh
  let f:X -> E d:=fun s => cT u (a s) v
  let g:X -> E d:=fun s => bw (a s) (b s)
  have hf:ContinuousAt f x₀ :=
    fK Jv ha Jv hu (qX hu)
  have hg:ContinuousAt g x₀:=nZ ha hb hp
  have CQ:f x₀ = v:=by
    apply fe <;> exact ff lL
  have zj:g x₀ = v:=rfl
  change ContinuousAt (fun s => cT (f s) (g s) (cT u (a s) z)) x₀
  exact fK hf hg
    (fK (a:=fun _ => u) (g:=fun _ => z)
      Jv ha Jv hu (qX hu))
    (by simpa [CQ] using pT) (by simpa [CQ,zj] using qX pT)
private theorem pz {a₀ b₀ a b:E d} (lL:‖a₀‖ = 1) (ha:‖a‖ = 1)
    (xb:bQ a₀ b₀ ≠ 0) (hp:bQ a b ≠ 0) (z:E d) :
    jH a₀ b₀ a b z ∈ ah a b ↔ z ∈ ah a₀ b₀:=by
  let Q:=jH a₀ b₀ a b
  have hQ:=sI lL ha xb hp
  rw [ec hp,ec xb]
  change (⟪a,Q z⟫_ℝ = 0 ∧ ⟪bw a b,Q z⟫_ℝ = 0) ↔ _
  have ou:⟪a,Q z⟫_ℝ = ⟪a₀,z⟫_ℝ:=by
    rw [<- hQ.1]
    exact Q.inner_map_map _ _
  have pU:⟪bw a b,Q z⟫_ℝ = ⟪bw a₀ b₀,z⟫_ℝ:=by
    rw [<- hQ.2]
    exact Q.inner_map_map _ _
  rw [ou,pU]
def cw (a b:E d) (t:ℝ):E d :=
  (t / (1 + ⟪a,b⟫_ℝ)) • (a+b)
theorem eE {a b:E d} {t:ℝ} (ha:‖a‖ = 1) (hb:‖b‖ = 1)
    (h : -1 < ⟪a,b⟫_ℝ):⟪a,cw a b t⟫_ℝ = t ∧ ⟪b,cw a b t⟫_ℝ = t:=by
  have kn:1 + ⟪a,b⟫_ℝ ≠ 0:=by linarith
  constructor
  · simp only [cw,Jk,Jp,
      Jl,ha,one_pow,JF _ kn]
  · simp only [cw,Jk,Jp,
      Jl,hb,one_pow,Jq a b]
    rw [add_comm ⟪a,b⟫_ℝ 1,JF _ kn]
theorem jI {a b z:E d} {t:ℝ}
    (hz:z ∈ ah a b):⟪z,cw a b t⟫_ℝ = 0:=by
  have h:=aH.mp hz
  rw [cw,Jk,Jp,Jq a z,Jq b z]
  simp [h.1,h.2]
theorem nE {a b:X -> E d} (t:ℝ)
    (ha:ContinuousAt a x₀) (hb:ContinuousAt b x₀) (h : -1 < ⟪a x₀,b x₀⟫_ℝ) :
    ContinuousAt (fun s => cw (a s) (b s) t) x₀:=by
  have kn:1 + ⟪a x₀,b x₀⟫_ℝ ≠ 0:=by linarith
  exact (Jv.div (Jv.add (ha.inner hb)) kn).smul (ha.add hb)
theorem fR
    {U:Fin n -> E d} (hU:ai U) (hinj:Function.Injective U)
    (hd:3 <= d) {t:ℝ} (ht:0 < t) {i j:Fin n}
    (bH : -1 < ⟪U i,U j⟫_ℝ) (bI:⟪U i,U j⟫_ℝ < 1)
    (μ:Measure (ah (U i) (U j))) [μ.IsAddHaarMeasure] :
    let T:=ah (U i) (U j)
    let x₀:=cw (U i) (U j) t
    ∀ᵐ z:T ∂μ,‖(z:E d) + x₀‖ ≠ 1 ∧
      ∀ k:Fin n,k ≠ i -> k ≠ j -> ⟪U k,(z:E d)+x₀⟫_ℝ ≠ t:=by
  let T:=ah (U i) (U j)
  let x₀:=cw (U i) (U j) t
  change ∀ᵐ z:T ∂μ,‖(z:E d) + x₀‖ ≠ 1 ∧
    ∀ k:Fin n,k ≠ i -> k ≠ j -> ⟪U k,(z:E d)+x₀⟫_ℝ ≠ t
  have cS:Module.finrank ℝ T = d - 2:=by
    simpa [Jt] using bn (hU i) (hU j) bH bI
  haveI:Nontrivial T:=Module.nontrivial_of_finrank_pos (by omega:0 < Module.finrank ℝ T)
  have x5:μ {z:T | ‖(z:E d)+x₀‖ = 1} = 0:=by
    apply measure_mono_null _ (Measure.addHaar_sphere μ (0:T)
      (Real.sqrt (1 - ‖x₀‖ ^ 2)))
    intro z hz
    have hp:⟪(z:E d),x₀⟫_ℝ = 0:=jI z.property
    have bm:=JI (z:E d) x₀
    change ‖(z:E d)+x₀‖ = 1 at hz
    rw [hz,hp] at bm
    have heq:‖z‖ ^ 2 = 1 - ‖x₀‖ ^ 2:=by
      change ‖(z:E d)‖ ^ 2 = _
      linarith
    apply mem_sphere_zero_iff_norm.mpr
    rw [<- heq,Real.sqrt_sq (Jw _)]
  have zk:∀ k:Fin n,∀ᵐ z:T ∂μ,
      k ≠ i -> k ≠ j -> ⟪U k,(z:E d)+x₀⟫_ℝ ≠ t:=by
    intro k
    by_cases hk:k ≠ i ∧ k ≠ j
    · let F:Set T:={z | ⟪U k,(z:E d)+x₀⟫_ℝ = t}
      have hF:μ F = 0:=by
        by_cases dg:F.Nonempty
        · obtain ⟨y,hy⟩:=dg
          have xc:=eE (t:=t) (hU i) (hU j) bH
          have hz:=aH.mp y.property
          have hi:⟪U i,(y:E d)+x₀⟫_ℝ = t:=by rw [Jp,hz.1,Kk]; exact xc.1
          have hj:⟪U j,(y:E d)+x₀⟫_ℝ = t:=by rw [Jp,hz.2,Kk]; exact xc.2
          obtain ⟨a,ha⟩:=dI ht (hU i) (hU j) (hU k)
            (hinj.ne hk.1) (hinj.ne hk.2) bI hi hj hy
          let L:T →ₗ[ℝ] ℝ:=(innerSL ℝ (U k)).toLinearMap.comp T.subtype
          have hL (z:T):L z = ⟪U k,(z:E d)⟫_ℝ:=rfl
          have Bv:Function.Surjective L:=by
            have Gm:L a ≠ 0:=ha
            intro b
            exact ⟨(b / L a) • a,by simp [JF _ Gm]⟩
          obtain ⟨c,_,hc⟩:=L.exists_map_addHaar_eq_smul_addHaar μ volume Bv
          have heq:F = L ⁻¹' {t - ⟪U k,x₀⟫_ℝ}:=by
            ext z
            change (⟪U k,(z:E d)+x₀⟫_ℝ = t) ↔ L z = t - ⟪U k,x₀⟫_ℝ
            rw [Jp,hL]
            exact eq_sub_iff_add_eq.symm
          rw [heq,<- Measure.map_apply L.continuous_of_finiteDimensional.measurable
            (measurableSet_singleton _),hc,Measure.smul_apply,measure_singleton,Lz]
        · rw [Set.not_nonempty_iff_eq_empty.mp dg,measure_empty]
      have Gn:∀ᵐ z:T ∂μ,⟪U k,(z:E d)+x₀⟫_ℝ ≠ t :=
        ae_iff.mpr (by simpa only [F,not_not] using hF)
      exact Gn.mono fun _ hz _ _ => hz
    · apply Filter.Eventually.of_forall
      intro z bk bC
      exact (hk ⟨bk,bC⟩).elim
  have nQ:∀ᵐ z:T ∂μ,‖(z:E d) + x₀‖ ≠ 1 :=
    ae_iff.mpr (by simpa only [not_not] using x5)
  exact nQ.and (Filter.eventually_all.mpr zk)
private theorem oD (U:Fin n -> E d) (t:ℝ) (i j:Fin n) :
    MeasurableSet (di U t i j ∩ ball 0 1):=by
  have hP:IsClosed (bU U t):=by
    have he:bU U t = ⋂ k,{x | ⟪U k,x⟫_ℝ <= t}:=by
      ext x
      simp [bb]
    rw [he]
    exact KZ (fun k => JG ((innerSL ℝ (U k)).continuous) Jm)
  have hF (k:Fin n):IsClosed (facet U t k) :=
    hP.inter (JX (Jm.sub (innerSL ℝ (U k)).continuous) Jm)
  exact ((hF i).inter (hF j)).measurableSet.inter K1
set_option maxHeartbeats 1800000 in
private theorem m4 [FirstCountableTopology X]
    {u:X -> Fin n -> E d} (hu:∀ k,ContinuousAt (fun h => u h k) x₀)
    (a6:∀ h,ai (u h)) (hinj:Function.Injective (u x₀))
    (hd:3 <= d) {t:ℝ} (ht:0 < t) {i j:Fin n}
    (bH : -1 < ⟪u x₀ i,u x₀ j⟫_ℝ) (bI:⟪u x₀ i,u x₀ j⟫_ℝ < 1) :
    let A (h:X):Set (E d):=di (u h) t i j ∩ ball 0 1
    let μ:Measure (E d):=μH[((d - 2:ℕ):ℝ)]
    Tendsto (fun h => μ (A h)) (𝓝 x₀) (𝓝 (μ (A x₀))) ∧ μ (A x₀) ≠ ⊤:=by
  dsimp only
  let a (h:X):=u h i
  let b (h:X):=u h j
  let c (h:X):=⟪a h,b h⟫_ℝ
  let T:=ah (a x₀) (b x₀)
  let x (h:X):=cw (a h) (b h) t
  let Q (h:X):=jH (a x₀) (b x₀) (a h) (b h)
  let e (h:X) (z:T):E d:=Q h (z:E d) + x h
  let A (h:X):Set (E d):=di (u h) t i j ∩ ball 0 1
  let B (h:X):Set T:=e h ⁻¹' A h
  let μ:Measure T:=μH[((d - 2:ℕ):ℝ)]
  have cS:Module.finrank ℝ T = d - 2:=by
    simpa [Jt] using bn (a6 x₀ i) (a6 x₀ j) bH bI
  letI:μ.IsAddHaarMeasure:=by
    dsimp [μ]
    rw [<- cS]
    infer_instance
  have vJ:ContinuousAt c x₀:=(hu i).inner (hu j)
  have r_:∀ᶠ h:X in 𝓝 x₀,-1 < c h ∧ c h < 1 :=
    (Jv.eventually_lt vJ bH).and (vJ.eventually_lt Jv bI)
  have t8 : -1 < c x₀ ∧ c x₀ < 1:=⟨bH,bI⟩
  have zl:bQ (a x₀) (b x₀) ≠ 0 :=
    kC (a6 x₀ i) (a6 x₀ j) bH bI
  have pA {h:X} (hg : -1 < c h ∧ c h < 1) (z:E d) :
      Q h z ∈ ah (a h) (b h) ↔ z ∈ T :=
    pz (a6 x₀ i) (a6 h i) zl
      (kC (a6 h i) (a6 h j) hg.1 hg.2) z
  have uQ {h:X} (hg : -1 < c h ∧ c h < 1) :
      ⟪a h,x h⟫_ℝ = t ∧ ⟪b h,x h⟫_ℝ = t :=
    eE (a6 h i) (a6 h j) hg.1
  have zm (h:X):Isometry (e h):=Isometry.of_dist_eq (by
    intro z w
    change dist (Q h (z:E d) + x h) (Q h (w:E d) + x h) = dist (z:E d) (w:E d)
    rw [KV,(Q h).isometry.dist_eq])
  have gQ (z:T):e x₀ z = (z:E d) + x x₀:=by
    change Q x₀ (z:E d) + x x₀ = (z:E d) + x x₀
    rw [show Q x₀ (z:E d) = (z:E d) from r9 (a6 x₀ i) zl z.property]
  have ga {h:X} (hg : -1 < c h ∧ c h < 1):e h '' B h = A h:=by
    refine Kh (image_preimage_subset _ _) ?_
    intro y hy
    let z:=(Q h).symm (y - x h)
    have CS:Q h z = y - x h:=(Q h).apply_symm_apply _
    have hz:z ∈ T:=by
      apply (pA hg z).mp
      rw [CS,aH]
      obtain ⟨_,hi,hj⟩:=bD.mp hy.1
      change ⟪a h,y⟫_ℝ = t at hi
      change ⟪b h,y⟫_ℝ = t at hj
      rw [Js,Js,hi,hj,(uQ hg).1,(uQ hg).2,Ks]
      exact ⟨rfl,rfl⟩
    have xd:e h ⟨z,hz⟩ = y:=by
      change Q h z + x h = y
      rw [CS,JO]
    exact ⟨⟨z,hz⟩,by change e h ⟨z,hz⟩ ∈ A h; rwa [xd],xd⟩
  have dB {h:X} (hg : -1 < c h ∧ c h < 1) (z:T) :
      z ∈ B h ↔ ‖e h z‖ < 1 ∧ ∀ k:Fin n,k ≠ i -> k ≠ j -> ⟪u h k,e h z⟫_ℝ <= t:=by
    have hz:=aH.mp ((pA hg z).mpr z.property)
    have hi:⟪u h i,e h z⟫_ℝ = t:=by
      change ⟪a h,Q h (z:E d) + x h⟫_ℝ = t
      rw [Jp,hz.1,Kk,(uQ hg).1]
    have hj:⟪u h j,e h z⟫_ℝ = t:=by
      change ⟪b h,Q h (z:E d) + x h⟫_ℝ = t
      rw [Jp,hz.2,Kk,(uQ hg).2]
    change e h z ∈ di (u h) t i j ∩ ball 0 1 ↔ _
    simp only [mem_inter_iff,bD,bb,Lr,hi,hj,
      and_true,eq_self]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨h2,fun k _ _ => h1 k⟩
    · rintro ⟨h2,h1⟩
      refine ⟨fun k => ?_,h2⟩
      by_cases bk:k = i
      · subst k; exact hi.le
      by_cases bC:k = j
      · subst k; exact hj.le
      exact h1 k bk bC
  have vK:ContinuousAt x x₀:=nE t (hu i) (hu j) bH
  have zn (z:T):ContinuousAt (fun h => e h z) x₀ :=
    (pw (hu i) (hu j) (a6 x₀ i) zl z).add vK
  have CT (h:X):MeasurableSet (B h) :=
    (zm h).continuous.measurable (oD _ _ _ _)
  let R:=2 + ‖x x₀‖
  let K:=closedBall (0:T) R
  have hR:∀ᶠ h:X in 𝓝 x₀,‖x h‖ < ‖x x₀‖ + 1 :=
    vK.norm.eventually_lt Jv (by linarith)
  have hbound {h:X} (hh:‖x h‖ < ‖x x₀‖ + 1):B h ⊆ K:=by
    intro z hz
    have hb:‖e h z‖ < 1:=Lr.mp hz.2
    have Bw:=KK (e h z) (x h)
    have hQ:e h z - x h = Q h (z:E d):=Lk _ _
    rw [hQ,(Q h).norm_map] at Bw
    apply mem_closedBall_zero_iff.mpr
    change ‖(z:E d)‖ <= 2 + ‖x x₀‖
    linarith
  have hK:μ K ≠ ⊤:=(isCompact_closedBall _ _).measure_lt_top.ne
  have kT:Tendsto (fun h => μ (B h)) (𝓝 x₀) (𝓝 (μ (B x₀))):=by
    apply tendsto_measure_of_ae_tendsto_indicator _ (CT x₀) CT KN hK
      (hR.mono fun _ => hbound)
    have qi:=fR (a6 x₀) hinj hd ht bH bI μ
    filter_upwards [qi] with z hz
    obtain ⟨hb,hw⟩:=hz
    rw [<- gQ] at hb
    have zq:∀ᶠ h:X in 𝓝 x₀,(‖e h z‖ < 1 ↔ ‖e x₀ z‖ < 1):=by
      rcases Ky hb with h1|h1
      · exact ((zn z).norm.eventually_lt Jv h1).mono
          (fun _ hh => Ld hh h1)
      · exact (Jv.eventually_lt (zn z).norm h1).mono
          (fun _ hh => K2 (Kr hh.le) (Kr h1.le))
    have zr (k:Fin n):∀ᶠ h:X in 𝓝 x₀,k ≠ i -> k ≠ j ->
        (⟪u h k,e h z⟫_ℝ <= t ↔ ⟪u x₀ k,e x₀ z⟫_ℝ <= t):=by
      by_cases hh:k ≠ i ∧ k ≠ j
      · have hn:⟪u x₀ k,e x₀ z⟫_ℝ ≠ t:=by
          rw [gQ]
          exact hw k hh.1 hh.2
        have hc':ContinuousAt (fun h => ⟪u h k,e h z⟫_ℝ) x₀:=(hu k).inner (zn z)
        rcases Ky hn with hs|hs
        · exact (hc'.eventually_lt Jv hs).mono
            (fun _ ha _ _ => Ld ha.le hs.le)
        · exact (Jv.eventually_lt hc' hs).mono
            (fun _ ha _ _ => K2 (KM ha) (KM hs))
      · exact Eventually.of_forall (fun _ bk bC => (hh ⟨bk,bC⟩).elim)
    filter_upwards [r_,zq,Filter.eventually_all.mpr zr] with h hh pU ox
    rw [dB hh z,dB t8 z]
    exact and_congr pU (KR fun k =>
      KE fun bk => KE fun bC => ox k bk bC)
  let ν:Measure (E d):=μH[((d - 2:ℕ):ℝ)]
  have rM {h:X} (hg : -1 < c h ∧ c h < 1):ν (A h) = μ (B h):=by
    rw [<- ga hg]
    exact (zm h).hausdorffMeasure_image (Or.inl (by positivity)) _
  have dC:μ (B x₀) ≠ ⊤ :=
    measure_ne_top_of_subset (hbound (by linarith)) hK
  refine ⟨?_,?_⟩
  · change Tendsto (fun h => ν (A h)) (𝓝 x₀) (𝓝 (ν (A x₀)))
    rw [rM t8]
    exact kT.congr' (r_.mono fun h hg => (rM hg).symm)
  · change ν (A x₀) ≠ ⊤
    rwa [rM t8]
theorem g0 [FirstCountableTopology X]
    {u:X -> Fin n -> E d} (hu:∀ k,ContinuousAt (fun h => u h k) x₀)
    (a6:∀ h,ai (u h)) (hinj:Function.Injective (u x₀))
    (hd:3 <= d) {t:ℝ} (ht:0 < t) {i j:Fin n} (dg:i ≠ j) :
    ContinuousAt (fun h => ax d (u h) t i j) x₀:=by
  let c (h:X):=⟪u h i,u h j⟫_ℝ
  have hc:ContinuousAt c x₀:=(hu i).inner (hu j)
  by_cases se:c x₀ = -1
  · have bm:‖u x₀ i + u x₀ j‖ = 0:=by
      have h:=JI (u x₀ i) (u x₀ j)
      change ⟪u x₀ i,u x₀ j⟫_ℝ = -1 at se
      rw [a6 x₀ i,a6 x₀ j,se] at h
      nlinarith [Jw (u x₀ i + u x₀ j)]
    have hl:ContinuousAt (fun h => ‖u h i + u h j‖) x₀:=((hu i).add (hu j)).norm
    have he:∀ᶠ h:X in 𝓝 x₀,‖u h i + u h j‖ < 2*t :=
      hl.eventually_lt Jv (by rw [bm]; positivity)
    have hw:∀ᶠ h:X in 𝓝 x₀,ax d (u h) t i j = 0:=by
      filter_upwards [he] with h hh
      have t5:di (u h) t i j ∩ ball 0 1 = ∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have vn:‖x‖ < 1:=Lr.mp hx.2
        have k4:=(bD.mp hx.1).2.1
        have yx:=(bD.mp hx.1).2.2
        have zt:=KP (u h i + u h j) x
        rw [J4,k4,yx] at zt
        have hbound:=Jn vn.le (Jw (u h i + u h j))
        rw [mul_one] at hbound
        linarith
      simp [ax,t5]
    have Gp:ax d (u x₀) t i j = 0:=by
      simp [ax,show ⟪u x₀ i,u x₀ j⟫_ℝ = -1 from se]
    change Tendsto (fun h => ax d (u h) t i j) (𝓝 x₀)
      (𝓝 (ax d (u x₀) t i j))
    rw [Gp]
    exact KC.congr' (hw.mono fun _ h => h.symm)
  · have bH : -1 < c x₀:=by
      have h:=JK (u x₀ i) (u x₀ j)
      rw [a6 x₀ i,a6 x₀ j,mul_one] at h
      exact JQ (abs_le.mp h).1 (fun hh => se hh.symm)
    have bI:c x₀ < 1:=dh (u x₀) (a6 x₀) hinj dg
    let A (h:X):Set (E d):=di (u h) t i j ∩ ball 0 1
    let ν:Measure (E d):=μH[((d - 2:ℕ):ℝ)]
    have u4:=m4 hu a6 hinj hd ht bH bI
    have Bx:ContinuousAt (fun h => ((al (V:=E d) (d - 2)) (A h)).toReal) x₀:=by
      have h:Tendsto (fun h => (ν (A h)).toReal) (𝓝 x₀) (𝓝 ((ν (A x₀)).toReal)) :=
        (ENNReal.tendsto_toReal u4.2).comp u4.1
      unfold ContinuousAt
      simp only [al,Measure.smul_apply,Ju,ENNReal.toReal_mul]
      apply Filter.Tendsto.const_mul
      exact h
    have kn:ContinuousAt (fun h => Real.sqrt (1 - (c h)^2)) x₀ :=
      Real.continuous_sqrt.continuousAt.comp (Jv.sub (hc.pow 2))
    have qX:Real.sqrt (1-(c x₀)^2) ≠ 0:=by
      apply (Real.sqrt_pos.2 ?_).ne'
      nlinarith only [mul_pos (sub_pos.2 bI) (show 0 < 1+c x₀ by linarith)]
    have Bz:=Bx.div kn qX
    have he:∀ᶠ h:X in 𝓝 x₀,c h ≠ -1 :=
      (Jv.eventually_lt hc bH).mono (fun _ hh => hh.ne')
    let F (h:X):=((al (V:=E d) (d - 2)) (A h)).toReal /
      Real.sqrt (1 - (c h)^2)
    have vL:F x₀ = ax d (u x₀) t i j:=by
      unfold ax
      rw [if_neg se]
    change Tendsto (fun h => ax d (u h) t i j) (𝓝 x₀)
      (𝓝 (ax d (u x₀) t i j))
    rw [<- vL]
    have hF:Tendsto F (𝓝 x₀) (𝓝 (F x₀)):=Bz.tendsto
    apply hF.congr'
    filter_upwards [he] with h hh
    symm
    unfold ax
    rw [if_neg hh]
theorem ji [FirstCountableTopology X]
    {u:X -> Fin n -> E d} (hu:∀ k,ContinuousAt (fun h => u h k) x₀)
    (a6:∀ h,ai (u h)) (hinj:Function.Injective (u x₀))
    (hd:3 <= d) {t:ℝ} (ht:0 < t) (i j:Fin n) :
    ContinuousAt (fun h => ak d (u h) t i j) x₀:=by
  classical
  by_cases h:i = j
  · subst j
    simp only [ak,if_true]
    apply ContinuousAt.neg
    unfold ContinuousAt
    apply tendsto_finset_sum
    intro k hk
    have bk:k ≠ i:=(Finset.mem_erase.mp hk).1
    have hc:ContinuousAt (fun h => ⟪u h i,u h k⟫_ℝ) x₀:=(hu i).inner (hu k)
    exact (hc.mul (g0 hu a6 hinj hd ht bk.symm)).tendsto
  · simp only [ak,h,LP]
    exact g0 hu a6 hinj hd ht h
theorem lP
    {U:Fin n -> E d} (hU:ai U) (hinj:Function.Injective U)
    (hd:3 <= d) {t:ℝ} (ht:0 < t)
    (e:E d) (he:∀ i,⟪U i,e⟫_ℝ = 0) (η:Fin n -> ℝ) (i j:Fin n) :
    Tendsto (fun h => ak d (cE U η e h) t i j)
      (𝓝[≠] (0:ℝ)) (𝓝 (ak d U t i j)):=by
  let u (h:ℝ):=cE U η e h
  have CV:u 0 = U:=by
    funext k
    exact tilted_zero (hU k)
  have hu (k:Fin n):ContinuousAt (fun h => u h k) 0:=by
    let f (h:ℝ):=U k + h • (η k • e)
    have hf:ContinuousAt f 0:=Jv.add (continuousAt_id.smul Jv)
    have hn:‖f 0‖ ≠ 0:=by simp [f,hU k]
    change ContinuousAt (fun h => ‖f h‖⁻¹ • f h) 0
    exact (hf.norm.inv₀ hn).smul hf
  have a6 (h:ℝ):ai (u h):=fun k =>
    i3 (U k) (η k • e) (hU k) (by simp [Jk,he k]) h
  have hh:=ji hu a6 (CV.symm ▸ hinj) hd ht i j
  change Tendsto (fun h => ak d (u h) t i j) (𝓝 0)
    (𝓝 (ak d (u 0) t i j)) at hh
  rw [CV] at hh
  exact hh.mono_left Jz
end
end ag
namespace ag
noncomputable section
open Set Metric Filter
open scoped Topology BigOperators InnerProductSpace RealInnerProductSpace ENNReal
private def bz {ι:Type*} [DecidableEq ι] (S:Finset ι) (a h:ℝ):ι -> ℝ :=
  fun k => if k ∈ S then h else a
set_option maxHeartbeats 1700000 in
theorem lu {ι:Type*} [Fintype ι] [DecidableEq ι]
    {F:(ι -> ℝ) -> ℝ} {G:ι -> (ι -> ℝ) -> ℝ} (a:ℝ)
    (rN:∀ᶠ p:ι -> ℝ in 𝓝 (fun _:ι => a),
      ∀ i,HasDerivAt (fun s => F (Function.update p i s)) (G i p) (p i))
    (hG:∀ i,ContinuousAt (G i) (fun _:ι => a)) :
    HasDerivAt (fun h => F (fun _:ι => h)) (∑ i,G i (fun _:ι => a)) a:=by
  let p₀:ι -> ℝ:=fun _ => a
  have gQ (S:Finset ι):bz S a a = p₀:=by
    funext k
    simp [bz,p₀]
  have lQ (S:Finset ι) (i:ι) (hi:i ∉ S) :
      Tendsto (fun h => (F (bz (insert i S) a h) -
        F (bz S a h)) / (h - a)) (𝓝[≠] a) (𝓝 (G i p₀)):=by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have D1:∀ᶠ p:ι -> ℝ in 𝓝 p₀,dist (G i p) (G i p₀) < ε :=
      (hG i).eventually (ball_mem_nhds _ hε)
    obtain ⟨δ,hδ,xe⟩:=Metric.mem_nhds_iff.mp (rN.and D1)
    have sg:∀ᶠ h:ℝ in 𝓝[≠] a,dist h a < δ :=
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)
    have dg:∀ᶠ h:ℝ in 𝓝[≠] a,h ≠ a:=J5
    filter_upwards [sg,dg] with h hh zu
    let p (s:ℝ):=Function.update (bz S a h) i s
    let f (s:ℝ):=F (p s)
    let g (s:ℝ):=G i (p s)
    have hb {s:ℝ} (hs:s ∈ Set.uIcc a h):p s ∈ ball p₀ δ:=by
      apply mem_ball.mpr
      rw [dist_pi_lt_iff hδ]
      intro k
      by_cases hk:k = i
      · subst k
        simpa [p,p₀,Real.dist_eq] using (abs_sub_left_of_mem_uIcc hs).trans_lt (by simpa [Real.dist_eq] using hh)
      · by_cases CW:k ∈ S
        · simpa [p,p₀,Function.update_of_ne hk,bz,CW] using hh
        · simp [p,p₀,Function.update_of_ne hk,bz,CW,hδ]
    have kp {s:ℝ} (hs:s ∈ Set.uIcc a h):HasDerivAt f (g s) s:=by
      have h:=(xe (hb hs)).1 i
      simpa [p,f,g,Function.update_idem] using h
    have D3:∃ s ∈ Set.uIcc a h,g s = (f h - f a) / (h-a):=by
      rcases Ky zu with hl|hg
      · rw [Set.uIcc_of_ge hl.le] at *
        obtain ⟨s,hs,nQ⟩:=exists_hasDerivAt_eq_slope f g hl
          (fun s hs => (kp hs).continuousAt.continuousWithinAt)
          (fun s hs => kp (Ioo_subset_Icc_self hs))
        refine ⟨s,Ioo_subset_Icc_self hs,nQ.trans ?_⟩
        field_simp [sub_ne_zero.mpr zu,sub_ne_zero.mpr zu.symm]
        ring
      · rw [Set.uIcc_of_le hg.le] at *
        obtain ⟨s,hs,nQ⟩:=exists_hasDerivAt_eq_slope f g hg
          (fun s hs => (kp hs).continuousAt.continuousWithinAt)
          (fun s hs => kp (Ioo_subset_Icc_self hs))
        exact ⟨s,Ioo_subset_Icc_self hs,nQ⟩
    obtain ⟨s,hs,t9⟩:=D3
    have Gq:p h = bz (insert i S) a h:=by
      funext k
      by_cases hk:k = i
      · subst k
        simp [p,bz]
      · simp [p,bz,hk]
    have yG:p a = bz S a h:=by
      funext k
      by_cases hk:k = i
      · subst k
        simp [p,bz,hi]
      · simp [p,Function.update_of_ne hk]
    have CX:=(xe (hb hs)).2
    change dist (g s) (G i p₀) < ε at CX
    rwa [t9,show f h = F (bz (insert i S) a h) from congrArg F Gq,
      show f a = F (bz S a h) from congrArg F yG] at CX
  have hsum:∀ S:Finset ι,
      Tendsto (fun h => (F (bz S a h) - F p₀) / (h-a))
        (𝓝[≠] a) (𝓝 (∑ i ∈ S,G i p₀)):=by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have hz:∀ h,bz (∅:Finset ι) a h = p₀:=by
        intro h
        funext k
        simp [bz,p₀]
      simp [hz]
    | insert i S hi ih =>
      rw [Finset.sum_insert hi]
      apply ((lQ S i hi).add ih).congr'
      exact Eventually.of_forall fun h => by
        dsimp
        rw [<- add_div]
        congr 1
        ring
  rw [hasDerivAt_iff_tendsto_slope]
  have hh:=hsum Finset.univ
  have D4 (h:ℝ):bz (Finset.univ:Finset ι) a h = fun _ => h:=by
    funext k
    simp [bz]
  simpa [slope_fun_def_field,D4,p₀] using hh
variable {n d:ℕ}
private theorem iC {x y:E d} (hx:‖x‖ = 1)
    (hy:⟪x,y⟫_ℝ = 0) (s:ℝ):x + s • y ≠ 0:=by
  intro hz
  have hh:=congrArg (fun z:E d => ⟪x,z⟫_ℝ) hz
  simp [Jp,Jk,Jl,hx,hy] at hh
private theorem nR {x y:E d} (hx:‖x‖ = 1)
    (hy:⟪x,y⟫_ℝ = 0):Continuous (tilted x y):=by
  let f:ℝ -> E d:=fun s => x + s • y
  have hf:Continuous f:=Jm.add (JV.smul Jm)
  have hh:∀ s,‖f s‖ ≠ 0 :=
    fun s => norm_ne_zero_iff.mpr (iC hx hy s)
  exact (hf.norm.inv₀ hh).smul hf
private theorem m5 {z:E d} {r:ℝ} (hr:0 < r) :
    ‖r • z‖⁻¹ • (r • z) = ‖z‖⁻¹ • z:=by
  rw [Jy,Real.norm_eq_abs,JL hr,mul_inv_rev,JH,
    Kd,JA hr.ne',mul_one]
private def dD (x y:E d) (a:ℝ):E d :=
  ‖x + a • y‖⁻¹ • (y - ⟪tilted x y a,y⟫_ℝ • tilted x y a)
private theorem jj {x y:E d} (hx:‖x‖ = 1)
    (hy:⟪x,y⟫_ℝ = 0) (a:ℝ):⟪tilted x y a,dD x y a⟫_ℝ = 0:=by
  simp [dD,Jk,Js,
    Jl,i3 x y hx hy a]
private theorem n0 {x y:E d} (hx:‖x‖ = 1)
    (hy:⟪x,y⟫_ℝ = 0):Continuous (dD x y):=by
  let F:ℝ -> E d:=fun s => x + s • y
  have hF:Continuous F:=Jm.add (JV.smul Jm)
  have bm:∀ s,‖F s‖ ≠ 0:=fun s => norm_ne_zero_iff.mpr (iC hx hy s)
  have hq:=nR hx hy
  exact (hF.norm.inv₀ bm).smul (Jm.sub ((hq.inner (𝕜:=ℝ) Jm).smul hq))
set_option maxHeartbeats 1200000 in
private theorem k_ {x y:E d} (hx:‖x‖ = 1)
    (hy:⟪x,y⟫_ℝ = 0) (a:ℝ) :
    ∃ ρ:ℝ -> ℝ,ρ a = 0 ∧ HasDerivAt ρ 1 a ∧
      (fun s => tilted (tilted x y a) (dD x y a) (ρ s)) =ᶠ[𝓝 a] tilted x y:=by
  let r:=‖x + a • y‖
  let p:=tilted x y a
  let c:=⟪p,y⟫_ℝ
  let D (s:ℝ):=r + (s-a)*c
  let ρ (s:ℝ):=((s-a)*r) / D s
  have hr:0 < r:=norm_pos_iff.mpr (iC hx hy a)
  have hD:Continuous D:=by
    dsimp [D]
    fun_prop
  have zv:D a = r:=by simp [D]
  have zw:ρ a = 0:=by simp [ρ]
  have CY (c:ℝ):HasDerivAt (fun s:ℝ => (s-a)*c) c a:=by
    simpa using ((Ka a).sub_const a).mul_const c
  have Gr:HasDerivAt D c a:=(CY c).const_add r
  have hρ:HasDerivAt ρ 1 a:=by
    refine ((CY r).div Gr (by rw [zv]; exact hr.ne')).congr_deriv ?_
    rw [zv,Ks,zero_mul,zero_mul,K7,<- pow_two,K3 (LB _ hr.ne')]
  refine ⟨ρ,zw,hρ,?_⟩
  have bE:∀ᶠ s:ℝ in 𝓝 a,0 < D s :=
    Jv.eventually_lt hD.continuousAt (by rw [zv]; exact hr)
  filter_upwards [bE] with s hs
  have hp:r • p = x + a • y:=by
    change r • (r⁻¹ • (x + a • y)) = x + a • y
    rw [JH,J_ hr.ne',Kt]
  have hv:dD x y a = r⁻¹ • (y - c • p):=rfl
  have Gs:D s • (p + ρ s • dD x y a) = x + s • y:=by
    rw [hv,JH,K9,JH]
    have heq:D s * (ρ s * r⁻¹) = s - a:=by
      dsimp only [ρ]
      field_simp [hs.ne',hr.ne']
    rw [heq]
    dsimp only [D]
    rw [Lj,hp,LN,JH,LL]
    abel
  change ‖p + ρ s • dD x y a‖⁻¹ • _ = ‖x + s • y‖⁻¹ • _
  rw [<- Gs]
  exact (m5 hs).symm
private theorem pB {x y:E d} (hx:‖x‖ = 1)
    (hy:⟪x,y⟫_ℝ = 0):HasDerivAt (tilted x y) y 0:=by
  let f:ℝ -> E d:=fun s => x + s • y
  let q:ℝ -> ℝ:=fun s => 1 + s^2 * ‖y‖^2
  have hf:HasDerivAt f y 0:=by
    simpa [f] using ((Ka (0:ℝ)).smul_const y).const_add x
  have hq:HasDerivAt q 0 0:=by
    simpa [q] using ((((Ka (0:ℝ)).pow 2).mul_const (‖y‖^2)).const_add 1)
  have bm (s:ℝ):‖f s‖ = Real.sqrt (q s):=by
    have heq:‖f s‖ ^ 2 = q s:=by
      dsimp only [f,q]
      rw [JI,hx,Jk,hy,Jy,Real.norm_eq_abs,mul_pow,sq_abs]
      ring
    rw [<- heq,Real.sqrt_sq (Jw _)]
  have hd:HasDerivAt (fun s => (Real.sqrt (q s))⁻¹) 0 0:=by
    have Gt:=hq.sqrt (by simp [q])
    refine (Gt.inv (by simp [q])).congr_deriv ?_
    simp
  have H:=hd.fun_smul hf
  have H':HasDerivAt (fun s => (Real.sqrt (q s))⁻¹ • f s) y 0:=by
    simpa [q] using H
  convert H' using 1
  funext s
  change ‖f s‖⁻¹ • f s = _
  rw [bm]
private theorem gG {x y:E d} (hx:‖x‖ = 1)
    (hy:⟪x,y⟫_ℝ = 0) (a:ℝ) :
    HasDerivAt (tilted x y) (dD x y a) a:=by
  obtain ⟨ρ,zw,hρ,iU⟩:=k_ hx hy a
  have H:=pB (i3 _ _ hx hy a) (jj hx hy a)
  rw [<- zw] at H
  have H':=H.scomp a hρ
  exact ((H'.congr_deriv (by simp)).congr_of_eventuallyEq iU.symm)
private theorem g1 {X:Type*} [TopologicalSpace X] {a:X}
    {u:X -> Fin n -> E d} (h:∀ i,ContinuousAt (fun p => u p i) a)
    (ha:Function.Injective (u a)) :
    ∀ᶠ p:X in 𝓝 a,Function.Injective (u p):=by
  have dg (i j:Fin n):∀ᶠ p:X in 𝓝 a,i ≠ j -> u p i ≠ u p j:=by
    by_cases hij:i = j
    · exact Eventually.of_forall (fun _ hn => (hn hij).elim)
    · have hs:u a i - u a j ≠ 0:=sub_ne_zero.mpr (ha.ne hij)
      exact (((h i).sub (h j)).eventually_ne hs).mono
        (fun _ hp _ he => hp (K8.mpr he))
  filter_upwards [Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (dg i))] with p hp
  exact fun i j h => by_contra fun hij => hp i j hij h
set_option maxHeartbeats 2400000 in
theorem gy
    {U:Fin n -> E d} (hU:ai U) (hinj:Function.Injective U)
    (hd:3 <= d) {t:ℝ} (ht:0 < t)
    (e:E d) (he:∀ i,⟪U i,e⟫_ℝ = 0) {fI:ℝ}
    (zx:∀ V:Fin n -> E d,ai V -> Function.Injective V ->
      du V t fI (ak d V t)) :
    gY U t fI (fun η h => ak d (cE U η e h) t) e:=by
  classical
  intro η
  let q (i:Fin n):=tilted (U i) (η i • e)
  let v (i:Fin n):=dD (U i) (η i • e)
  let V (p:Fin n -> ℝ) (i:Fin n):=q i (p i)
  let F (p:Fin n -> ℝ):=fI * (cdf (V p) t).toReal
  let G (i:Fin n) (p:Fin n -> ℝ) :=
    ∑ j,ak d (V p) t i j * ⟪v i (p i),V p j⟫_ℝ
  have pA (i:Fin n):⟪U i,η i • e⟫_ℝ = 0:=by
    simp [Jk,he i]
  have hq (i:Fin n):Continuous (q i):=nR (hU i) (pA i)
  have hv (i:Fin n):Continuous (v i):=n0 (hU i) (pA i)
  have hV (p:Fin n -> ℝ):ai (V p) :=
    fun i => i3 _ _ (hU i) (pA i) (p i)
  have hzero:(fun i => q i 0) = U:=by
    funext i
    exact tilted_zero (hU i)
  have sg:∀ᶠ h:ℝ in 𝓝 0,Function.Injective (fun i => q i h) :=
    g1 (u:=fun h i => q i h)
      (fun i => (hq i).continuousAt) (by
        change Function.Injective (fun i => q i 0)
        rw [hzero]
        exact hinj)
  filter_upwards [sg] with h hh
  let p₀:Fin n -> ℝ:=fun _ => h
  have zy (i:Fin n):Continuous (fun p => V p i):=(hq i).comp (Lx i)
  have xg:Function.Injective (V p₀):=hh
  have zA:∀ᶠ p:Fin n -> ℝ in 𝓝 p₀,Function.Injective (V p) :=
    g1 (fun i => (zy i).continuousAt) xg
  have rN:∀ᶠ p:Fin n -> ℝ in 𝓝 p₀,
      ∀ i,HasDerivAt (fun s => F (Function.update p i s)) (G i p) (p i):=by
    filter_upwards [zA] with p hp i
    obtain ⟨ρ,Gu,hρ,iU⟩:=k_ (hU i) (pA i) (p i)
    have BA:⟪V p i,v i (p i)⟫_ℝ = 0:=jj (hU i) (pA i) _
    have nt:=zx (V p) (hV p) hp i (v i (p i)) BA
    rw [<- Gu] at nt
    have BF:=nt.comp (p i) hρ
    apply (BF.congr_deriv (mul_one _)).congr_of_eventuallyEq
    filter_upwards [iU] with s hs
    have wE:V (Function.update p i s) = cn (V p) i (v i (p i)) (ρ s):=by
      funext k
      by_cases bk:k = i
      · subst k
        simpa [V,cn,q,v] using hs.symm
      · simp [V,cn,Function.update_of_ne bk]
    dsimp only [F,Function.comp_apply]
    rw [wE]
  have hG (i:Fin n):ContinuousAt (G i) p₀:=by
    unfold G ContinuousAt
    apply tendsto_finsetSum
    intro j _
    have hw:=ji (x₀:=p₀)
      (fun k => (zy k).continuousAt) hV xg hd ht i j
    have Gv:ContinuousAt (fun p:Fin n -> ℝ => v i (p i)) p₀ :=
      ((hv i).comp (Lx i)).continuousAt
    have fb:ContinuousAt (fun p:Fin n -> ℝ => ⟪v i (p i),V p j⟫_ℝ) p₀ :=
      Gv.inner (zy j).continuousAt
    exact (hw.mul fb).tendsto
  have D5:=lu h rN hG
  apply D5.congr_deriv
  let W:=ak d (V p₀) t
  have fk (i j:Fin n):W i j = W j i:=by
    by_cases hij:i = j
    · subst j; rfl
    · have jg:j ≠ i:=fun eq => hij eq.symm
      simpa [W,ak,hij,jg] using d9 d (V p₀) t i j
  have BG (i j:Fin n) :
      deriv (fun s => ⟪cE U η e s i,cE U η e s j⟫_ℝ) h =
        ⟪q i h,v j h⟫_ℝ + ⟪v i h,q j h⟫_ℝ:=by
    have hi:=gG (hU i) (pA i) h
    have hj:=gG (hU j) (pA j) h
    exact (hi.inner ℝ hj).deriv
  simp_rw [BG]
  rw [Fintype.sum_prod_type]
  change (∑ i,∑ j,W i j * ⟪v i h,q j h⟫_ℝ) =
    ∑ i,∑ j,(W i j / 2) * (⟪q i h,v j h⟫_ℝ + ⟪v i h,q j h⟫_ℝ)
  have BH:(∑ i,∑ j,(W i j/2) * ⟪q i h,v j h⟫_ℝ) =
      ∑ i,∑ j,(W i j/2) * ⟪v i h,q j h⟫_ℝ:=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [fk j i,Jq (v i h) (q j h)]
  simp_rw [mul_add,Finset.sum_add_distrib]
  rw [BH,<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring
end
end ag
namespace ag
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology
private theorem qZ
    {T:Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    [MeasurableSpace T] [BorelSpace T]
    (μ:Measure T) [IsAddHaarMeasure μ] (L:T →ₗ[ℝ] ℝ) (hL:Function.Surjective L)
    {A B:ℝ} (hA:0 <= A) (hB:0 <= B) :
    ∃ C:ℝ≥0∞,C < ⊤ ∧ ∀ R:ℝ,1 <= R ->
      μ {y | ‖y‖ <= R + B ∧ |L y| <= A} <=
        C * ENNReal.ofReal (R ^ Module.finrank ℝ (LinearMap.ker L)):=by
  classical
  obtain ⟨a,ha⟩:=hL 1
  let K:=LinearMap.ker L
  let P:T →ₗ[ℝ] T:=LinearMap.id - L.smulRight a
  have hP (y:T):P y = y - L y • a:=rfl
  have CZ (y:T):P y ∈ K:=by
    apply LinearMap.mem_ker.mpr
    rw [hP,map_sub,map_smul,ha,Ju,mul_one,Ks]
  let M':T →ₗ[ℝ] K × ℝ:=(P.codRestrict K CZ).prod L
  have Gw (y:T):M' y = (⟨P y,CZ y⟩,L y):=rfl
  have hM:Function.Bijective M':=by
    constructor
    · intro y z w4
      have D6:L y = L z:=congrArg Prod.snd w4
      have zB:P y = P z:=congrArg (fun p:K × ℝ => ((p.1:K):T)) w4
      simp only [hP,D6] at zB
      exact (sub_left_inj).mp zB
    · rintro ⟨y,r⟩
      refine ⟨(y:T) + r • a,?_⟩
      have hy:L (y:T) = 0:=LinearMap.mem_ker.mp y.property
      have h:L ((y:T) + r • a) = r:=by simp [hy,ha]
      rw [Gw,h]
      congr 1
      apply Subtype.ext
      simp [hP,h]
  let M:=LinearEquiv.ofBijective M' hM
  let ν:Measure (K × ℝ):=(addHaar:Measure K).prod (volume:Measure ℝ)
  haveI:IsAddHaarMeasure (Measure.map M μ) :=
    M.toContinuousLinearEquiv.isAddHaarMeasure_map _
  let c:ℝ≥0∞:=addHaarScalarFactor (Measure.map M μ) ν
  have hc:c < ⊤:=ENNReal.coe_lt_top
  have sA:Measure.map M μ = c • ν :=
    isAddLeftInvariant_eq_smul _ _
  let b:ℝ:=1 + B + A * ‖a‖
  have hb:0 <= b:=by dsimp [b]; positivity
  let m:=Module.finrank ℝ K
  let C:ℝ≥0∞:=c * ENNReal.ofReal (b ^ m) *
    (addHaar:Measure K) (closedBall 0 1) * (volume:Measure ℝ) (closedBall 0 A)
  have hC:C < ⊤:=ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hc ENNReal.ofReal_lt_top) measure_closedBall_lt_top)
    measure_closedBall_lt_top
  refine ⟨C,hC,?_⟩
  intro R hR
  have Gx:0 <= R:=J9.trans hR
  let G:Set (K × ℝ):=closedBall 0 (b * R) ×ˢ closedBall 0 A
  have hG:MeasurableSet G:=KN.prod KN
  have cB:{y:T | ‖y‖ <= R + B ∧ |L y| <= A} ⊆ M ⁻¹' G:=by
    intro y hy
    have bm:‖P y‖ <= b * R:=by
      calc
        _ <= ‖y‖ + ‖L y • a‖:=by rw [hP]; exact KK _ _
        _ <= (R + B) + A * ‖a‖:=by
          rw [Jy,Real.norm_eq_abs]
          exact Kn hy.1 (Jr hy.2 (Jw _))
        _ <= b * R:=by
          have bE:0 <= B + A * ‖a‖:=by positivity
          have hh:=Jn hR bE
          dsimp [b]
          linarith
    refine ⟨mem_closedBall_zero_iff.mpr ?_,mem_closedBall_zero_iff.mpr ?_⟩
    · exact bm
    · rw [Real.norm_eq_abs]
      exact hy.2
  refine (measure_mono cB).trans ?_
  have r6:Continuous M:=M.toContinuousLinearEquiv.continuous
  have D7:=Measure.map_apply (μ:=μ) r6.measurable hG
  rw [<- D7,sA,Measure.smul_apply,Ju]
  unfold ν G
  rw [Measure.prod_prod,addHaar_closedBall' _ _ (Jx hb Gx),
    mul_pow,ENNReal.ofReal_mul (Ke hb _)]
  unfold C
  change c * ((ENNReal.ofReal (b ^ m) * ENNReal.ofReal (R ^ m)) *
    (addHaar:Measure K) (closedBall 0 1) * (volume:Measure ℝ) (closedBall 0 A)) <= _
  apply le_of_eq
  ac_rfl
variable {n d:ℕ}
private theorem oS {v w x:E d}
    (hx:⟪v,x⟫_ℝ = 1) (hL:∃ y:(ℝ ∙ v)ᗮ,⟪w,(y:E d)⟫_ℝ ≠ 0)
    {A:ℝ} (hA:0 <= A) :
    ∃ C:ℝ≥0∞,C < ⊤ ∧ ∀ R:ℝ,1 <= R ->
      al (V:=E d) (d - 1)
        {z | ⟪v,z⟫_ℝ = 1 ∧ ‖z‖ <= R ∧ |⟪w,z⟫_ℝ| <= A} <=
        C * ENNReal.ofReal (R ^ (d - 2)):=by
  classical
  let T:Submodule ℝ (E d):=(ℝ ∙ v)ᗮ
  have hv:v ≠ 0:=by
    intro he; rw [he,Ki] at hx; exact zero_ne_one hx
  have cS:Module.finrank ℝ T = d - 1:=by
    have h:=(ℝ ∙ v:Submodule ℝ (E d)).finrank_add_finrank_orthogonal
    rw [JY hv,Jt,Fintype.card_fin] at h
    change 1 + Module.finrank ℝ T = d at h
    omega
  let L:T →ₗ[ℝ] ℝ:=(innerₗ (E d) w).comp T.subtype
  have w9:Function.Surjective L:=by
    obtain ⟨a,ha⟩:=hL
    have ou:L a ≠ 0:=ha
    intro s
    refine ⟨(s / L a) • a,?_⟩
    rw [map_smul,Ju,JF _ ou]
  have BJ:Module.finrank ℝ (LinearMap.ker L) = d - 2:=by
    have h:=LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr w9,LG,Module.finrank_self,cS] at h
    omega
  obtain ⟨C,hC,qh⟩:=qZ volume L w9
    (A:=A + |⟪w,x⟫_ℝ|) (B:=‖x‖) (by positivity) (Jw _)
  let e:T -> E d:=fun a => (a:E d) + x
  have he:Isometry e:=Isometry.of_dist_eq (by
    intro a b
    change dist ((a:E d) + x) ((b:E d) + x) = dist (a:E d) (b:E d)
    simp)
  refine ⟨C,hC,?_⟩
  intro R hR
  let S:Set T:={y | ‖y‖ <= R + ‖x‖ ∧ |L y| <= A + |⟪w,x⟫_ℝ|}
  have cB:{z:E d | ⟪v,z⟫_ℝ = 1 ∧ ‖z‖ <= R ∧ |⟪w,z⟫_ℝ| <= A} ⊆ e '' S:=by
    intro z hz
    have ht:z - x ∈ T:=by
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      have rE:⟪v,z⟫_ℝ = 1:=hz.1
      rw [Js,rE,hx,Ks]
    refine ⟨⟨z - x,ht⟩,?_,by simp [e]⟩
    have rE:‖z‖ <= R:=hz.2.1
    have vv : |⟪w,z⟫_ℝ| <= A:=hz.2.2
    constructor
    · exact (KK z x).trans (Kn rE le_rfl)
    · change |⟪w,z-x⟫_ℝ| <= A + |⟪w,x⟫_ℝ|
      rw [Js]
      exact (abs_sub _ _).trans (Kn vv le_rfl)
  refine (measure_mono cB).trans ?_
  rw [bT he cS,<- BJ]
  exact qh R hR
private theorem qs {U:Fin n -> E d}
    (hU:ai U) (hinj:Function.Injective U)
    {i j k:Fin n} (hij:i ≠ j) (bk:k ≠ i) (bC:k ≠ j) :
    ∃ y:(ℝ ∙ (U i - U j))ᗮ,⟪U i - U k,(y:E d)⟫_ℝ ≠ 0:=by
  by_contra! h
  let v:=U i - U j
  let w:=U i - U k
  have hw:w ∈ ((ℝ ∙ v)ᗮ)ᗮ:=by
    rw [Submodule.mem_orthogonal']
    exact fun z hz => h ⟨z,hz⟩
  rw [Submodule.orthogonal_orthogonal] at hw
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hw
  have zC:(1 - a) • U i + a • U j = U k:=by
    have h':a • (U i - U j) = U i - U k:=ha
    calc
      _ = U i - a • (U i - U j):=by rw [LL,Kt,LN]; abel
      _ = U k:=by rw [h']; abel
  have bI:⟪U i,U j⟫_ℝ < 1 :=
    (inner_lt_one_iff_real_of_norm_eq_one (hU i) (hU j)).mpr (hinj.ne hij)
  have k2:‖(1 - a) • U i + a • U j‖ ^ 2 = 1:=by rw [zC,hU k]; norm_num
  rw [JI,Jy,Jy,Real.norm_eq_abs,Real.norm_eq_abs,
    hU i,hU j,mul_one,mul_one,sq_abs,sq_abs,Jo,
    Jk] at k2
  have hzero:((1 - a) * a) * (1 - ⟪U i,U j⟫_ℝ) = 0:=by nlinarith only [k2]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (sub_pos.mpr bI).ne') with hh | hh
  · have Gy:a = 1:=by linarith
    exact bC (hinj (by simpa [Gy] using zC.symm))
  · exact bk (hinj (by simpa [hh] using zC.symm))
theorem pC {U:Fin n -> E d}
    (hd:2 <= d) (hU:ai U) (hinj:Function.Injective U)
    {t:ℝ} (ht:0 < t) {i j k:Fin n} (hij:i ≠ j) (bk:k ≠ i) (bC:k ≠ j)
    {A:ℝ} (hA:0 <= A) :
    ao U t i j
      (aP U t i j ∩ {z | |⟪U i - U k,z⟫_ℝ| <= A}) ≠ ⊤:=by
  classical
  let ξ:=aB U t i
  let P:=aM U i j
  let v:=U i - U j
  let w:=U i - U k
  let G:=aP U t i j ∩ {z | |⟪w,z⟫_ℝ| <= A}
  let μ:=ao U t i j
  have hv:v ≠ 0:=sub_ne_zero.mpr (hinj.ne hij)
  let x:E d:=((‖v‖^2)⁻¹) • v
  have hx:⟪v,x⟫_ℝ = 1:=by
    rw [show x = ((‖v‖^2)⁻¹) • v by rfl,Jk,
      Jl,JA (LB _ (norm_ne_zero_iff.mpr hv))]
  have t3:P = {z | ⟪v,z⟫_ℝ = 1}:=by
    ext z
    simp [P,aM,aC,v,JC]
  obtain ⟨C,hC,x6⟩:=oS hx
    (qs hU hinj hij bk bC) hA
  let D:ℝ:=t * ‖v‖
  have hD:0 < D:=mul_pos ht (norm_pos_iff.mpr hv)
  let m:=d - 2
  have cS:d - 1 = m + 1:=by dsimp [m]; omega
  let f:E d -> ℝ≥0∞:=fun z => if 0 < ξ z then
    ENNReal.ofReal (((ξ z) ^ (d - 1))⁻¹ / D) else 0
  let S (q:ℕ):Set (E d):=G ∩ {z | 2 ^ q <= ξ z ∧ ξ z <= 2 ^ (q+1)}
  have hξ:Continuous ξ:=((t⁻¹:ℝ) • innerSL ℝ (U i)).continuous
  have vE:MeasurableSet P:=t3 ▸
    (JX (innerSL ℝ v).continuous Jm).measurableSet
  have hG:MeasurableSet G :=
    (vE.inter ((J3 Jm hξ).measurableSet.inter
      (JG JM hξ).measurableSet)).inter
      (JG (innerSL ℝ w).continuous.abs Jm).measurableSet
  let C':ℝ≥0∞:=C * ENNReal.ofReal ((2:ℝ)^m / D)
  have tX:C' < ⊤:=ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top
  have zD (q:ℕ):μ (S q) <= C' * (2⁻¹:ℝ≥0∞)^q:=by
    have hS:MeasurableSet (S q):=hG.inter
      ((JG Jm hξ).measurableSet.inter
        (JG hξ Jm).measurableSet)
    have C2:S q ⊆ P:=fun z hz => hz.1.1.1
    let R:ℝ:=2 ^ (q+1)
    let r:ℝ:=2 ^ q
    have hr:0 < r:=by positivity
    have hR:1 <= R:=one_le_pow₀ (by norm_num:(1:ℝ) <= 2)
    have Ja:(al (V:=E d) (d - 1)) (S q) <=
        C * ENNReal.ofReal (R ^ m):=by
      apply (measure_mono ?_).trans (x6 R hR)
      intro z hz
      have C4:z ∈ P:=C2 hz
      rw [t3] at C4
      exact ⟨C4,hz.1.1.2.2.trans hz.2.2,hz.1.2⟩
    let b:ℝ:=(r ^ (d-1))⁻¹ / D
    have hb:0 <= b:=by dsimp [b]; positivity
    have hB (z:E d) (hz:z ∈ S q):f z <= ENNReal.ofReal b:=by
      unfold f
      rw [if_pos hz.1.1.2.1]
      exact ENNReal.ofReal_le_ofReal
        (J1
          (LD (pow_pos hr _) (Kw hr.le hz.2.1 _)) hD.le)
    have hμ:μ (S q) <= ENNReal.ofReal b * (al (V:=E d) (d - 1)) (S q):=by
      let ν:=al (V:=E d) (d-1)
      change ((ν.restrict P).withDensity f) (S q) <= _
      rw [withDensity_apply _ hS,Measure.restrict_restrict_of_subset C2]
      calc
        _ <= ∫⁻ _:E d,ENNReal.ofReal b ∂(ν.restrict (S q)):=by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hS] with z hz
          exact hB z hz
        _ = _:=by rw [lintegral_const,Measure.restrict_apply_univ]
    calc
      _ <= ENNReal.ofReal b * (al (V:=E d) (d - 1)) (S q):=hμ
      _ <= ENNReal.ofReal b * (C * ENNReal.ofReal (R^m)) :=
        by gcongr
      _ = C' * (2⁻¹:ℝ≥0∞)^q:=by
        rw [Lb,<- ENNReal.ofReal_mul hb]
        unfold C'
        have he:b * R ^ m = ((2:ℝ)^m / D) * ((2:ℝ)⁻¹)^q:=by
          have xh:R = r * 2:=K_ _ _
          have Gz:r⁻¹ = ((2:ℝ)⁻¹)^q:=by simp [r,inv_pow]
          rw [xh,mul_pow,<- Gz]
          unfold b
          rw [cS,K_]
          field_simp
        rw [he,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity)]
        rw [show ENNReal.ofReal ((2:ℝ)⁻¹) = (2⁻¹:ℝ≥0∞) by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num]
        ac_rfl
  let S₀:=aP U t i j ∩ {z | ξ z <= 1}
  have GB:μ S₀ < ⊤:=(cX ht 1).lt_top
  have tM:G ⊆ S₀ ∪ ⋃ q,S q:=by
    intro z hz
    by_cases vH:ξ z <= 1
    · exact Or.inl ⟨hz.1,vH⟩
    · have hex:∃ p:ℕ,ξ z <= (2:ℝ)^p:=by
        have hh:=(tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ) < 2)).eventually_ge_atTop (ξ z)
        exact hh.exists
      have hs:ξ z <= (2:ℝ) ^ Nat.find hex:=Nat.find_spec hex
      have hp:Nat.find hex ≠ 0:=by
        intro he; rw [he,pow_zero] at hs; exact vH hs
      obtain ⟨q,hq⟩:=Nat.exists_eq_succ_of_ne_zero hp
      have sW:¬ ξ z <= (2:ℝ)^q:=Nat.find_min hex (by omega)
      have hle:ξ z <= (2:ℝ)^(q+1):=by simpa [hq] using hs
      exact Or.inr (mem_iUnion.mpr ⟨q,hz,(KO sW).le,hle⟩)
  have BK:μ (⋃ q,S q) < ⊤:=by
    refine (measure_iUnion_le _).trans_lt ((ENNReal.tsum_le_tsum zD).trans_lt ?_)
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
    exact ENNReal.mul_lt_top tX (by norm_num)
  apply ne_of_lt
  exact (measure_mono tM).trans_lt
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨GB,BK⟩))
theorem iW {U:Fin n -> E d}
    (hd:2 <= d) (hU:ai U) (hinj:Function.Injective U)
    {t:ℝ} (ht:0 < t) {i j:Fin n} (hij:i ≠ j) (θ:ℝ) :
    ao U t i j (aA U t i j θ \ aA U t i j 0) ≠ ⊤ ∧
      ao U t i j (aA U t i j 0 \ aA U t i j θ) ≠ ⊤:=by
  classical
  let K:=aP U t i j
  let I:={k:Fin n // k ≠ i ∧ k ≠ j}
  let ℓ (k:Fin n) (z:E d):=⟪U i - U k,z⟫_ℝ
  let a (k:Fin n):=θ * bt U i j k
  let S (k:I):Set (E d):=K ∩ {z | |ℓ k z| <= |a k|}
  have cb (k:Fin n) (z:E d) :
      aC (innerSL ℝ (U i)) (innerSL ℝ (U k)) z = ℓ k z:=by
    simp [aC,ℓ,JC]
  have dC:ao U t i j (⋃ k:I,S k) ≠ ⊤:=by
    apply ne_of_lt
    refine (measure_iUnion_le _).trans_lt ?_
    rw [tsum_fintype]
    apply ENNReal.sum_lt_top.mpr
    intro k _
    exact (pC hd hU hinj ht hij k.2.1 k.2.2 (J6 (a k))).lt_top
  constructor
  · apply measure_ne_top_of_subset _ dC
    intro z hz
    have hh:=hz.2
    have hK:z ∈ K:=hz.1.1
    change ¬(z ∈ K ∧ ∀ k,k ≠ i -> k ≠ j -> 0 <=
      aC (innerSL ℝ (U i)) (innerSL ℝ (U k)) z + 0 * bt U i j k) at hh
    simp only [hK,true_and,cb,zero_mul,add_zero] at hh
    push_neg at hh
    obtain ⟨k,bk,bC,ky⟩:=hh
    have t9:=hz.1.2 k bk bC
    rw [cb] at t9
    change 0 <= ℓ k z + a k at t9
    refine mem_iUnion.mpr ⟨⟨k,bk,bC⟩,hz.1.1,?_⟩
    change |ℓ k z| <= |a k|
    rw [abs_of_neg ky]
    linarith [KT (a k)]
  · apply measure_ne_top_of_subset _ dC
    intro z hz
    have hh:=hz.2
    have hK:z ∈ K:=hz.1.1
    change ¬(z ∈ K ∧ ∀ k,k ≠ i -> k ≠ j -> 0 <=
      aC (innerSL ℝ (U i)) (innerSL ℝ (U k)) z + θ * bt U i j k) at hh
    simp only [hK,true_and,cb] at hh
    push_neg at hh
    obtain ⟨k,bk,bC,ky⟩:=hh
    have t9:=hz.1.2 k bk bC
    rw [cb,zero_mul,add_zero] at t9
    change ℓ k z + a k < 0 at ky
    refine mem_iUnion.mpr ⟨⟨k,bk,bC⟩,hz.1.1,?_⟩
    change |ℓ k z| <= |a k|
    rw [JW t9]
    linarith [Lq (a k)]
end
end ag
namespace ag
noncomputable section
open Set MeasureTheory
open scoped ENNReal InnerProductSpace RealInnerProductSpace
theorem cH {n d:ℕ} {t:ℝ}
    (hn:3 <= n) (ea:n <= d + 1) (ht:bY n d t):3 <= d:=by
  by_contra! H
  have hd:d = 2:=by omega
  have mX:n = 3:=by omega
  subst d
  subst n
  have hh:=ht.2.2 rfl
  rw [<- gO] at hh
  exact (Kr ht.2.1.le) hh
theorem jJ {n d:ℕ} {U:Fin n -> E d} {t:ℝ}
    (hU:ai U) (hinj:Function.Injective U)
    {i j:Fin n} (h:a8 (ak d U t) i j) :
    -1 < ⟪U i,U j⟫_ℝ ∧ ⟪U i,U j⟫_ℝ < 1:=by
  have r7:=dh U hU hinj h.1
  have pc:=JK (U i) (U j)
  rw [hU i,hU j,one_mul] at pc
  have i4:0 < ax d U t i j:=by simpa [ak,h.1] using h.2
  have hl : -1 <= ⟪U i,U j⟫_ℝ:=(abs_le.mp pc).1
  have dg:⟪U i,U j⟫_ℝ ≠ -1:=by
    intro he
    simp [ax,he] at i4
  exact ⟨JQ hl dg.symm,r7⟩
def dF:Prop :=
  ∀ {n d:ℕ} (U:Fin n -> E d) {t:ℝ},3 <= d -> 0 < t -> t < 1 ->
    ai U -> Function.Injective U ->
      du U t ((aS d univ).toReal) (ak d U t)
theorem iD (H:dF)
    {n d:ℕ} {U:Fin n -> E d} {t:ℝ} (hd:3 <= d) (ht:0 < t) (gf:t < 1)
    (hU:ai U) (hinj:Function.Injective U):eD U t:=by
  refine ⟨H U hd ht gf hU hinj,?_,?_⟩
  · intro e he _
    exact gy hU hinj hd ht e he
      (fun V hV BL => H V hd ht gf hV BL)
  · intro e he _ η i j
    exact lP hU hinj hd ht e he η i j
theorem i_ (H:dF)
    {n d:ℕ} {U:Fin n -> E d} {t:ℝ} (hd:3 <= d) (ht:0 < t) (gf:t < 1)
    (cR:cO U t) (hinj:Function.Injective U) :
    ∀ i,∑ j,ak d U t i j • U j = 0:=by
  apply gF cR ENNReal.toReal_nonneg (H U hd ht gf cR.1 hinj)
  intro i
  simp only [ak,if_true]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [if_neg (Finset.mem_erase.mp hj).1.symm]
theorem d3
    (H:dF)
    (x7:∀ {n d:ℕ} {U:Fin n -> E d} {t:ℝ},3 <= n -> n <= d + 1 ->
      bY n d t -> cO U t -> Function.Injective U ->
      ∀ i j,a8 (ak d U t) i j ->
        bL U t i j (ak d U t i j))
    (pn:∀ {n d:ℕ} {U:Fin n -> E d} {t:ℝ},3 <= n -> n <= d + 1 ->
      bY n d t -> cO U t -> Function.Injective U ->
      ∀ i j,a8 (ak d U t) i j -> cN U t i j)
    (kQ:∀ {n d:ℕ} {U:Fin n -> E d} {t:ℝ},3 <= n -> n <= d + 1 ->
      bY n d t -> cO U t -> Function.Injective U ->
      ∀ i j,a8 (ak d U t) i j -> dN U t i j) :
    cL:=by
  apply jG
  · intro n d U t hn ea ht hm hi
    exact iD H (cH hn ea ht)
      ht.1 (ht.2.1.trans (f3 hn)) hm.1 hi
  · intro n d U t hn ea ht hm hi i j hij
    have hd:=cH hn ea ht
    exact ⟨fun θ _ => iW (by omega:2 <= d) hm.1 hi ht.1 hij.1 θ,
      x7 hn ea ht hm hi i j hij,pn hn ea ht hm hi i j hij,
      kQ hn ea ht hm hi i j hij⟩
end
end ag
namespace ag
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal Interval
theorem n3 {X:Type*} [MeasurableSpace X] {μ:Measure X}
    {A B:Set X} {ξ:X -> ℝ} (hA:MeasurableSet A) (hB:MeasurableSet B)
    (hξ:Measurable ξ) (o9:μ (A \ B) ≠ ⊤) (zE:μ (B \ A) ≠ ⊤)
    (tq:∀ H:ℝ,μ (A ∩ {x | ξ x <= H}) ≠ ⊤)
    (tu:∀ H:ℝ,μ (B ∩ {x | ξ x <= H}) ≠ ⊤) :
    Tendsto (fun H:ℝ => μ.real (A ∩ {x | ξ x <= H}) - μ.real (B ∩ {x | ξ x <= H}))
      atTop (𝓝 (ay μ B A)):=by
  let S (H:ℝ):={x | ξ x <= H}
  have kT (C:Set X) (hf:μ C ≠ ⊤) :
      Tendsto (fun H:ℝ => μ.real (C ∩ S H)) atTop (𝓝 (μ.real C)):=by
    have hmono:Monotone (fun H:ℝ => C ∩ S H) :=
      fun _ _ hx _ hy => ⟨hy.1,hy.2.trans hx⟩
    have zF:(⋃ H:ℝ,C ∩ S H) = C:=by
      ext x
      simp only [mem_iUnion,mem_inter_iff,S,mem_setOf_eq]
      exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨ξ x,h,le_rfl⟩⟩
    have hL:=tendsto_measure_iUnion_atTop (μ:=μ) hmono
    rw [zF] at hL
    exact (ENNReal.continuousAt_toReal hf).tendsto.comp hL
  have h:=(kT (A \ B) o9).sub (kT (B \ A) zE)
  unfold ay
  convert h using 1
  funext H
  have C5:MeasurableSet (S H):=Kq hξ JE
  have h1:=measureReal_diff_add_inter (μ:=μ) (s:=A ∩ S H) (hB.inter C5) (tq H)
  have h2:=measureReal_diff_add_inter (μ:=μ) (s:=B ∩ S H) (hA.inter C5) (tu H)
  have ha:(A ∩ S H) \ (B ∩ S H) = (A \ B) ∩ S H:=by
    ext z; simp; tauto
  have hb:(B ∩ S H) \ (A ∩ S H) = (B \ A) ∩ S H:=by
    ext z; simp; tauto
  rw [ha] at h1
  rw [hb,inter_comm (B ∩ S H) (A ∩ S H)] at h2
  linarith
private theorem eT
    {f:ℝ -> ℝ} {w v:ℝ} (hv:1 <= v)
    (hL:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 w))
    (hi:∀ a b:ℝ,0 < a -> 0 < b -> IntervalIntegrable (fun s => f s * s⁻¹) volume a b) :
    Tendsto (fun H:ℝ => ∫ s in (v * H)⁻¹..H⁻¹,f s * s⁻¹) atTop (𝓝 (w * Real.log v)):=by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let e:=ε / (1 + Real.log v)
  have wB:0 <= Real.log v:=Real.log_nonneg hv
  have he:0 < e:=div_pos hε (by linarith)
  have vN:e * Real.log v < ε:=by
    have hh:e * (1 + Real.log v) = ε:=JF _ (by linarith)
    linarith
  have GC:=Metric.tendsto_nhds.mp hL e he
  obtain ⟨δ,hδ,xe⟩:=Metric.mem_nhdsWithin_iff.mp GC
  filter_upwards [eventually_gt_atTop δ⁻¹] with H hH
  have hP:0 < H:=(inv_pos.mpr hδ).trans hH
  let a:=(v * H)⁻¹
  let b:=H⁻¹
  have vO:0 < a:=inv_pos.mpr (mul_pos (by linarith) hP)
  have zG:0 < b:=inv_pos.mpr hP
  have hab:a <= b:=LD hP (by nlinarith only [Jx (sub_nonneg.mpr hv) hP.le])
  have GD:b < δ:=by
    have h:=inv_strictAnti₀ (inv_pos.mpr hδ) hH
    simpa [b] using h
  have D8:b / a = v:=by
    dsimp [b,a]
    field_simp [hP.ne',(show v ≠ 0 by linarith)]
  have xi:(∫ s in a..b,s⁻¹) = Real.log v:=by
    rw [integral_inv_of_pos vO zG,D8]
  have uJ:IntervalIntegrable (fun s:ℝ => s⁻¹) volume a b:=by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_inv₀.mono
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact (vO.trans_le hx.1).ne'
  have hbound (s:ℝ) (hs:s ∈ Icc a b) : |f s * s⁻¹ - w * s⁻¹| <= e * s⁻¹:=by
    have xj:=vO.trans_le hs.1
    have hl : |f s - w| < e:=by
      have h:=xe ⟨(by simpa [Metric.mem_ball,Real.dist_eq,JL xj] using hs.2.trans_lt GD),
        xj⟩
      simpa only [mem_setOf_eq,Real.dist_eq] using h
    rw [<- sub_mul,abs_mul,JL (inv_pos.mpr xj)]
    exact Jr hl.le (inv_nonneg.mpr xj.le)
  have hf:IntervalIntegrable (fun s => f s * s⁻¹ - w * s⁻¹) volume a b :=
    (hi a b vO zG).sub (uJ.const_mul w)
  change dist (∫ s in a..b,f s * s⁻¹) (w * Real.log v) < ε
  rw [Real.dist_eq,<- xi,<- KL,
    <- intervalIntegral.integral_sub (hi a b vO zG) (uJ.const_mul w)]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans_lt ?_
  have hB:=intervalIntegral.integral_mono_on hab hf.abs (uJ.const_mul e) hbound
  rw [KL,xi] at hB
  exact hB.trans_lt vN
theorem nG {f:ℝ -> ℝ} {w v:ℝ} (hv:0 < v)
    (hL:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 w))
    (hi:∀ a b:ℝ,0 < a -> 0 < b -> IntervalIntegrable (fun s => f s * s⁻¹) volume a b) :
    Tendsto (fun H:ℝ => ∫ s in (v * H)⁻¹..H⁻¹,f s * s⁻¹) atTop (𝓝 (w * Real.log v)):=by
  by_cases h:1 <= v
  · exact eT h hL hi
  have h':1 <= v⁻¹:=(one_le_inv₀ hv).mpr (le_of_not_ge h)
  have h:=(eT h' hL hi).comp
    ((tendsto_const_mul_atTop_of_pos hv).2 tendsto_id)
  have hn:=h.neg
  suffices hh:(fun H:ℝ => -(∫ s in (v⁻¹ * (v * H))⁻¹..(v * H)⁻¹,f s * s⁻¹)) =
      (fun H:ℝ => ∫ s in (v * H)⁻¹..H⁻¹,f s * s⁻¹) by
    simpa only [Function.comp_apply,id_eq,Real.log_inv,mul_neg,neg_neg,hh] using hn
  funext H
  rw [<- Kd,JA hv.ne',one_mul,KY,neg_neg]
def kc {n d:ℕ} (U:Fin n -> E d) (t:ℝ) (i j:Fin n)
    (profile:ℝ -> ℝ):Prop :=
  ∀ H K:ℝ,0 < H -> 0 < K ->
    bJ U t i j (aA U t i j 0) K -
      bJ U t i j (aA U t i j 0) H =
      ∫ s in K⁻¹..H⁻¹,profile s * s⁻¹
theorem m6 {n d:ℕ} {U:Fin n -> E d} {t:ℝ}
    {i j k:Fin n} {w:ℝ} {profile:ℝ -> ℝ} (ht:0 < t)
    (bk:k ≠ i) (bC:k ≠ j)
    (iE:kc U t i j profile)
    (wF:Tendsto profile (𝓝[>] (0:ℝ)) (𝓝 w))
    (hi:∀ a b:ℝ,0 < a -> 0 < b ->
      IntervalIntegrable (fun s => profile s * s⁻¹) volume a b) :
    bL U t i j w:=by
  intro A hA tZ o9 zE v hv
  let B:=aA U t i j 0
  let ξ:=aB U t i
  let μ:=ao U t i j
  have hB:MeasurableSet B:=by
    change MeasurableSet (aA U t i j 0)
    rw [<- bF U t bk bC 0]
    exact (cP ..).measurableSet
  have hξ:Measurable ξ:=(((t⁻¹:ℝ) • innerSL ℝ (U i)).continuous).measurable
  have h₁:=n3 (μ:=μ) hA hB hξ o9 zE
    (fun H => measure_ne_top_of_subset (inter_subset_inter_left _ tZ) (cX ht H))
    (fun H => measure_ne_top_of_subset (inter_subset_inter_left _ (show B ⊆ aP U t i j from
      fun _ hx => hx.1)) (cX ht H))
  have yk:Tendsto (fun H:ℝ => bJ U t i j A (v * H) -
      bJ U t i j B (v * H)) atTop (𝓝 (ay μ B A)) :=
    h₁.comp ((tendsto_const_mul_atTop_of_pos hv).2 tendsto_id)
  have h₂:Tendsto (fun H:ℝ => bJ U t i j B (v * H) -
      bJ U t i j B H) atTop (𝓝 (w * Real.log v)) :=
    (nG hv wF hi).congr' (by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
      exact (iE H (v * H) hH (mul_pos hv hH)).symm)
  refine (yk.add h₂).congr' ?_
  exact Eventually.of_forall fun _ => by ring
end
end ag
namespace ag
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal InnerProductSpace RealInnerProductSpace Interval
variable {n d:ℕ}
def da (U:Fin n -> E d) (t:ℝ) (i j:Fin n) (s:ℝ):Set (E d) :=
  {x | x ∈ facet U t i ∧ ‖x‖ <= 1 ∧ aj U t j x = s}
def bG (U:Fin n -> E d) (t:ℝ) (i j:Fin n) (s:ℝ):ℝ :=
  (al (V:=E d) (d - 2)).real (da U t i j s) /
    Real.sqrt (1 - ⟪U i,U j⟫_ℝ ^ 2)
private theorem kd (U:Fin n -> E d) (t:ℝ) (i:Fin n) :
    IsClosed (facet U t i):=by
  have hP:IsClosed (bU U t):=by
    have hE:bU U t = ⋂ k,{x | ⟪U k,x⟫_ℝ <= t}:=by
      ext x
      simp [bb]
    rw [hE]
    exact KZ (fun _ => JG (innerSL ℝ _).continuous Jm)
  exact hP.inter (JX (Jm.sub (innerSL ℝ _).continuous) Jm)
private theorem ib (U:Fin n -> E d) (t:ℝ) (j:Fin n) :
    Continuous (aj U t j) :=
  Jm.sub (innerSL ℝ _).continuous
theorem ke (U:Fin n -> E d) (t:ℝ) (i j:Fin n) (s:ℝ) :
    IsClosed (da U t i j s) :=
  (kd U t i).inter
    ((JG JM Jm).inter
      (JX (ib U t j) Jm))
def bK (U:Fin n -> E d) (t:ℝ) (i j:Fin n) (s:ℝ):E d :=
  let c:=⟪U i,U j⟫_ℝ
  cw (U i) (U j) t + (s / (1 - c^2)) • (c • U i - U j)
theorem g3 (U:Fin n -> E d) (t:ℝ) (i j:Fin n) :
    bK U t i j 0 = cw (U i) (U j) t:=by
  simp [bK]
private theorem ic (U:Fin n -> E d) (t:ℝ) (i j:Fin n) :
    Continuous (bK U t i j):=by
  unfold bK
  fun_prop
private theorem nS {c:ℝ} (hL : -1 < c) (hR:c < 1):0 < 1 - c^2:=by
  have h:=mul_pos (sub_pos.mpr hR) (show 0 < 1 + c by linarith)
  nlinarith only [h]
theorem la {U:Fin n -> E d} (hU:ai U)
    {t:ℝ} {i j:Fin n} (hL : -1 < ⟪U i,U j⟫_ℝ) (hR:⟪U i,U j⟫_ℝ < 1) (s:ℝ) :
    ⟪U i,bK U t i j s⟫_ℝ = t ∧
      ⟪U j,bK U t i j s⟫_ℝ = t - s:=by
  let c:=⟪U i,U j⟫_ℝ
  have h:0 < 1 - c^2:=nS hL hR
  have hx:=eE (t:=t) (hU i) (hU j) hL
  have hi:⟪U i,c • U i - U j⟫_ℝ = 0:=by
    simp [Js,Jk,Jl,hU i,c]
  have hj:⟪U j,c • U i - U j⟫_ℝ = -(1 - c^2):=by
    rw [Js,Jk,Jl,hU j,
      Jq (U i) (U j)]
    change c*c - 1^2 = _
    ring
  constructor
  · simp [bK,Jp,hx.1,Jk,<- show c = ⟪U i,U j⟫_ℝ by rfl,hi]
  · change ⟪U j,cw (U i) (U j) t + (s / (1-c^2)) • (c • U i - U j)⟫_ℝ = _
    rw [Jp,hx.2,Jk,hj,mul_neg,
      JF _ h.ne',LJ]
private theorem p5 {U:Fin n -> E d}
    {t:ℝ} {i j:Fin n} (s:ℝ) {z:E d}
    (hz:z ∈ ah (U i) (U j)) :
    ⟪z,bK U t i j s⟫_ℝ = 0:=by
  obtain ⟨hi,hj⟩:=aH.mp hz
  rw [bK,Jp,jI hz,Jk,
    Js,Jk]
  rw [Jq (U i) z,Jq (U j) z]
  simp [hi,hj]
def bh (U:Fin n -> E d) (t:ℝ) (i j:Fin n) (s:ℝ)
    (z:ah (U i) (U j)):E d :=
  (z:E d) + bK U t i j s
theorem eJ (U:Fin n -> E d) (t:ℝ)
    (i j:Fin n) (s:ℝ):Isometry (bh U t i j s):=by
  apply Isometry.of_dist_eq
  intro z w
  change dist ((z:E d) + _) ((w:E d) + _) = dist (z:E d) (w:E d)
  simp
theorem lR {U:Fin n -> E d} (hU:ai U)
    {t:ℝ} {i j:Fin n} (hL : -1 < ⟪U i,U j⟫_ℝ) (hR:⟪U i,U j⟫_ℝ < 1) (s:ℝ) :
    bh U t i j s '' (bh U t i j s ⁻¹' da U t i j s) =
      da U t i j s:=by
  refine Kh (image_preimage_subset _ _) ?_
  intro x hx
  have hi:=(dv.mp hx.1).2
  have hj:⟪U j,x⟫_ℝ = t - s:=by
    have h:aj U t j x = s:=hx.2.2
    unfold aj at h
    linarith
  have vK:=la hU (t:=t) hL hR s
  have hT:x - bK U t i j s ∈ ah (U i) (U j):=by
    simp only [aH,Js,hi,hj,vK.1,vK.2,Ks,and_self]
  refine ⟨⟨_,hT⟩,?_,?_⟩
  · simpa [bh] using hx
  · simp [bh]
private theorem jk (U:Fin n -> E d) (t:ℝ) (i j:Fin n) (s:ℝ) :
    (bh U t i j s ⁻¹' da U t i j s) ⊆ closedBall 0 1:=by
  intro z hz
  have bm:‖bh U t i j s z‖ <= 1:=hz.2.1
  have mV:=p5 (t:=t) s z.property
  have he:=JI (z:E d) (bK U t i j s)
  change ‖bh U t i j s z‖^2 =
    ‖(z:E d)‖^2 + 2 * ⟪(z:E d),bK U t i j s⟫_ℝ +
      ‖bK U t i j s‖^2 at he
  rw [mV] at he
  apply mem_closedBall_zero_iff.mpr
  change ‖(z:E d)‖ <= 1
  nlinarith [Jw (bh U t i j s z),
    Ko ‖bK U t i j s‖,Jw (z:E d)]
theorem dZ {U:Fin n -> E d} (hU:ai U)
    {t:ℝ} {i j:Fin n} (hL : -1 < ⟪U i,U j⟫_ℝ) (hR:⟪U i,U j⟫_ℝ < 1) (s:ℝ) :
    (al (V:=E d) (d - 2)) (da U t i j s) =
      volume (bh U t i j s ⁻¹' da U t i j s):=by
  have hm:Module.finrank ℝ (ah (U i) (U j)) = d - 2:=by
    simpa [Jt] using bn (hU i) (hU j) hL hR
  conv_lhs => rw [<- lR hU hL hR s]
  rw [bT (eJ U t i j s) hm]
theorem g4 {U:Fin n -> E d} (hU:ai U)
    {t:ℝ} {i j:Fin n} (hL : -1 < ⟪U i,U j⟫_ℝ) (hR:⟪U i,U j⟫_ℝ < 1) :
    Measurable (bG U t i j):=by
  let T:=ah (U i) (U j)
  let E':ℝ × T -> E d:=fun p => bh U t i j p.1 p.2
  have hE:Continuous E':=(Kp.comp Lm).add
    ((ic U t i j).comp KW)
  let A:Set (ℝ × T):={p | E' p ∈ facet U t i ∧ ‖E' p‖ <= 1 ∧ aj U t j (E' p) = p.1}
  have hA:MeasurableSet A :=
    ((kd U t i).preimage hE).measurableSet.inter
      ((JG hE.norm Jm).measurableSet.inter
        (JX ((ib U t j).comp hE) KW).measurableSet)
  have hm:=measurable_measure_prodMk_left (ν:=(volume:Measure T)) hA
  unfold bG
  simp_rw [measureReal_def,dZ hU hL hR]
  exact hm.ennreal_toReal.div_const _
theorem n4 {U:Fin n -> E d} (hU:ai U)
    {t:ℝ} {i j:Fin n} (hL : -1 < ⟪U i,U j⟫_ℝ) (hR:⟪U i,U j⟫_ℝ < 1) :
    ∃ M:ℝ,0 <= M ∧ ∀ s:ℝ,0 <= bG U t i j s ∧ bG U t i j s <= M:=by
  let T:=ah (U i) (U j)
  let K:=closedBall (0:T) 1
  have hK:(volume:Measure T) K ≠ ⊤:=measure_closedBall_lt_top.ne
  let a:=Real.sqrt (1 - ⟪U i,U j⟫_ℝ ^ 2)
  refine ⟨(volume:Measure T).real K / a,by positivity,fun s => ⟨by unfold bG; positivity,?_⟩⟩
  unfold bG
  have ha:0 < a:=Real.sqrt_pos.mpr (nS hL hR)
  have h:=measure_mono (μ:=(volume:Measure T)) (jk U t i j s)
  simp only [measureReal_def,dZ hU hL hR]
  exact J1 (ENNReal.toReal_mono hK h) ha.le
theorem jL {U:Fin n -> E d} (hU:ai U)
    {t:ℝ} {i j:Fin n} (hL : -1 < ⟪U i,U j⟫_ℝ) (hR:⟪U i,U j⟫_ℝ < 1)
    {a b:ℝ} (ha:0 < a) (hb:0 < b) :
    IntervalIntegrable (fun s => bG U t i j s * s⁻¹) volume a b:=by
  obtain ⟨M,hM,h⟩:=n4 hU (t:=t) hL hR
  have hf:Measurable (fun s => bG U t i j s * s⁻¹) :=
    (g4 hU hL hR).mul measurable_inv
  have cR:0 < min a b:=lt_min ha hb
  apply intervalIntegrable_iff.mpr
  have hK:(volume:Measure ℝ) (uIcc a b) < ⊤:=isCompact_uIcc.measure_lt_top
  have dC:(volume:Measure ℝ) (Ι a b) < ⊤:=(measure_mono uIoc_subset_uIcc).trans_lt hK
  refine IntegrableOn.of_bound dC hf.aestronglyMeasurable (M * (min a b)⁻¹) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_uIoc] with s hs
  have xk:min a b <= s:=hs.1.le
  have hp:=cR.trans_le xk
  rw [Real.norm_eq_abs,JW (Jx (h s).1 (inv_nonneg.mpr hp.le))]
  exact mul_le_mul (h s).2 (LD cR xk) (inv_nonneg.mpr hp.le) hM
private theorem eN {f:ℝ -> ℝ} {a:ℝ}
    (hc:ContinuousAt f 0) (h:f 0 ≠ a) :
    ∀ᶠ s in 𝓝 (0:ℝ),(f s <= a ↔ f 0 <= a):=by
  rcases Ky h with h | h
  · exact (hc.eventually_lt Jv h).mono
      (fun _ hs => Ld hs.le h.le)
  · exact (Jv.eventually_lt hc h).mono
      (fun _ hs => K2 (KM hs) (KM h))
theorem pD {U:Fin n -> E d} (hd:3 <= d) (hU:ai U)
    (hinj:Function.Injective U) {t:ℝ} (ht:0 < t)
    {i j:Fin n} (hij:i ≠ j) (hL : -1 < ⟪U i,U j⟫_ℝ) (hR:⟪U i,U j⟫_ℝ < 1) :
    bG U t i j 0 = ak d U t i j:=by
  let T:=ah (U i) (U j)
  let e:=bh U t i j 0
  let B:=da U t i j 0
  let A:=di U t i j ∩ ball 0 1
  have hm:Module.finrank ℝ T = d - 2:=by
    simpa [Jt] using bn (hU i) (hU j) hL hR
  have cB:A ⊆ B:=by
    intro x hx
    obtain ⟨hP,hi,hj⟩:=bD.mp hx.1
    exact ⟨dv.mpr ⟨hP,hi⟩,(Lr.mp hx.2).le,
      by simp [aj,hj]⟩
  have he:e '' (e ⁻¹' A) = A:=by
    apply Kh (image_preimage_subset _ _)
    intro x hx
    have hB:x ∈ e '' (e ⁻¹' B):=by
      rw [lR hU hL hR]
      exact cB hx
    obtain ⟨z,_,hz⟩:=hB
    exact ⟨z,by change e z ∈ A; rwa [hz],hz⟩
  have iU:(e ⁻¹' B) =ᵐ[(volume:Measure T)] (e ⁻¹' A):=by
    filter_upwards [fR hU hinj hd ht hL hR (volume:Measure T)] with z hz
    have hn:‖e z‖ ≠ 1:=by simpa [e,bh,g3] using hz.1
    change (e z ∈ B) = (e z ∈ A)
    apply propext
    refine ⟨fun h => ?_,fun h => cB h⟩
    have hi:=dv.mp h.1
    have hj:⟪U j,e z⟫_ℝ = t:=by
      have hh:aj U t j (e z) = 0:=h.2.2
      unfold aj at hh
      linarith
    exact ⟨bD.mpr ⟨hi.1,hi.2,hj⟩,Lr.mpr (JQ h.2.1 hn)⟩
  have lF:(al (V:=E d) (d-2)) B =
      (al (V:=E d) (d-2)) A:=by
    rw [dZ hU hL hR]
    conv_rhs => rw [<- he]
    rw [bT (eJ U t i j 0) hm]
    exact measure_congr iU
  unfold bG
  rw [measureReal_def,lF,ak,if_neg hij,ax,if_neg hL.ne']
theorem n5 {U:Fin n -> E d} (hd:3 <= d) (hU:ai U)
    (hinj:Function.Injective U) {t:ℝ} (ht:0 < t)
    {i j:Fin n} (hij:i ≠ j) (hL : -1 < ⟪U i,U j⟫_ℝ) (hR:⟪U i,U j⟫_ℝ < 1) :
    Tendsto (bG U t i j) (𝓝[>] (0:ℝ)) (𝓝 (ak d U t i j)):=by
  let T:=ah (U i) (U j)
  let e:=bh U t i j
  let B (s:ℝ):=e s ⁻¹' da U t i j s
  let μ:Measure T:=volume
  let K:=closedBall (0:T) 1
  have hK:μ K ≠ ⊤:=measure_closedBall_lt_top.ne
  have hB (s:ℝ):MeasurableSet (B s) :=
    (eJ U t i j s).continuous.measurable
      (ke U t i j s).measurableSet
  have cB (s:ℝ):B s ⊆ K:=jk U t i j s
  have hE (z:T):Continuous (fun s => e s z) :=
    Jm.add (ic U t i j)
  have dB {s:ℝ} (hs:0 <= s) (z:T) :
      z ∈ B s ↔ ‖e s z‖ <= 1 ∧
        ∀ k:Fin n,k ≠ i -> k ≠ j -> ⟪U k,e s z⟫_ℝ <= t:=by
    have ⟨GF,GG⟩:=la hU (t:=t) hL hR s
    have ⟨GH,GI⟩:=aH.mp z.property
    have hi:⟪U i,e s z⟫_ℝ = t:=by
      change ⟪U i,(z:E d) + bK U t i j s⟫_ℝ = t
      rw [Jp,GH,Kk,GF]
    have hj:⟪U j,e s z⟫_ℝ = t-s:=by
      change ⟪U j,(z:E d) + bK U t i j s⟫_ℝ = t-s
      rw [Jp,GI,Kk,GG]
    have GJ:aj U t j (e s z) = s:=by unfold aj; rw [hj]; ring
    constructor
    · intro hz
      refine ⟨hz.2.1,fun k _ _ => ?_⟩
      exact bb.mp (dv.mp hz.1).1 k
    · rintro ⟨cK,cb⟩
      refine ⟨dv.mpr ⟨bb.mpr ?_,hi⟩,cK,GJ⟩
      intro k
      by_cases bk:k = i
      · subst k; exact hi.le
      by_cases bC:k = j
      · subst k; rw [hj]; linarith
      exact cb k bk bC
  have BM:Tendsto (fun s => μ (B s)) (𝓝[>] (0:ℝ)) (𝓝 (μ (B 0))):=by
    apply tendsto_measure_of_ae_tendsto_indicator _ (hB _) hB KN hK
      (Eventually.of_forall cB)
    filter_upwards [fR hU hinj hd ht hL hR μ] with z hz
    obtain ⟨hn,hw⟩:=hz
    have mX:‖e 0 z‖ ≠ 1:=by
      simpa [e,bh,g3] using hn
    have ox (k:Fin n) (bk:k ≠ i) (bC:k ≠ j):⟪U k,e 0 z⟫_ℝ ≠ t:=by
      simpa [e,bh,g3] using hw k bk bC
    have hN:=eN (hE z).norm.continuousAt mX
    have hW:∀ k:Fin n,∀ᶠ s:ℝ in 𝓝 0,k ≠ i -> k ≠ j ->
        (⟪U k,e s z⟫_ℝ <= t ↔ ⟪U k,e 0 z⟫_ℝ <= t):=by
      intro k
      by_cases hk:k ≠ i ∧ k ≠ j
      · exact (eN (Jm.inner (hE z)).continuousAt
          (ox k hk.1 hk.2)).mono (fun _ h _ _ => h)
      · exact Eventually.of_forall (fun _ bk bC => (hk ⟨bk,bC⟩).elim)
    have GK:=hN.filter_mono (Jz (s:=Ioi (0:ℝ)))
    have GN:=(Filter.eventually_all.mpr hW).filter_mono (Jz (s:=Ioi (0:ℝ)))
    have hs:∀ᶠ s in 𝓝[>] (0:ℝ),s ∈ Ioi (0:ℝ):=eventually_mem_nhdsWithin
    filter_upwards [hs,GK,GN] with s hs hN hW
    rw [dB hs.le,dB le_rfl]
    exact and_congr hN (KR fun k =>
      KE fun bk => KE fun bC => hW k bk bC)
  have dC:μ (B 0) ≠ ⊤:=measure_ne_top_of_subset (cB 0) hK
  have hh:=(ENNReal.continuousAt_toReal dC).tendsto.comp BM
  have k3:=hh.div_const (Real.sqrt (1 - ⟪U i,U j⟫_ℝ ^ 2))
  rw [<- pD hd hU hinj ht hij hL hR]
  unfold bG
  simp_rw [measureReal_def,dZ hU hL hR]
  exact k3
end
end ag
namespace ag
noncomputable section
open Set MeasureTheory
open scoped ENNReal InnerProductSpace RealInnerProductSpace
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
abbrev NormalSpace (e:V):Submodule ℝ V:=(ℝ ∙ e)ᗮ
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem ct {e x:V}:x ∈ NormalSpace e ↔ ⟪e,x⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right
def bA (e:V) (y:NormalSpace e × ℝ):V:=(y.1:V) + y.2 • e
def dk {e:V} (he:‖e‖ = 1):(NormalSpace e × ℝ) ≃ₗ[ℝ] V where
  toFun:=bA e
  invFun x:=(⟨x - ⟪e,x⟫_ℝ • e,by
    have tE:⟪e,e⟫_ℝ = 1:=by simp [Jl,he]
    rw [ct,Js,Jk,tE,mul_one,Ks]⟩,
    ⟪e,x⟫_ℝ)
  left_inv X:=by
    have tE:⟪e,e⟫_ℝ = 1:=by simp [Jl,he]
    have h1:⟪e,bA e X⟫_ℝ = X.2:=by
      simp [bA,Jp,Jk,tE,he,
        ct.mp X.1.property]
    apply Prod.ext
    · apply Subtype.ext
      change bA e X - ⟪e,bA e X⟫_ℝ • e = (X.1:V)
      rw [h1]
      simp [bA]
    · exact h1
  right_inv x:=by change x - ⟪e,x⟫_ℝ • e + ⟪e,x⟫_ℝ • e = x; abel
  map_add' X Y:=by
    simp only [bA,Prod.fst_add,Prod.snd_add,Submodule.coe_add,Lj]
    abel
  map_smul' c X:=by
    simp only [bA,Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,K9,
      JH,Ju,RingHom.id_apply]
private def tf:OrthonormalBasis Unit ℝ ℝ :=
  (Module.Basis.singleton Unit ℝ).toOrthonormalBasis (by
    classical
    simp [orthonormal_iff_ite])
theorem eK {e:V} (he:‖e‖ = 1) :
    MeasurePreserving (bA e)
      ((volume:Measure (NormalSpace e)).prod (volume:Measure ℝ))
      (volume:Measure V):=by
  let T:=NormalSpace e
  let b:=stdOrthonormalBasis ℝ T
  let c:=tf
  let L:=(dk he).toContinuousLinearEquiv
  let B:=b.toBasis.prod c.toBasis
  have ho:Orthonormal ℝ (B.map L.toLinearEquiv):=by
    classical
    rw [orthonormal_iff_ite]
    have hb:=(orthonormal_iff_ite.mp b.orthonormal)
    have hc:=(orthonormal_iff_ite.mp c.orthonormal)
    have tE:⟪e,e⟫_ℝ = 1:=by simp [Jl,he]
    have hm (i):(B.map L.toLinearEquiv) (Sum.inl i) = (b i:V):=by
      simp [B,L,dk,Module.Basis.prod_apply]
      change bA e _ = _
      simp [bA]
    have hn (j):(B.map L.toLinearEquiv) (Sum.inr j) = c j • e:=by
      simp [B,L,dk,Module.Basis.prod_apply]
      change bA e _ = _
      simp [bA]
    rintro (i | i) (j | j)
    · simp only [hm,Sum.inl.injEq]
      exact hb i j
    · simp only [hm,hn,Jk,Sum.inl_ne_inr,LP]
      have h:⟪(b i:V),e⟫_ℝ = 0:=by
        rw [show ⟪(b i:V),e⟫_ℝ = ⟪e,(b i:V)⟫_ℝ from Jq _ _]
        exact ct.mp (b i).property
      rw [h,mul_zero]
    · simp only [hn,hm,Jo,Sum.inr_ne_inl,LP,
        ct.mp (b j).property,mul_zero]
    · simp only [hn,Jo,Jk,tE,mul_one]
      have h:=hc i j
      rw [RCLike.inner_apply,conj_trivial,if_pos (Subsingleton.elim i j)] at h
      rw [if_pos trivial]
      exact h
  refine ⟨L.continuous.measurable,?_⟩
  change Measure.map L ((volume:Measure T).prod volume) = volume
  rw [<- b.addHaar_eq_volume,<- c.addHaar_eq_volume,<- Module.Basis.prod_addHaar,
    Module.Basis.map_addHaar]
  simpa [B] using ((B.map L.toLinearEquiv).toOrthonormalBasis ho).addHaar_eq_volume
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp]
theorem uS {e:V} (he:‖e‖ = 1) (x:NormalSpace e × ℝ) :
    dk he x = bA e x:=rfl
end
end ag
namespace ag
noncomputable section
open Set MeasureTheory
open scoped ENNReal InnerProductSpace RealInnerProductSpace
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
omit [MeasurableSpace V] [BorelSpace V] in
theorem ml {u:V} (hu:u ≠ 0) :
    Module.finrank ℝ (NormalSpace u) = Module.finrank ℝ V - 1:=by
  have h:=(ℝ ∙ u:Submodule ℝ V).finrank_add_finrank_orthogonal
  rw [JY hu] at h
  change 1 + Module.finrank ℝ (NormalSpace u) = Module.finrank ℝ V at h
  omega
theorem m7 {u:V} (hu:u ≠ 0) (b:V) :
    Measure.map (fun y:NormalSpace u => (y:V) + b) (volume:Measure (NormalSpace u)) =
    (al (Module.finrank ℝ V - 1):Measure V).restrict
      {x | ⟪u,x⟫_ℝ = ⟪u,b⟫_ℝ}:=by
  let a:NormalSpace u -> V:=fun y => (y:V) + b
  have zH:Isometry a:=Isometry.of_dist_eq fun x y => by
    change dist ((x:V) + b) ((y:V) + b) = dist (x:V) (y:V)
    rw [KV]
  ext S hS
  rw [Measure.map_apply zH.continuous.measurable hS,Measure.restrict_apply hS]
  have heq:S ∩ {x | ⟪u,x⟫_ℝ = ⟪u,b⟫_ℝ} = a '' (a ⁻¹' S):=by
    ext x
    constructor
    · rintro ⟨hx,vn⟩
      have GO:x - b ∈ NormalSpace u:=by
        rw [ct,Js]
        exact K8.mpr vn
      exact ⟨⟨x - b,GO⟩,by simpa [a] using hx,by simp [a]⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,by simp [a,Jp,ct.mp y.property]⟩
  rw [heq,bT zH (ml hu)]
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
def q0 {u e:V} (he:⟪u,e⟫_ℝ = 0) (T:Submodule ℝ V)
    (hT:∀ x:V,x ∈ T ↔ ⟪u,x⟫_ℝ = 0 ∧ ⟪e,x⟫_ℝ = 0) :
    T ≃ₗᵢ[ℝ] NormalSpace (⟨e,ct.mpr he⟩:NormalSpace u) where
  toLinearEquiv:={
    toFun y:=⟨⟨(y:V),ct.mpr ((hT _).mp y.property).1⟩,
      ct.mpr ((hT _).mp y.property).2⟩
    invFun y:=⟨((y:NormalSpace u):V),(hT _).mpr
      ⟨ct.mp (y:NormalSpace u).property,
        (ct (V:=NormalSpace u)).mp y.property⟩⟩
    left_inv y:=Subtype.ext rfl
    right_inv y:=Subtype.ext (Subtype.ext rfl)
    map_add' y z:=Subtype.ext (Subtype.ext rfl)
    map_smul' q y:=Subtype.ext (Subtype.ext rfl)
  }
  norm_map':=fun _ => rfl
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
def aX (T:Submodule ℝ V) (e b:V) (y:T × ℝ):V :=
  ((y.1:V) + y.2 • e) + b
theorem iX {u e:V} (hu:u ≠ 0) (he:‖e‖ = 1)
    (s7:⟪u,e⟫_ℝ = 0) (b:V) (T:Submodule ℝ V)
    (hT:∀ x:V,x ∈ T ↔ ⟪u,x⟫_ℝ = 0 ∧ ⟪e,x⟫_ℝ = 0) :
    Measure.map (aX T e b) ((volume:Measure T).prod (volume:Measure ℝ)) =
    (al (Module.finrank ℝ V - 1):Measure V).restrict
      {x | ⟪u,x⟫_ℝ = ⟪u,b⟫_ℝ}:=by
  let e':NormalSpace u:=⟨e,ct.mpr s7⟩
  let h:=q0 s7 T hT
  have lH:=h.measurePreserving.prod (MeasurePreserving.id (μ:=(volume:Measure ℝ)))
  have hn:MeasurePreserving (bA e') _ (volume:Measure (NormalSpace u)) :=
    eK he
  have hm:=hn.comp lH
  have hs:=m7 hu b
  have e3:Measurable (fun y:NormalSpace u => (y:V) + b) :=
    Kp.measurable.add JE
  have hp:aX T e b =
      (fun y:NormalSpace u => (y:V) + b) ∘ (bA e' ∘ Prod.map h id):=rfl
  rw [hp,<- Measure.map_map e3 hm.measurable,hm.map_eq,hs]
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem cY (T:Submodule ℝ V) (e b:V) :
    Continuous (aX T e b) :=
  ((Kp.comp KW).add
    (Lm.smul Jm)).add Jm
theorem mH {u e:V} (hu:u ≠ 0) (he:‖e‖ = 1)
    (s7:⟪u,e⟫_ℝ = 0) (b:V) (T:Submodule ℝ V)
    (hT:∀ x:V,x ∈ T ↔ ⟪u,x⟫_ℝ = 0 ∧ ⟪e,x⟫_ℝ = 0)
    (F:V -> ℝ≥0∞) (hF:Measurable F) :
    (∫⁻ x in {x | ⟪u,x⟫_ℝ = ⟪u,b⟫_ℝ},F x
      ∂(al (Module.finrank ℝ V - 1):Measure V)) =
    ∫⁻ r:ℝ,∫⁻ y:T,F (aX T e b (y,r)):=by
  rw [<- iX hu he s7 b T hT,
    lintegral_map hF (cY T e b).measurable]
  exact lintegral_prod_symm' _ (hF.comp (cY T e b).measurable)
end
end ag
namespace ag
noncomputable section
open Set MeasureTheory
open scoped ENNReal InnerProductSpace RealInnerProductSpace
variable {d n:ℕ}
structure a4 (u v:E d) (t:ℝ) where
  x₀:E d
  e:E d
  a:ℝ
  a_pos:0 < a
  D9:a = Real.sqrt (1 - ⟪u,v⟫_ℝ ^ 2)
  ua:⟪u,x₀⟫_ℝ = t
  wG:⟪v,x₀⟫_ℝ = t
  zI:‖e‖ = 1
  xl:⟪u,e⟫_ℝ = 0
  zJ:⟪v,e⟫_ℝ = -a
  vd:x₀ ≠ 0
  nH:‖x₀‖ * a = t * ‖u - v‖
  qJ:∀ z,z ∈ ah u v ↔
    ⟪u,z⟫_ℝ = 0 ∧ ⟪e,z⟫_ℝ = 0
  rO:∀ z,z ∈ ah u v ↔
    ⟪u-v,z⟫_ℝ = 0 ∧ ⟪x₀,z⟫_ℝ = 0
def qt {u v:E d} {t:ℝ} (hu:‖u‖ = 1) (hv:‖v‖ = 1)
    (bH : -1 < ⟪u,v⟫_ℝ) (bI:⟪u,v⟫_ℝ < 1) (ht:0 < t) :
    a4 u v t:=by
  let c:=⟪u,v⟫_ℝ
  have zK:⟪u,u⟫_ℝ = 1:=by simp [Jl,hu]
  have pT:⟪v,v⟫_ℝ = 1:=by simp [Jl,hv]
  have uT:⟪v,u⟫_ℝ = c:=Jq _ _
  have hp:0 < 1 + c:=by linarith only [bH]
  have hn:0 < 1 - c:=sub_pos.mpr bI
  let a:=Real.sqrt (1 - c ^ 2)
  have ou:0 < 1 - c ^ 2:=by nlinarith only [mul_pos hp hn]
  have ha:0 < a:=Real.sqrt_pos.mpr ou
  have C6:a ^ 2 = 1 - c ^ 2:=Real.sq_sqrt ou.le
  let b:=t / (1 + c)
  have hb:0 < b:=div_pos ht hp
  have pU:b * (1+c) = t:=JF _ hp.ne'
  let x:E d:=b • (u+v)
  let e:E d:=a⁻¹ • (c • u - v)
  have rZ:⟪u,x⟫_ℝ = t:=by
    simp only [x,Jk,Jp,zK,<- show c = ⟪u,v⟫_ℝ from rfl]
    exact pU
  have vt:⟪v,x⟫_ℝ = t:=by
    simp only [x,Jk,Jp,uT,pT,add_comm c]
    exact pU
  have GQ:x ≠ 0:=by
    intro h
    rw [h,Lf] at rZ
    linarith
  have xm:⟪u,e⟫_ℝ = 0:=by
    simp [e,Jk,Js,zK,hu,c]
  have uU:⟪v,e⟫_ℝ = -a:=by
    simp only [e,Jk,Js,pT,uT]
    have h:c * c - 1 = -(a * a):=by nlinarith only [C6]
    rw [h]
    field_simp [ha.ne']
  have he:‖e‖ = 1:=by
    have lG:⟪e,e⟫_ℝ = 1:=by
      have GS:⟪e,u⟫_ℝ = 0:=(Jq _ _).trans xm
      have GU:⟪e,v⟫_ℝ = -a:=(Jq _ _).trans uU
      calc
        ⟪e,e⟫_ℝ = ⟪e,a⁻¹ • (c • u - v)⟫_ℝ:=rfl
        _ = 1:=by
          simp [Jk,Js,GS,GU,ha.ne']
    have h:=lG
    rw [Jl] at h
    nlinarith [Jw e]
  have GV:‖x‖ ^ 2 = 2 * b * t:=by
    calc
      ‖x‖ ^ 2 = ⟪x,x⟫_ℝ:=(Jl _).symm
      _ = ⟪b • (u+v),x⟫_ℝ:=rfl
      _ = _:=by
        simp [J4,Jo,rZ,vt]
        ring
  have zL:‖u-v‖ ^ 2 = 2 * (1-c):=by
    rw [<- Jl]
    simp only [JC,Js,zK,pT,uT,<- show c = ⟪u,v⟫_ℝ from rfl]
    ring
  have hrel:‖x‖ * a = t * ‖u-v‖:=by
    have hh:(‖x‖ * a) ^ 2 = (t * ‖u-v‖) ^ 2:=by
      rw [mul_pow,mul_pow,GV,zL,C6]
      calc
        2 * b * t * (1 - c ^ 2) = 2 * t * (1 - c) * (b * (1 + c)):=by ring
        _ = _:=by rw [pU]; ring
    exact (mul_self_inj_of_nonneg (Jx (Jw x) ha.le)
      (Jx ht.le (Jw (u-v)))).mp (by simpa only [pow_two] using hh)
  refine ⟨x,e,a,ha,rfl,rZ,vt,he,xm,uU,GQ,hrel,?_,?_⟩
  · intro z
    rw [aH]
    have vG:⟪e,z⟫_ℝ = a⁻¹ * (c * ⟪u,z⟫_ℝ - ⟪v,z⟫_ℝ):=by
      simp [e,Jo,JC]
    rw [vG,mul_eq_zero]
    simp [ha.ne',K8]
    intro hz
    simp [hz,eq_comm]
  · intro z
    rw [aH]
    simp only [JC,K8,x,Jo,J4,mul_eq_zero,
      hb.ne',false_or]
    constructor
    · rintro ⟨h₁,h₂⟩; simp [h₁,h₂]
    · rintro ⟨h₁,h₂⟩; constructor <;> linarith
variable {u v:E d} {t:ℝ}
def a4.c6 (P:a4 u v t) (y:ah u v × ℝ):E d :=
  aX _ P.e P.x₀ (y.1,y.2 / P.a)
def a4.projective (P:a4 u v t) (y:ah u v × ℝ):E d :=
  aX _ P.x₀ (P.a⁻¹ • P.e) y
theorem a4.g5 (P:a4 u v t) (y:ah u v × ℝ) :
    ⟪u,P.c6 y⟫_ℝ = t ∧ t - ⟪v,P.c6 y⟫_ℝ = y.2:=by
  obtain ⟨hu,hv⟩:=aH.mp y.1.property
  simp [a4.c6,aX,Jp,Jk,hu,hv,
    P.ua,P.wG,P.xl,P.zJ,JF _ P.a_pos.ne']
theorem a4.oF (P:a4 u v t) (y:ah u v × ℝ) :
    ⟪u-v,P.projective y⟫_ℝ = 1 ∧ ⟪u,P.projective y⟫_ℝ = t * y.2:=by
  obtain ⟨hu,hv⟩:=aH.mp y.1.property
  simp [a4.projective,aX,Jp,Jk,hu,hv,
    P.ua,P.wG,P.xl,P.zJ,JC,P.a_pos.ne',JU]
theorem a4.uH (P:a4 u v t) (y:ah u v × ℝ)
    (hy:y.2 ≠ 0) :
    y.2⁻¹ • P.c6 y = P.projective (y.2⁻¹ • y.1,y.2⁻¹):=by
  simp only [a4.c6,a4.projective,aX,Submodule.coe_smul,K9,
    JH]
  have h:y.2⁻¹ * (y.2 / P.a) = P.a⁻¹:=by field_simp [hy,P.a_pos.ne']
  rw [h]
  abel
end
end ag
namespace ag
noncomputable section
open Set MeasureTheory
open scoped ENNReal
theorem ro (F:ℝ -> ℝ≥0∞) :
    (∫⁻ q in Ioi (0:ℝ),F q) =
      ∫⁻ s in Ioi (0:ℝ),ENNReal.ofReal ((s ^ 2)⁻¹) * F s⁻¹:=by
  have h':(fun x:ℝ => x⁻¹) '' Ioi (0:ℝ) = Ioi (0:ℝ):=by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact mem_Ioi.mpr (inv_pos.mpr (mem_Ioi.mp hy))
    · intro hx
      exact ⟨x⁻¹,mem_Ioi.mpr (inv_pos.mpr (mem_Ioi.mp hx)),inv_inv x⟩
  have h:=lintegral_image_eq_lintegral_abs_deriv_mul Kf
    (fun x (hx:x ∈ Ioi (0:ℝ)) =>
      (hasDerivAt_inv (show x ≠ 0 from (mem_Ioi.mp hx).ne')).hasDerivWithinAt)
    (show InjOn (fun x:ℝ => x⁻¹) (Ioi 0) from inv_injective.injOn) F
  have mC (x:ℝ):0 <= (x ^ 2)⁻¹:=inv_nonneg.mpr (Ko _)
  simpa only [h',abs_neg,JW (mC _)] using h
variable {T:Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [FiniteDimensional ℝ T] [MeasurableSpace T] [BorelSpace T]
theorem kD {r:ℝ} (hr:0 < r) (f:T -> ℝ≥0∞)
    (hf:Measurable f) :
    (∫⁻ y:T,f (r • y)) =
      ENNReal.ofReal ((r ^ Module.finrank ℝ T)⁻¹) * ∫⁻ y:T,f y:=by
  rw [<- lintegral_map hf (measurable_const_smul r),
    Measure.map_addHaar_smul (volume:Measure T) hr.ne',
    JW (inv_nonneg.mpr (Ke hr.le _)),lintegral_smul_measure,
    Ju]
theorem p6 (F:T × ℝ -> ℝ≥0∞) (hF:Measurable F) :
    (∫⁻ s in Ioi (0:ℝ),ENNReal.ofReal s⁻¹ * ∫⁻ y:T,F (s⁻¹ • y,s⁻¹)) =
    ∫⁻ q in Ioi (0:ℝ),ENNReal.ofReal ((q ^ (Module.finrank ℝ T + 1))⁻¹) *
      ∫⁻ y:T,F (y,q):=by
  conv_rhs => rw [ro]
  apply setLIntegral_congr_fun Kf
  intro s hs
  change ENNReal.ofReal s⁻¹ * (∫⁻ y:T,F (s⁻¹ • y,s⁻¹)) =
    ENNReal.ofReal ((s ^ 2)⁻¹) *
      (ENNReal.ofReal ((s⁻¹ ^ (Module.finrank ℝ T + 1))⁻¹) * ∫⁻ y:T,F (y,s⁻¹))
  have hp:0 < s:=hs
  have hh:Measurable (fun y:T => F (y,s⁻¹)) :=
    hF.comp (Lc.prodMk JE)
  rw [kD (inv_pos.mpr hp) _ hh,<- Kd,<- Kd,
    <- ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),<- ENNReal.ofReal_mul (by positivity)]
  congr 2
  simp only [inv_pow,inv_inv,K_]
  field_simp [hp.ne']
end
end ag
namespace ag
noncomputable section
open Set MeasureTheory
open scoped ENNReal InnerProductSpace RealInnerProductSpace
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
theorem gH {u e:V} (hu:u ≠ 0) (he:‖e‖ = 1)
    (s7:⟪u,e⟫_ℝ = 0) (b:V) (T:Submodule ℝ V)
    (hT:∀ x:V,x ∈ T ↔ ⟪u,x⟫_ℝ = 0 ∧ ⟪e,x⟫_ℝ = 0)
    {ρ:ℝ} (hρ:0 < ρ) (F:V -> ℝ≥0∞) (hF:Measurable F) :
    (∫⁻ x in {x | ⟪u,x⟫_ℝ = ⟪u,b⟫_ℝ},F x
      ∂(al (Module.finrank ℝ V - 1):Measure V)) =
    ENNReal.ofReal ρ * ∫⁻ q:ℝ,∫⁻ y:T,F (aX T e b (y,ρ*q)):=by
  rw [mH hu he s7 b T hT F hF]
  let G:ℝ -> ℝ≥0∞:=fun q => ∫⁻ y:T,F (aX T e b (y,q))
  have hg:Measurable G:=by
    have lE:Measurable (fun p:ℝ × T => F (aX T e b (p.2,p.1))) :=
      (hF.comp (cY T e b).measurable).comp measurable_swap
    exact lE.lintegral_prod_right' (ν:=(volume:Measure T))
  change (∫⁻ r,G r) = ENNReal.ofReal ρ * ∫⁻ q,G (ρ * q)
  have h:=kD hρ G hg
  simp only [Ju,Module.finrank_self,pow_one] at h
  rw [h,<- Kd,<- ENNReal.ofReal_mul hρ.le,J_ hρ.ne',
    ENNReal.ofReal_one,one_mul]
end
end ag
namespace ag
noncomputable section
open Set MeasureTheory
open scoped ENNReal InnerProductSpace RealInnerProductSpace
variable {d:ℕ} {u v:E d} {t:ℝ}
theorem a4.q1 (P:a4 u v t) (ht:0 < t)
    (F:E d -> ℝ≥0∞) (hF:Measurable F) :
    (∫⁻ x in {x | ⟪u,x⟫_ℝ = t},F x ∂(al (d-1):Measure (E d))) =
      ENNReal.ofReal P.a⁻¹ * ∫⁻ s:ℝ,∫⁻ y:ah u v,F (P.c6 (y,s)):=by
  have hu:u ≠ 0:=by
    intro he
    have hz:=congrArg (fun z:E d => ⟪z,P.x₀⟫_ℝ) he
    change ⟪u,P.x₀⟫_ℝ = ⟪0,P.x₀⟫_ℝ at hz
    rw [P.ua,Ki] at hz
    linarith
  simpa only [a4.c6,Kz,JU _ P.a⁻¹,
    P.ua,Jt,Fintype.card_fin] using
    (gH hu P.zI P.xl P.x₀ (ah u v)
      P.qJ (inv_pos.mpr P.a_pos) F hF)
theorem a4.qu (P:a4 u v t) (Jb:0 < t)
    (F:E d -> ℝ≥0∞) (hF:Measurable F) :
    (∫⁻ z in {z | ⟪u-v,z⟫_ℝ = 1},F z ∂(al (d-1):Measure (E d))) =
      ENNReal.ofReal ‖P.x₀‖ * ∫⁻ q:ℝ,∫⁻ y:ah u v,F (P.projective (y,q)):=by
  let b:=‖P.x₀‖
  have hb:0 < b:=norm_pos_iff.mpr P.vd
  have hu:u-v ≠ 0:=by
    intro hz
    have hf:=P.nH
    rw [hz,norm_zero,mul_zero] at hf
    exact (mul_pos hb P.a_pos).ne' hf
  let e:=b⁻¹ • P.x₀
  have he:‖e‖ = 1:=by simp [e,b,Jy,hb.ne']
  have s7:⟪u-v,e⟫_ℝ = 0:=by
    simp [e,Jk,JC,P.ua,P.wG]
  let p:=P.a⁻¹ • P.e
  have hp:⟪u-v,p⟫_ℝ = 1:=by
    simp [p,Jk,JC,P.xl,P.zJ,P.a_pos.ne']
  have hT (z:E d):z ∈ ah u v ↔
      ⟪u-v,z⟫_ℝ = 0 ∧ ⟪e,z⟫_ℝ = 0:=by
    rw [P.rO z,show ⟪e,z⟫_ℝ = b⁻¹ * ⟪P.x₀,z⟫_ℝ by simp [e,Jo]]
    simp [hb.ne']
  have BN (y:ah u v) (q:ℝ) :
      aX _ e p (y,b*q) = P.projective (y,q):=by
    simp only [aX,a4.projective,e,p,JH]
    rw [JU b q,Kd q,J_ hb.ne',mul_one]
  simpa only [BN,hp,Jt,Fintype.card_fin] using
    (gH hu he s7 p (ah u v) hT hb F hF)
theorem a4.p7 (P:a4 u v t):Continuous P.projective :=
  cY _ _ _
end
end ag
namespace ag
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace RealInnerProductSpace
variable {n d:ℕ} {U:Fin n -> E d} {t:ℝ} {i j:Fin n}
theorem a4.ie (P:a4 (U i) (U j) t) (ht:0 < t)
    (F:E d -> ℝ≥0∞) (hF:Measurable F) :
    (∫⁻ x,F x ∂aE U t i j) =
    ENNReal.ofReal P.a⁻¹ * ∫⁻ s in Ioi (0:ℝ),
      ENNReal.ofReal s⁻¹ * ∫⁻ y:ah (U i) (U j),F (P.c6 (y,s)):=by
  let D:Set (E d):={x | ⟪U i,x⟫_ℝ = t}
  let S:Set (E d):={x | 0 < aj U t j x}
  let w:E d -> ℝ≥0∞:=fun x => ENNReal.ofReal ((aj U t j x)⁻¹)
  have dG:Continuous (aj U t j) :=
    Jm.sub ((innerSL ℝ (U j)).continuous)
  have hs:MeasurableSet S:=(J3 Jm dG).measurableSet
  have hw:Measurable w:=dG.measurable.inv.ennreal_ofReal
  have hD:aZ U t i j = S ∩ D:=by
    ext x
    change ((t - ⟪U i,x⟫_ℝ = 0) ∧ (0 < aj U t j x)) ↔
      (0 < aj U t j x) ∧ ⟪U i,x⟫_ℝ = t
    constructor
    · rintro ⟨h₁,h₂⟩; exact ⟨h₂,(K8.mp h₁).symm⟩
    · rintro ⟨h₁,h₂⟩; exact ⟨K8.mpr h₂.symm,h₁⟩
  have hM:aE U t i j =
      (((al (d-1):Measure (E d)).restrict D).restrict S).withDensity w:=by
    rw [aE,hD,Measure.restrict_restrict hs]
  rw [hM,lintegral_withDensity_eq_lintegral_mul _ hw hF,<- lintegral_indicator hs]
  change (∫⁻ x in D,S.indicator (fun x => w x * F x) x
      ∂(al (d-1):Measure (E d))) = _
  rw [P.q1 ht _ ((hw.fun_mul hF).indicator hs),<- lintegral_indicator Kf]
  congr 1
  apply lintegral_congr
  intro s
  have hy (y:ah (U i) (U j)) :
      aj U t j (P.c6 (y,s)) = s:=(P.g5 (y,s)).2
  by_cases nQ:0 < s
  · rw [indicator_of_mem (mem_Ioi.mpr nQ),<- lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro y
    have eu:P.c6 (y,s) ∈ S:=by simpa only [S,Set.mem_setOf_eq,hy] using nQ
    rw [indicator_of_mem eu,show w (P.c6 (y,s)) = ENNReal.ofReal s⁻¹ by simp [w,hy]]
  · rw [indicator_of_notMem (mem_Ioi.not.mpr nQ)]
    have hg (y:ah (U i) (U j)) :
        S.indicator (fun x => w x * F x) (P.c6 (y,s)) = 0:=by
      rw [indicator_of_notMem]
      simpa only [S,Set.mem_setOf_eq,hy] using nQ
    simp [hg]
theorem a4.gI (P:a4 (U i) (U j) t) (ht:0 < t)
    (F:E d -> ℝ≥0∞) (hF:Measurable F) :
    (∫⁻ z,F z ∂ao U t i j) =
    ENNReal.ofReal P.a⁻¹ * ∫⁻ q in Ioi (0:ℝ),
      ENNReal.ofReal ((q ^ (d-1))⁻¹) *
        ∫⁻ y:ah (U i) (U j),F (P.projective (y,q)):=by
  let ξ:=aB U t i
  let c:=t * ‖U i - U j‖
  have hc:0 < c:=by
    change 0 < t * ‖U i-U j‖
    rw [<- P.nH]
    exact mul_pos (norm_pos_iff.mpr P.vd) P.a_pos
  let w:E d -> ℝ≥0∞:=fun z =>
    if 0 < ξ z then ENNReal.ofReal (((ξ z) ^ (d-1))⁻¹ / c) else 0
  have hξ:Continuous ξ:=((t⁻¹:ℝ) • innerSL ℝ (U i)).continuous
  have hw:Measurable w :=
    ((hξ.measurable.pow_const _).inv.div_const c).ennreal_ofReal.ite
      (J3 Jm hξ).measurableSet JE
  have hP:aM U i j = {z | ⟪U i-U j,z⟫_ℝ = 1}:=by
    ext z; simp [aM,aC,JC]
  rw [ao,hP]
  change (∫⁻ z,F z ∂(((al (d-1):Measure (E d)).restrict
    {z | ⟪U i-U j,z⟫_ℝ = 1}).withDensity w)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hF]
  change (∫⁻ z in {z | ⟪U i-U j,z⟫_ℝ = 1},(fun z => w z * F z) z
    ∂(al (d-1):Measure (E d))) = _
  rw [P.qu ht _ (hw.fun_mul hF)]
  have p8 (q:ℝ) (y:ah (U i) (U j)) :
      ξ (P.projective (y,q)) = q:=by
    change t⁻¹ * ⟪U i,P.projective (y,q)⟫_ℝ = q
    rw [(P.oF (y,q)).2,<- Kd,JA ht.ne',one_mul]
  have hOut :
      (∫⁻ q:ℝ,∫⁻ y:ah (U i) (U j),
          w (P.projective (y,q)) * F (P.projective (y,q))) =
        (∫⁻ q in Ioi (0:ℝ),ENNReal.ofReal (((q ^ (d-1))⁻¹) / c) *
          ∫⁻ y:ah (U i) (U j),F (P.projective (y,q))):=by
    rw [<- lintegral_indicator Kf]
    apply lintegral_congr
    intro q
    by_cases hq:0 < q
    · rw [indicator_of_mem (mem_Ioi.mpr hq),<- lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro y
      simp [w,p8,hq]
    · simp [w,p8,hq]
  rw [hOut]
  have heq :
      (∫⁻ q in Ioi (0:ℝ),ENNReal.ofReal (((q ^ (d-1))⁻¹) / c) *
           ∫⁻ y:ah (U i) (U j),F (P.projective (y,q))) =
      ENNReal.ofReal c⁻¹ * ∫⁻ q in Ioi (0:ℝ),ENNReal.ofReal ((q ^ (d-1))⁻¹) *
           ∫⁻ y:ah (U i) (U j),F (P.projective (y,q)):=by
    rw [<- lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro q
    simp only [<- Kd,<- ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
    rw [JR]
  rw [heq,<- Kd,<- ENNReal.ofReal_mul (Jw _)]
  congr 2
  have h1:c = ‖P.x₀‖ * P.a:=P.nH.symm
  rw [h1,mul_inv,<- Kd,J_ (norm_ne_zero_iff.mpr P.vd),one_mul]
theorem mn (hU:ai U) (ht:0 < t) (hd:2 <= d)
    (bH : -1 < ⟪U i,U j⟫_ℝ) (bI:⟪U i,U j⟫_ℝ < 1) :
    dw U t i j:=by
  let P:=qt (hU i) (hU j) bH bI ht
  let T:=ah (U i) (U j)
  have cS:Module.finrank ℝ (ah (U i) (U j)) + 1 = d-1:=by
    have h:=bn (hU i) (hU j) bH bI
    simp only [Jt,Fintype.card_fin] at h
    omega
  let G:=aU U t j
  have hG:Measurable G:=by
    have dG:Continuous (aj U t j) :=
      Jm.sub ((innerSL ℝ (U j)).continuous)
    exact dG.measurable.inv.smul Lc
  unfold dw
  ext A hA
  rw [Measure.map_apply hG hA,<- lintegral_indicator_one (hA.preimage hG),<- lintegral_indicator_one hA]
  let F:E d -> ℝ≥0∞:=A.indicator 1
  have hF:Measurable F:=JE.indicator hA
  have hh:(G ⁻¹' A).indicator (1:E d -> ℝ≥0∞) = F ∘ G:=by
    ext x
    by_cases hx:G x ∈ A <;> simp [F,hx]
  rw [hh,P.ie ht _ (hF.comp hG),P.gI ht F hF]
  congr 1
  have pE :
      (∫⁻ s in Ioi (0:ℝ),ENNReal.ofReal s⁻¹ * ∫⁻ y:T,(F ∘ G) (P.c6 (y,s))) =
      ∫⁻ s in Ioi (0:ℝ),ENNReal.ofReal s⁻¹ *
          ∫⁻ y:T,F (P.projective (s⁻¹ • y,s⁻¹)):=by
    apply setLIntegral_congr_fun Kf
    intro s hs
    change ENNReal.ofReal s⁻¹ * (∫⁻ y:T,(F ∘ G) (P.c6 (y,s))) =
      ENNReal.ofReal s⁻¹ * ∫⁻ y:T,F (P.projective (s⁻¹ • y,s⁻¹))
    congr 1
    apply lintegral_congr
    intro y
    have hv:aj U t j (P.c6 (y,s)) = s:=(P.g5 (y,s)).2
    simp only [Function.comp_apply,G,aU,hv]
    rw [P.uH (y,s) (mem_Ioi.mp hs).ne']
  rw [pE]
  simpa only [cS,Function.comp_apply] using
    (p6 (F ∘ P.projective) (hF.comp P.p7.measurable))
end
end ag
namespace ag
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal InnerProductSpace RealInnerProductSpace Interval
variable {n d:ℕ}
def dU (U:Fin n -> E d) (t:ℝ) (i j:Fin n) (a b:ℝ) :
    Set (E d) :=
  facet U t i ∩ closedBall 0 1 ∩ {x | aj U t j x ∈ Ico a b}
private theorem nI (U:Fin n -> E d) (t:ℝ) (i:Fin n) :
    MeasurableSet (facet U t i):=by
  have hP:IsClosed (bU U t):=by
    have he:bU U t = ⋂ k,{x | ⟪U k,x⟫_ℝ <= t}:=by
      ext x
      simp [bb]
    rw [he]
    exact KZ (fun k => JG ((innerSL ℝ (U k)).continuous) Jm)
  exact (hP.inter (JX (Jm.sub (innerSL ℝ (U i)).continuous)
    Jm)).measurableSet
theorem kV (U:Fin n -> E d) (t:ℝ)
    (i j:Fin n) (a b:ℝ):MeasurableSet (dU U t i j a b) :=
  ((nI U t i).inter KN).inter
    ((Jm.sub (innerSL ℝ (U j)).continuous).measurable Ku)
private theorem dO (U:Fin n -> E d) (t:ℝ) (j:Fin n) :
    Measurable (aU U t j) :=
  (Jm.sub (innerSL ℝ (U j)).continuous).measurable.inv.smul Lc
private theorem f8 (U:Fin n -> E d) (t:ℝ) (i j:Fin n) :
    MeasurableSet (aZ U t i j) :=
  (JX (Jm.sub (innerSL ℝ (U i)).continuous) Jm).measurableSet.inter
    ((Jm.sub (innerSL ℝ (U j)).continuous).measurable Kf)
private theorem eU {U:Fin n -> E d} {t:ℝ}
    (ht:0 < t) {i j:Fin n} {x:E d}
    (hx:x ∈ aZ U t i j) :
    aB U t i (aU U t j x) = (aj U t j x)⁻¹:=by
  have Ea:⟪U i,x⟫_ℝ = t:=(K8.mp hx.1).symm
  change t⁻¹ * ⟪U i,(aj U t j x)⁻¹ • x⟫_ℝ = _
  rw [Jk,Ea,JU ((aj U t j x)⁻¹),← Kd,
    JA ht.ne',one_mul]
private theorem fB {U:Fin n -> E d} {t:ℝ}
    (ht:0 < t) {i j:Fin n} {x:E d}
    (hx:x ∈ aZ U t i j) :
    aU U t j x ∈ aA U t i j 0 ↔
      x ∈ facet U t i ∩ closedBall 0 1:=by
  let s:=aj U t j x
  have hs:0 < s:=hx.2
  have vP:=inv_pos.mpr hs
  have k4:⟪U i,x⟫_ℝ = t:=(K8.mp hx.1).symm
  have sJ:aB U t i (aU U t j x) = s⁻¹ :=
    eU ht hx
  have cb (k:Fin n) :
      aC (innerSL ℝ (U i)) (innerSL ℝ (U k))
          (aU U t j x) = s⁻¹ * aj U t k x:=by
    change ⟪U i,s⁻¹ • x⟫_ℝ - ⟪U k,s⁻¹ • x⟫_ℝ = s⁻¹ * (t - ⟪U k,x⟫_ℝ)
    rw [Jk,Jk,k4,mul_sub]
  have oA:aU U t j x ∈ aM U i j:=by
    change aC (innerSL ℝ (U i)) (innerSL ℝ (U j))
      (aU U t j x) = 1
    rw [cb j,JA hs.ne']
  have hbound:‖aU U t j x‖ <= s⁻¹ ↔ ‖x‖ <= 1:=by
    change ‖s⁻¹ • x‖ <= s⁻¹ ↔ _
    rw [Jy,Real.norm_eq_abs,JL vP]
    exact mul_le_iff_le_one_right vP
  constructor
  · intro h
    have cK:‖x‖ <= 1:=hbound.mp (by simpa [sJ] using h.1.2.2)
    have hP:x ∈ bU U t:=by
      intro k
      by_cases bk:k = i
      · simp [bk,hx.1]
      by_cases bC:k = j
      · exact bC.symm ▸ hs.le
      have hw:=h.2 k bk bC
      rw [cb,zero_mul,add_zero] at hw
      exact nonneg_of_mul_nonneg_right hw vP
    exact ⟨dv.mpr ⟨hP,k4⟩,mem_closedBall_zero_iff.mpr cK⟩
  · rintro ⟨hF,hB⟩
    refine ⟨⟨oA,?_,?_⟩,?_⟩
    · simpa [sJ] using vP
    · rw [sJ]
      exact hbound.mpr (mem_closedBall_zero_iff.mp hB)
    · intro k _ _
      rw [cb,zero_mul,add_zero]
      exact Jx vP.le ((dv.mp hF).1 k)
private theorem pF {U:Fin n -> E d} {t:ℝ}
    (ht:0 < t) {i j:Fin n} {H K:ℝ} (hH:0 < H) (hK:0 < K) :
    ((aU U t j) ⁻¹'
      (aA U t i j 0 ∩ {z | aB U t i z ∈ Ioc H K})) ∩
        aZ U t i j =
      dU U t i j K⁻¹ H⁻¹:=by
  ext x
  constructor
  · rintro ⟨⟨hB,eh⟩,hx⟩
    refine ⟨(fB ht hx).mp hB,?_⟩
    change aB U t i (aU U t j x) ∈ Ioc H K at eh
    rw [eU ht hx] at eh
    have hs:0 < aj U t j x:=hx.2
    exact ⟨(inv_le_comm₀ hs hK).mp eh.2,(lt_inv_comm₀ hH hs).mp eh.1⟩
  · rintro ⟨⟨hF,hB⟩,eh⟩
    have hs:0 < aj U t j x:=(inv_pos.mpr hK).trans_le eh.1
    have hx:x ∈ aZ U t i j:=⟨hF.2,hs⟩
    refine ⟨⟨(fB ht hx).mpr ⟨hF,hB⟩,?_⟩,hx⟩
    change aB U t i (aU U t j x) ∈ Ioc H K
    rw [eU ht hx]
    exact ⟨(lt_inv_comm₀ hH hs).mpr eh.2,(inv_le_comm₀ hs hK).mpr eh.1⟩
def jl (U:Fin n -> E d) (t:ℝ) (i j:Fin n)
    (profile:ℝ -> ℝ):Prop :=
  ∀ a b:ℝ,0 < a -> a <= b ->
    (aE U t i j).real (dU U t i j a b) =
      ∫ s in a..b,profile s * s⁻¹
private theorem jM (U:Fin n -> E d) (t:ℝ)
    (i j:Fin n) {A:Set (E d)} (hA:MeasurableSet A) :
    aE U t i j A =
      aE U t i j (A ∩ aZ U t i j):=by
  let D:=aZ U t i j
  have hD:=f8 U t i j
  unfold aE
  rw [withDensity_apply _ hA,withDensity_apply _ (hA.inter hD),Measure.restrict_restrict hA,
    Measure.restrict_restrict (hA.inter hD),inter_assoc,inter_self]
set_option maxHeartbeats 1200000 in
theorem iF
    {U:Fin n -> E d} {t:ℝ} {i j k:Fin n} (ht:0 < t) (bk:k ≠ i) (bC:k ≠ j)
    (wH:dw U t i j) {profile:ℝ -> ℝ}
    (iE:jl U t i j profile) :
    kc U t i j profile:=by
  let B:=aA U t i j 0
  let ξ:=aB U t i
  let μ:=ao U t i j
  let D (H:ℝ):=B ∩ {z | ξ z <= H}
  have hB:MeasurableSet B:=by
    change MeasurableSet (aA U t i j 0)
    rw [<- bF U t bk bC 0]
    exact (cP ..).measurableSet
  have hξ:Measurable ξ:=(((t⁻¹:ℝ) • innerSL ℝ (U i)).continuous).measurable
  have hD (H:ℝ):MeasurableSet (D H) :=
    hB.inter (Kq hξ JE)
  have dC (H:ℝ):μ (D H) ≠ ⊤ :=
    measure_ne_top_of_subset (show D H ⊆ aP U t i j ∩ {z | ξ z <= H}
      from fun _ hz => ⟨hz.1.1,hz.2⟩) (cX ht H)
  have ub (H K:ℝ) (hH:0 < H) (hK:0 < K) (xo:H <= K) :
      μ.real (D K) - μ.real (D H) = ∫ s in K⁻¹..H⁻¹,profile s * s⁻¹:=by
    let S:=B ∩ {z | ξ z ∈ Ioc H K}
    have hS:MeasurableSet S:=hB.inter (hξ Lu)
    have zM:D K \ D H = S:=by
      ext z
      simp only [D,S,mem_diff,mem_inter_iff,mem_setOf_eq,mem_Ioc,not_and,not_le]
      tauto
    have zN:D K ∩ D H = D H :=
      inter_eq_right.mpr (fun _ hz => ⟨hz.1,hz.2.trans xo⟩)
    have BO:=measureReal_diff_add_inter (μ:=μ) (s:=D K) (hD H) (dC K)
    rw [zN,zM] at BO
    have xp:μ S = aE U t i j (dU U t i j K⁻¹ H⁻¹):=by
      change ao U t i j S = _
      rw [<- wH,Measure.map_apply (dO U t j) hS,
        jM U t i j ((dO U t j) hS)]
      rw [pF ht hH hK]
    have Eb:μ.real S = (aE U t i j).real
        (dU U t i j K⁻¹ H⁻¹):=by simp only [measureReal_def,xp]
    have h:=iE K⁻¹ H⁻¹ (inv_pos.mpr hK) (LD hH xo)
    rw [<- Eb] at h
    linarith
  intro H K hH hK
  change μ.real (D K) - μ.real (D H) = _
  rcases le_total H K with xo | GW
  · exact ub H K hH hK xo
  · rw [KY]
    linarith [ub K H hK hH GW]
set_option maxHeartbeats 2000000 in
theorem gj
    {U:Fin n -> E d} {t:ℝ} {i j:Fin n} (hU:ai U)
    (bH : -1 < ⟪U i,U j⟫_ℝ) (bI:⟪U i,U j⟫_ℝ < 1)
    (P:a4 (U i) (U j) t)
    (q2:∀ (F:E d -> ℝ≥0∞),Measurable F ->
      (∫⁻ x,F x ∂aE U t i j) =
      ENNReal.ofReal P.a⁻¹ * ∫⁻ s in Ioi (0:ℝ),
        ENNReal.ofReal s⁻¹ * ∫⁻ y:ah (U i) (U j),F (P.c6 (y,s))) :
    jl U t i j (bG U t i j):=by
  intro a b ha hab
  let T:=ah (U i) (U j)
  have hm:Module.finrank ℝ T = d - 2:=by
    simpa [Jt] using bn (hU i) (hU j) bH bI
  let S:=dU U t i j a b
  have hS:MeasurableSet S:=kV U t i j a b
  let F:E d -> ℝ≥0∞:=S.indicator 1
  have hF:Measurable F:=JE.indicator hS
  let e (s:ℝ) (y:T):E d:=P.c6 (y,s)
  let Body (s:ℝ):=da U t i j s
  let C (s:ℝ):=e s ⁻¹' Body s
  have he (s:ℝ) (y:T):e s y = (y:E d) + e s 0:=by
    simp [e,a4.c6,aX,add_assoc]
  have zO (s:ℝ):Isometry (e s):=Isometry.of_dist_eq (by
    intro y z
    rw [he s y,he s z,KV]
    rfl)
  have w6 (s:ℝ):MeasurableSet (C s) :=
    (zO s).continuous.measurable ((ke U t i j s).measurableSet)
  have ga (s:ℝ):e s '' C s = Body s:=by
    refine Kh (image_preimage_subset _ _) ?_
    intro x hx
    have hi:⟪U i,x⟫_ℝ = t:=(dv.mp hx.1).2
    have hj:⟪U j,x⟫_ℝ = t-s:=by
      have h:aj U t j x = s:=hx.2.2
      dsimp [aj] at h
      linarith
    obtain ⟨rY,GX⟩:=P.g5 (0,s)
    have Ec:⟪U j,e s 0⟫_ℝ = t-s:=by
      change t - ⟪U j,e s 0⟫_ℝ = s at GX
      linarith
    have hy:x - e s 0 ∈ T:=by
      apply aH.mpr
      simp only [Js,hi,hj,show ⟪U i,e s 0⟫_ℝ = t from rY,Ec,Ks,
        and_self]
    have hh:e s ⟨x - e s 0,hy⟩ = x:=by rw [he]; exact JO _ _
    refine ⟨⟨x - e s 0,hy⟩,?_,hh⟩
    change e s ⟨x - e s 0,hy⟩ ∈ Body s
    rwa [hh]
  have lF (s:ℝ) :
      (al (V:=E d) (d - 2)) (Body s) = volume (C s):=by
    conv_lhs => rw [<- ga s]
    rw [bT (zO s) hm]
  have dC (s:ℝ):(volume:Measure T) (C s) ≠ ⊤:=by
    have cB:C s ⊆ closedBall (0:T) (1+‖e s 0‖):=by
      intro y hy
      have GY:‖e s y‖ <= 1:=hy.2.1
      apply mem_closedBall_zero_iff.mpr
      have hbound:=KK (e s y) (e s 0)
      have Ed:e s y - e s 0 = (y:E d):=by rw [he s y,Lk]
      rw [Ed] at hbound
      exact hbound.trans (Lh GY _)
    exact measure_ne_top_of_subset cB measure_closedBall_lt_top.ne
  have Ee (s:ℝ) (hs:s ∈ Ico a b) :
      (fun y:T => F (e s y)) = (C s).indicator 1:=by
    funext y
    have hp:aj U t j (e s y) = s:=(P.g5 (y,s)).2
    have dB:e s y ∈ S ↔ y ∈ C s:=by
      change (e s y ∈ facet U t i ∧ e s y ∈ closedBall 0 1) ∧
        aj U t j (e s y) ∈ Ico a b ↔
        e s y ∈ facet U t i ∧ ‖e s y‖ <= 1 ∧ aj U t j (e s y) = s
      simp [hp,hs]
    by_cases hy:y ∈ C s
    · simp [F,indicator_of_mem (dB.mpr hy),indicator_of_mem hy]
    · simp [F,indicator_of_notMem (fun h => hy (dB.mp h)),indicator_of_notMem hy]
  have zP (s:ℝ) (hs:s ∉ Ico a b) (y:T):F (e s y) = 0:=by
    unfold F
    apply indicator_of_notMem
    intro hh
    have eh:aj U t j (e s y) ∈ Ico a b:=hh.2
    rw [show aj U t j (e s y) = s from (P.g5 (y,s)).2] at eh
    exact hs eh
  have rH :
      (∫⁻ s in Ioi (0:ℝ),ENNReal.ofReal s⁻¹ * ∫⁻ y:T,F (e s y)) =
        ∫⁻ s in Ico a b,ENNReal.ofReal s⁻¹ * volume (C s):=by
    rw [<- lintegral_indicator Kf,← lintegral_indicator Ku]
    apply lintegral_congr
    intro s
    by_cases hs:s ∈ Ico a b
    · have nQ:s ∈ Ioi (0:ℝ):=ha.trans_le hs.1
      rw [indicator_of_mem nQ,indicator_of_mem hs,Ee s hs,lintegral_indicator_one (w6 s)]
    · rw [indicator_of_notMem hs]
      by_cases h0:s ∈ Ioi (0:ℝ)
      · rw [indicator_of_mem h0]
        simp_rw [zP s hs,lintegral_zero,mul_zero]
      · rw [indicator_of_notMem h0]
  let g (s:ℝ):=bG U t i j s * s⁻¹
  have zj (s:ℝ) (hs:s ∈ Ico a b):0 <= g s:=by
    have uV:=ha.trans_le hs.1
    unfold g bG
    positivity
  have hμ:aE U t i j S =
      ∫⁻ s in Ico a b,ENNReal.ofReal (g s):=by
    rw [<- lintegral_indicator_one hS,q2 F hF]
    change ENNReal.ofReal P.a⁻¹ *
      (∫⁻ s in Ioi (0:ℝ),ENNReal.ofReal s⁻¹ * ∫⁻ y:T,F (e s y)) = _
    rw [rH,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun Ku
    intro s hs
    have uV:=ha.trans_le hs.1
    change ENNReal.ofReal P.a⁻¹ * (ENNReal.ofReal s⁻¹ * volume (C s)) = ENNReal.ofReal (g s)
    rw [<- ENNReal.ofReal_toReal (dC s),<- ENNReal.ofReal_mul (inv_nonneg.mpr uV.le),
      <- ENNReal.ofReal_mul (inv_nonneg.mpr P.a_pos.le)]
    congr 1
    simp only [g,bG,measureReal_def,← P.D9]
    change P.a⁻¹ * (s⁻¹ * (volume (C s)).toReal) =
      ((al (V:=E d) (d-2)) (Body s)).toReal / P.a * s⁻¹
    rw [lF s]
    ring
  change (aE U t i j S).toReal = _
  rw [hμ,J0 hab]
  have GZ:0 ≤ᵐ[(volume:Measure ℝ).restrict (Ico a b)] g:=by
    filter_upwards [ae_restrict_mem (μ:=volume) Ku] with s hs
    exact zj s hs
  have G0:Measurable g:=(g4 hU bH bI).mul measurable_inv
  rw [<- integral_eq_lintegral_of_nonneg_ae GZ G0.aestronglyMeasurable]
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
theorem gA
    {U:Fin n -> E d} {t:ℝ} {i j k:Fin n} (hU:ai U)
    (hinj:Function.Injective U) (hd:3 <= d) (ht:0 < t)
    (hij:i ≠ j) (bk:k ≠ i) (bC:k ≠ j)
    (bH : -1 < ⟪U i,U j⟫_ℝ) (bI:⟪U i,U j⟫_ℝ < 1)
    (wH:dw U t i j)
    (P:a4 (U i) (U j) t)
    (q2:∀ (F:E d -> ℝ≥0∞),Measurable F ->
      (∫⁻ x,F x ∂aE U t i j) =
      ENNReal.ofReal P.a⁻¹ * ∫⁻ s in Ioi (0:ℝ),
        ENNReal.ofReal s⁻¹ * ∫⁻ y:ah (U i) (U j),F (P.c6 (y,s))) :
    bL U t i j (ak d U t i j):=by
  apply m6 ht bk bC
  · exact iF ht bk bC wH
      (gj hU bH bI P q2)
  · exact n5 hd hU hinj ht hij bH bI
  · intro a b ha hb
    exact jL hU bH bI ha hb
theorem mI
    {U:Fin n -> E d} {t:ℝ} {i j k:Fin n} (hU:ai U)
    (hinj:Function.Injective U) (hd:3 <= d) (ht:0 < t)
    (hij:i ≠ j) (bk:k ≠ i) (bC:k ≠ j)
    (bH : -1 < ⟪U i,U j⟫_ℝ) (bI:⟪U i,U j⟫_ℝ < 1) :
    bL U t i j (ak d U t i j):=by
  let P:=qt (hU i) (hU j) bH bI ht
  exact gA hU hinj hd ht hij bk bC bH bI
    (mn hU ht (by omega) bH bI) P (P.ie ht)
end
end ag
namespace ag
open Set MeasureTheory Filter
open scoped Topology Interval
noncomputable section
private theorem iY {f:ℝ -> ℝ} {l u:ℝ} (mo:l <= u)
    (hf:ContinuousOn f (Icc l u)) :
    ContinuousOn (fun s => ∫ x in l..s,f x) (Icc l u):=by
  rw [<- uIcc_of_le mo]
  exact intervalIntegral.continuousOn_primitive_interval'
    (hf.intervalIntegrable_of_Icc mo) left_mem_uIcc
private theorem jN {f:ℝ -> ℝ} {l u:ℝ}
    (hf:ContinuousOn f (Icc l u)) {s:ℝ} (hs:s ∈ Ioo l u) :
    HasDerivAt (fun y => ∫ x in l..y,f x) (f s) s:=by
  apply intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
  · exact ⟨Icc l u,Icc_mem_nhds hs.1 hs.2,hf.aestronglyMeasurable measurableSet_Icc⟩
  · exact hf.continuousAt (Icc_mem_nhds hs.1 hs.2)
theorem kE {f:ℝ -> ℝ} {l u:ℝ} (mo:l < u)
    (hf:ContinuousOn f (Icc l u)) (tv:∀ s ∈ Ioo l u,0 < f s)
    (hI:0 < ∫ x in l..u,f x) :
    ∃ Q:ℝ -> ℝ,Continuous Q ∧ Q 0 = l ∧ Q 1 = u ∧
      (∀ s ∈ Icc (0:ℝ) 1,Q s ∈ Icc l u) ∧
      (∀ s ∈ Ioo (0:ℝ) 1,Q s ∈ Ioo l u ∧
        HasDerivAt Q ((∫ x in l..u,f x) / f (Q s)) s):=by
  let I:=∫ x in l..u,f x
  let F:=fun s => (∫ x in l..s,f x) / I
  have uc:ContinuousOn F (Icc l u):=(iY mo.le hf).div_const _
  have xq:F l = 0:=by simp [F]
  have xr:F u = 1:=K3 hI.ne'
  have C7 (s:ℝ) (hs:s ∈ Ioo l u):HasDerivAt F (f s / I) s :=
    (jN hf hs).div_const _
  have ud:StrictMonoOn F (Icc l u):=by
    apply strictMonoOn_of_deriv_pos (LK _ _) uc
    intro s hs
    rw [LV] at hs
    rw [(C7 s hs).deriv]
    exact div_pos (tv s hs) hI
  have C8:l ∈ Icc l u:=⟨le_rfl,mo.le⟩
  have rZ:u ∈ Icc l u:=⟨mo.le,le_rfl⟩
  have BP:BijOn F (Icc l u) (Icc (0:ℝ) 1):=by
    refine ⟨?_,ud.injOn,?_⟩
    · intro s hs
      refine ⟨?_,?_⟩
      · rw [<- xq]
        exact ud.monotoneOn C8 hs hs.1
      · rw [<- xr]
        exact ud.monotoneOn hs rZ hs.2
    · show Icc (0:ℝ) 1 ⊆ F '' Icc l u
      rw [<- xq,<- xr]
      exact intermediate_value_Icc mo.le uc
  let e:=BP.equiv F
  letI:CompactSpace (Icc l u):=isCompact_iff_compactSpace.mp isCompact_Icc
  have he:Continuous e:=(continuousOn_iff_continuous_restrict.mp uc).subtype_mk _
  let H:=he.homeoOfEquivCompactToT2
  let clip (s:ℝ):Icc (0:ℝ) 1 :=
    ⟨max 0 (min 1 s),le_max_left _ _,max_le J9 (LC _ _)⟩
  let Q (s:ℝ):ℝ:=(H.symm (clip s)).val
  have BQ:Continuous clip:=(Jm.max (Jm.min JV)).subtype_mk _
  have ve:Continuous Q:=Kp.comp (H.symm.continuous.comp BQ)
  have si (s:ℝ):Q s ∈ Icc l u:=(H.symm (clip s)).prop
  have tw (s:ℝ) (hs:s ∈ Icc (0:ℝ) 1):F (Q s) = s:=by
    have h:=congrArg Subtype.val (H.apply_symm_apply (clip s))
    change F (Q s) = max 0 (min 1 s) at h
    rwa [LR hs.2,LS hs.1] at h
  have zQ:Q 0 = l:=ud.injOn (si _) C8
    ((tw 0 ⟨le_rfl,J9⟩).trans xq.symm)
  have BR:Q 1 = u:=ud.injOn (si _) rZ
    ((tw 1 ⟨J9,le_rfl⟩).trans xr.symm)
  refine ⟨Q,ve,zQ,BR,(fun s _ => si s),?_⟩
  intro s hs
  have qv:Q s ∈ Ioo l u:=by
    have hinv:=tw s ⟨hs.1.le,hs.2.le⟩
    constructor
    · apply JQ (si s).1
      intro h
      rw [<- h,xq] at hinv
      exact hs.1.ne hinv
    · apply JQ (si s).2
      intro h
      rw [h,xr] at hinv
      exact hs.2.ne hinv.symm
  refine ⟨qv,?_⟩
  have v7:∀ᶠ v in 𝓝 s,F (Q v) = v :=
    (show ∀ᶠ v in 𝓝 s,v ∈ Icc (0:ℝ) 1 from Icc_mem_nhds hs.1 hs.2).mono
      fun v hv => tw v hv
  have kp:=(C7 (Q s) qv).of_local_left_inverse ve.continuousAt
    (div_pos (tv _ qv) hI).ne' v7
  rwa [inv_div] at kp
theorem d4
    {f g h:ℝ -> ℝ} {l₁ u₁ l₂ u₂ a b K:ℝ}
    (ha:0 < a) (hb:0 < b)
    (uW:l₁ < u₁) (uX:l₂ < u₂)
    (hf:ContinuousOn f (Icc l₁ u₁)) (hg:ContinuousOn g (Icc l₂ u₂))
    (hh:ContinuousOn h (Icc (a*l₁ + b*l₂) (a*u₁ + b*u₂)))
    (tv:∀ s ∈ Ioo l₁ u₁,0 < f s)
    (BT:∀ s ∈ Ioo l₂ u₂,0 < g s)
    (zR:0 < ∫ x in l₁..u₁,f x) (zS:0 < ∫ x in l₂..u₂,g x)
    (zT:∀ x ∈ Ioo l₁ u₁,∀ y ∈ Ioo l₂ u₂,
      K <= h (a*x + b*y) *
        (a * ((∫ t in l₁..u₁,f t) / f x) + b * ((∫ t in l₂..u₂,g t) / g y))) :
    K <= ∫ z in (a*l₁ + b*l₂)..(a*u₁ + b*u₂),h z:=by
  obtain ⟨F,uc,vL,G1,xt,BU⟩:=kE uW hf tv zR
  obtain ⟨G,Ef,G3,G4,xu,BV⟩:=kE uX hg BT zS
  let l:=a*l₁ + b*l₂
  let u:=a*u₁ + b*u₂
  let Q (s:ℝ):=a*F s + b*G s
  let H (s:ℝ):=∫ z in l..s,h z
  let P (s:ℝ):=H (Q s) - K*s
  have ve:Continuous Q:=(Jm.mul uc).add (Jm.mul Ef)
  have zU:MapsTo Q (Icc (0:ℝ) 1) (Icc l u):=by
    intro s hs
    refine ⟨Kn (Jn (xt s hs).1 ha.le)
      (Jn (xu s hs).1 hb.le),?_⟩
    exact Kn (Jn (xt s hs).2 ha.le)
      (Jn (xu s hs).2 hb.le)
  have mo:l <= u:=Kn (Jn uW.le ha.le)
    (Jn uX.le hb.le)
  have Eg:ContinuousOn P (Icc (0:ℝ) 1) :=
    ((iY mo hh).comp ve.continuousOn zU).sub
      (Jm.mul JV).continuousOn
  have xv (s:ℝ) (hs:s ∈ Ioo (0:ℝ) 1) :
      ∃ p',HasDerivAt P p' s ∧ 0 <= p':=by
    obtain ⟨zV,G5⟩:=BU s hs
    obtain ⟨zW,G6⟩:=BV s hs
    have qv:Q s ∈ Ioo l u:=by
      exact ⟨add_lt_add (KA zV.1 ha) (KA zW.1 hb),
        add_lt_add (KA zV.2 ha) (KA zW.2 hb)⟩
    have G7:=(G5.const_mul a).add (G6.const_mul b)
    have G8:=jN hh qv
    have G9:=(G8.comp s G7).sub ((Ka s).const_mul K)
    refine ⟨_,G9,?_⟩
    simp only [mul_one]
    exact sub_nonneg.mpr (zT (F s) zV (G s) zW)
  have zX:MonotoneOn P (Icc (0:ℝ) 1):=by
    apply monotoneOn_of_deriv_nonneg (LK _ _) Eg
    · intro s hs
      rw [LV] at hs
      obtain ⟨_,hd,_⟩:=xv s hs
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [LV] at hs
      obtain ⟨_,hd,hn⟩:=xv s hs
      rwa [hd.deriv]
  have p9:=zX (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,J9⟩)
    (show (1:ℝ) ∈ Icc 0 1 from ⟨J9,le_rfl⟩) J9
  have G_:Q 0 = l:=by simp [Q,vL,G3,l]
  have Ha:Q 1 = u:=by simp [Q,G1,G4,u]
  have Hb:P 0 = 0:=by simp [P,G_,H]
  have Hc:P 1 = H u - K:=by simp [P,Ha]
  rw [Hb,Hc] at p9
  exact sub_nonneg.mp p9
theorem lx (m:ℕ) {a b x y s t:ℝ}
    (ha:0 < a) (hb:0 < b) (hx:0 <= x) (hy:0 <= y) (hs:0 < s) (ht:0 < t) :
    (a*x + b*y)^(m+1) <= (a*s + b*t)^m *
      (a * x^(m+1) / s^m + b * y^(m+1) / t^m):=by
  let D:=a*s + b*t
  let A:=a*s/D
  let B:=b*t/D
  have hD:0 < D:=add_pos (mul_pos ha hs) (mul_pos hb ht)
  have hA:0 <= A:=(div_pos (mul_pos ha hs) hD).le
  have hB:0 <= B:=(div_pos (mul_pos hb ht) hD).le
  have o9:A + B = 1:=by
    dsimp [A,B]
    rw [<- add_div]
    exact K3 hD.ne'
  have Eh:A * (x/s) + B * (y/t) = (a*x+b*y)/D:=by
    dsimp only [A,B]
    field_simp [hs.ne',ht.ne',hD.ne']
  have zY:A * (x/s)^(m+1) + B * (y/t)^(m+1) =
      (a * x^(m+1) / s^m + b * y^(m+1) / t^m)/D:=by
    dsimp only [A,B]
    rw [div_pow,div_pow,K_ s,K_ t]
    field_simp [hs.ne',ht.ne',hD.ne']
  have h:=(convexOn_pow (𝕜:=ℝ) (m+1)).2 (show x/s ∈ Ici 0 from JN hx hs.le)
    (show y/t ∈ Ici 0 from JN hy ht.le) hA hB o9
  simp only [Ju] at h
  rw [Eh,zY,div_pow] at h
  calc
    _ <= (a * x^(m+1) / s^m + b * y^(m+1) / t^m)/D * D^(m+1) :=
      (Km (pow_pos hD _)).mp h
    _ = _:=by
      change _ = D^m * _
      rw [K_ D]
      field_simp [hD.ne']
def aY (m:ℕ) (rP height:ℝ):ℝ :=
  rP^m / height^(m+1)
theorem gk (m:ℕ) {a b x y s t If Ig:ℝ}
    (ha:0 < a) (hb:0 < b) (hx:0 < x) (hy:0 < y)
    (hs:0 < s) (ht:0 < t) (zR:0 < If) (zS:0 < Ig) :
    min If Ig <= aY m (a*s+b*t) (a*x+b*y) *
      (a * (If / aY m s x) + b * (Ig / aY m t y)):=by
  let X:=a*x+b*y
  let S:=a*s+b*t
  let K:=min If Ig
  let f:=aY m s x
  let g:=aY m t y
  let h:=aY m S X
  have hX:0 < X:=add_pos (mul_pos ha hx) (mul_pos hb hy)
  have hS:0 < S:=add_pos (mul_pos ha hs) (mul_pos hb ht)
  have hK:0 <= K:=le_min zR.le zS.le
  have hf:0 < f:=div_pos (pow_pos hs _) (pow_pos hx _)
  have hg:0 < g:=div_pos (pow_pos ht _) (pow_pos hy _)
  have hh:0 <= h:=JN (Ke hS.le _) (Ke hX.le _)
  have Ei:1 <= h * (a / f + b / g):=by
    change 1 <= S^m / X^(m+1) * (a / (s^m / x^(m+1)) + b / (t^m / y^(m+1)))
    rw [div_div_eq_mul_div,div_div_eq_mul_div,K4]
    apply (KD (pow_pos hX _)).mpr
    simpa only [one_mul] using lx m ha hb hx.le hy.le hs ht
  have Hd:K / f <= If / f:=J1 (LC _ _) hf.le
  have He:K / g <= Ig / g:=J1 (min_le_right _ _) hg.le
  calc
    K = K * 1:=(mul_one _).symm
    _ <= K * (h * (a/f + b/g)):=Jn Ei hK
    _ = h * (a * (K/f) + b * (K/g)):=by ring
    _ <= h * (a * (If/f) + b * (Ig/g)) :=
      Jn
        (Kn (Jn Hd ha.le) (Jn He hb.le)) hh
theorem ma (m:ℕ) {R₁ R₂ R₃:ℝ -> ℝ}
    {l₁ u₁ l₂ u₂ a b:ℝ}
    (ha:0 < a) (hb:0 < b)
    (uW:l₁ < u₁) (uX:l₂ < u₂) (tA:0 < l₁) (tB:0 < l₂)
    (zZ:ContinuousOn R₁ (Icc l₁ u₁)) (z1:ContinuousOn R₂ (Icc l₂ u₂))
    (z2:ContinuousOn R₃ (Icc (a*l₁+b*l₂) (a*u₁+b*u₂)))
    (hp₁:∀ x ∈ Ioo l₁ u₁,0 < R₁ x) (hp₂:∀ y ∈ Ioo l₂ u₂,0 < R₂ y)
    (z3:∀ x ∈ Ioo l₁ u₁,∀ y ∈ Ioo l₂ u₂,a * R₁ x + b * R₂ y <= R₃ (a*x+b*y))
    (uf:0 < ∫ x in l₁..u₁,aY m (R₁ x) x)
    (ug:0 < ∫ y in l₂..u₂,aY m (R₂ y) y) :
    min (∫ x in l₁..u₁,aY m (R₁ x) x)
        (∫ y in l₂..u₂,aY m (R₂ y) y)
      <= ∫ z in (a*l₁+b*l₂)..(a*u₁+b*u₂),aY m (R₃ z) z:=by
  have wI (R:ℝ -> ℝ) {l u:ℝ} (hl:0 < l) (hR:ContinuousOn R (Icc l u)) :
      ContinuousOn (fun z => aY m (R z) z) (Icc l u):=by
    unfold aY
    exact (hR.pow _).div (continuousOn_id.pow _) fun z hz => (pow_pos (hl.trans_le hz.1) _).ne'
  apply d4 ha hb uW uX
    (wI R₁ tA zZ) (wI R₂ tB z1)
    (wI R₃ (add_pos (mul_pos ha tA) (mul_pos hb tB)) z2)
  · exact fun x hx => div_pos (pow_pos (hp₁ x hx) _) (pow_pos (tA.trans hx.1) _)
  · exact fun y hy => div_pos (pow_pos (hp₂ y hy) _) (pow_pos (tB.trans hy.1) _)
  · exact uf
  · exact ug
  · intro x hx y hy
    have j_:=tA.trans hx.1
    have eu:=tB.trans hy.1
    have hs:=hp₁ x hx
    have ht:=hp₂ y hy
    refine (gk m ha hb j_ eu hs ht uf ug).trans ?_
    apply Jr
    · exact J1
        (Kw (KU (Jx ha.le hs.le) (Jx hb.le ht.le))
          (z3 x hx y hy) _) (Ke (KU (Jx ha.le j_.le)
            (Jx hb.le eu.le)) _)
    · have hf:0 < aY m (R₁ x) x:=div_pos (pow_pos hs _) (pow_pos j_ _)
      have hg:0 < aY m (R₂ y) y:=div_pos (pow_pos ht _) (pow_pos eu _)
      exact KU (Jx ha.le (JN uf.le hf.le))
        (Jx hb.le (JN ug.le hg.le))
section sK
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
def aN (A:Set (ℝ × V)) (x:ℝ):Set V :=
  {y | (x,y) ∈ A}
omit [NormedSpace ℝ V] in
theorem gB {A:Set (ℝ × V)} (hA:IsClosed A) (x:ℝ) :
    IsClosed (aN A x) :=
  hA.preimage (Jm.prodMk JV)
omit [NormedSpace ℝ V] in
theorem eC {A:Set (ℝ × V)} (hA:IsCompact A) (x:ℝ) :
    IsCompact (aN A x):=by
  apply (hA.image Lm).of_isClosed_subset (gB hA.isClosed x)
  exact fun y hy => ⟨(x,y),hy,rfl⟩
theorem iG {A:Set (ℝ × V)} (hA:Convex ℝ A) (x:ℝ) :
    Convex ℝ (aN A x):=by
  intro y hy z hz a b ha hb hab
  have h:=hA (show (x,y) ∈ A from hy) (show (x,z) ∈ A from hz) ha hb hab
  have hh:a • (x,y) + b • (x,z) = (x,a • y + b • z):=by
    ext
    · change a*x + b*x = x
      rw [<- add_mul,hab,one_mul]
    · rfl
  change (x,a • y + b • z) ∈ A
  rwa [hh] at h
private theorem eV {A:Set (ℝ × V)} (hA:Convex ℝ A)
    {t₀ t₁:ℝ} {y y₁:V} (hy:y ∈ interior (aN A t₀))
    (Hf:(t₁,y₁) ∈ A) (ht:t₀ ≠ t₁) :
    ∀ᶠ t in 𝓝 t₀,t ∈ uIcc t₀ t₁ -> y ∈ aN A t:=by
  let s (t:ℝ):=(t-t₀)/(t₁-t₀)
  let p (t:ℝ):=(1-s t)⁻¹ • (y - s t • y₁)
  have uV:s t₀ = 0:=by simp [s]
  have hs:Continuous s:=(JV.sub Jm).div_const _
  have hp:ContinuousAt p t₀:=by
    have hi:ContinuousAt (fun t => (1-s t)⁻¹) t₀ :=
      (Jv.sub hs.continuousAt).inv₀ (by simp [uV])
    exact hi.smul (Jv.sub (hs.continuousAt.smul Jv))
  have sZ:p t₀ = y:=by simp [p,uV]
  have Hg:∀ᶠ t in 𝓝 t₀,p t ∈ interior (aN A t₀) :=
    hp.eventually_mem (isOpen_interior.mem_nhds (by rwa [sZ]))
  have Hh:∀ᶠ t in 𝓝 t₀,s t < 1 :=
    hs.continuousAt.eventually_lt Jv (by rw [uV]; exact J8)
  filter_upwards [Hg,Hh] with t Hi sj pP
  rw [<- segment_eq_uIcc (𝕜:=ℝ)] at pP
  obtain ⟨a,b,ha,hb,hab,heq⟩:=pP
  simp only [Ju] at heq
  have xw:b = s t:=by
    apply (Lv (sub_ne_zero.mpr ht.symm)).mpr
    linear_combination heq - t₀ * hab
  have xx:a = 1-s t:=by linarith only [hab,xw]
  have BW:a ≠ 0:=(lt_of_lt_of_eq (sub_pos.mpr sj) xx.symm).ne'
  have ui:a • (t₀,p t) + b • (t₁,y₁) = (t,y):=by
    ext
    · exact heq
    · change a • p t + b • y₁ = y
      change a • ((1-s t)⁻¹ • (y - s t • y₁)) + b • y₁ = y
      rw [<- xx,JH,J_ BW,Kt,<- xw,JO]
  have qn:p t ∈ aN A t₀:=KQ Hi
  change (t,y) ∈ A
  rw [<- ui]
  exact hA qn Hf ha hb hab
private theorem iH {A:Set (ℝ × V)} (hA:Convex ℝ A)
    {l u t₀:ℝ} {yl yu y:V} (hl:(l,yl) ∈ A) (hu:(u,yu) ∈ A)
    (tO:t₀ ∈ Icc l u) (hy:y ∈ interior (aN A t₀)) :
    ∀ᶠ t in 𝓝[Icc l u] t₀,y ∈ aN A t:=by
  have qn:∀ᶠ t in 𝓝 t₀,t ∈ uIcc t₀ l -> y ∈ aN A t:=by
    by_cases h:t₀ = l
    · subst l
      exact Eventually.of_forall fun t ht => (by simpa using ht:t = t₀).symm ▸ KQ hy
    · exact eV hA hy hl h
  have tQ:∀ᶠ t in 𝓝 t₀,t ∈ uIcc t₀ u -> y ∈ aN A t:=by
    by_cases h:t₀ = u
    · subst u
      exact Eventually.of_forall fun t ht => (by simpa using ht:t = t₀).symm ▸ KQ hy
    · exact eV hA hy hu h
  filter_upwards [qn.filter_mono Jz,tQ.filter_mono Jz,
    J5 (a:=t₀) (s:=Icc l u)] with t ky Hj ht
  rcases le_total t t₀ with h | h
  · apply ky
    rw [uIcc_of_ge tO.1]
    exact ⟨ht.1,h⟩
  · apply Hj
    rw [uIcc_of_le tO.2]
    exact ⟨h,ht.2⟩
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
set_option maxHeartbeats 1200000 in
theorem ja (μ:Measure V) [μ.IsAddHaarMeasure]
    {A:Set (ℝ × V)} (dj:IsCompact A) (fL:Convex ℝ A)
    {l u:ℝ} {yl yu:V} (hl:(l,yl) ∈ A) (hu:(u,yu) ∈ A) :
    ContinuousOn (fun t => μ.real (aN A t)) (Icc l u):=by
  classical
  intro t₀ tO
  let K:=Prod.snd '' A
  let I (t:ℝ):=(aN A t).indicator (1:V -> ℝ)
  let J:=K.indicator (1:V -> ℝ)
  have hK:IsCompact K:=dj.image Lm
  have C9 (t:ℝ):MeasurableSet (aN A t) :=
    (gB dj.isClosed t).measurableSet
  have hI (t:ℝ):∫ y,I t y ∂μ = μ.real (aN A t) :=
    integral_indicator_one (C9 t)
  have hJ:Integrable J μ:=(integrableOn_const hK.measure_ne_top).integrable_indicator
    hK.isClosed.measurableSet
  have Hk (t:ℝ) (y:V):‖I t y‖ <= J y:=by
    by_cases hm:y ∈ aN A t
    · have hk:y ∈ K:=⟨(t,y),hm,rfl⟩
      simp [I,J,hm,hk]
    · by_cases hk:y ∈ K <;> simp [I,J,hm,hk]
  have iw:μ (frontier (aN A t₀)) = 0 :=
    (iG fL t₀).addHaar_frontier μ
  have kT:∀ᵐ y ∂μ,Tendsto (fun t => I t y) (𝓝[Icc l u] t₀) (𝓝 (I t₀ y)):=by
    have yC:∀ᵐ y ∂μ,y ∉ frontier (aN A t₀):=by
      rw [ae_iff]
      simpa only [not_not,setOf_mem_eq] using iw
    filter_upwards [yC] with y hy
    apply KC.congr'
    by_cases xA:y ∈ aN A t₀
    · have vR:y ∈ interior (aN A t₀):=by
        by_contra vR
        exact hy ⟨LI xA,vR⟩
      filter_upwards [iH fL hl hu tO vR] with t ht
      simp [I,xA,ht]
    · have vA:IsClosed {t:ℝ | y ∈ aN A t} :=
        dj.isClosed.preimage (JV.prodMk Jm)
      have Hl:∀ᶠ t in 𝓝 t₀,y ∉ aN A t:=vA.isOpen_compl.mem_nhds xA
      filter_upwards [Hl.filter_mono (show 𝓝[Icc l u] t₀ <= 𝓝 t₀ from Jz)] with t ht
      simp [I,xA,ht]
  have h:=tendsto_integral_filter_of_dominated_convergence (F:=I) J
    (Eventually.of_forall fun t => stronglyMeasurable_one.indicator (C9 t) |>.aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall (Hk t)) hJ kT
  simpa only [ContinuousWithinAt,hI] using h
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem nJ {A:Set (ℝ × V)} (fL:Convex ℝ A)
    (rF:(interior A).Nonempty) {l u:ℝ} {yl yu:V}
    (hl:(l,yl) ∈ A) (hu:(u,yu) ∈ A) {t:ℝ} (ht:t ∈ Ioo l u) :
    (interior (aN A t)).Nonempty:=by
  obtain ⟨⟨s,x⟩,hs⟩:=rF
  have h:∃ y:V,(t,y) ∈ interior A:=by
    rcases lt_trichotomy s t with sj | sj | sj
    · obtain ⟨a,b,ha,hb,hab,heq⟩ :=
        (Convex.mem_Ioo (sj.trans ht.2)).mp ⟨sj,ht.2⟩
      have dB:a • (s,x) + b • (u,yu) ∈ interior A :=
        fL.openSegment_interior_self_subset_interior hs hu ⟨a,b,ha,hb,hab,rfl⟩
      refine ⟨a • x + b • yu,?_⟩
      have sM:a • (s,x) + b • (u,yu) = (t,(a • x + b • yu)) :=
        Prod.ext heq rfl
      rwa [sM] at dB
    · exact ⟨x,sj ▸ hs⟩
    · obtain ⟨a,b,ha,hb,hab,heq⟩ :=
        (Convex.mem_Ioo (ht.1.trans sj)).mp ⟨ht.1,sj⟩
      have dB:a • (l,yl) + b • (s,x) ∈ interior A :=
        fL.openSegment_self_interior_subset_interior hl hs ⟨a,b,ha,hb,hab,rfl⟩
      refine ⟨a • yl + b • x,?_⟩
      have sM:a • (l,yl) + b • (s,x) = (t,(a • yl + b • x)) :=
        Prod.ext heq rfl
      rwa [sM] at dB
  obtain ⟨y,hy⟩:=h
  refine ⟨y,mem_interior_iff_mem_nhds.mpr ?_⟩
  have BX:IsOpen ((fun z:V => (t,z)) ⁻¹' interior A) :=
    isOpen_interior.preimage (Jm.prodMk JV)
  exact mem_of_superset (BX.mem_nhds hy) (fun w hz => by
    change (t,w) ∈ A
    exact KQ hz)
theorem eB (μ:Measure V) [μ.IsAddHaarMeasure]
    {A:Set (ℝ × V)} (hA:IsCompact A) {l u:ℝ} (mo:l <= u)
    (xB:∀ p ∈ A,p.1 ∈ Icc l u) {w:ℝ -> ℝ}
    (hw:ContinuousOn w (Icc l u)) :
    ∫ p in A,w p.1 ∂((volume:Measure ℝ).prod μ) =
      ∫ t in l..u,w t * μ.real (aN A t):=by
  classical
  have Hm:ContinuousOn (fun p:ℝ × V => w p.1) A :=
    hw.comp KW.continuousOn xB
  have hi:Integrable (A.indicator (fun p:ℝ × V => w p.1)) ((volume:Measure ℝ).prod μ) :=
    (Hm.integrableOn_compact hA).integrable_indicator hA.measurableSet
  rw [<- integral_indicator hA.measurableSet,integral_prod _ hi]
  have p8 (t:ℝ) :
      (∫ y,A.indicator (fun p:ℝ × V => w p.1) (t,y) ∂μ) =
        w t * μ.real (aN A t):=by
    have hf:(fun y => A.indicator (fun p:ℝ × V => w p.1) (t,y)) =
        (aN A t).indicator (fun _ => w t):=by
      ext y
      by_cases hy:(t,y) ∈ A <;> simp [aN,hy]
    rw [hf,integral_indicator_const _ (gB hA.isClosed t).measurableSet]
    exact JU _ _
  simp_rw [p8]
  rw [J0 mo,<- integral_Icc_eq_integral_Ioc,
    <- integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht:t ∈ Icc l u
  · simp [ht]
  have Ej:aN A t = ∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun y hy => ht (xB (t,y) hy)
  simp [ht,Ej]
theorem oT (m:ℕ) {R₁ R₂ R₃:ℝ -> ℝ}
    {l₁ u₁ l₂ u₂ a b:ℝ}
    (ha:0 < a) (hb:0 < b) (hab:a+b=1) (uW:l₁ < u₁) (uX:l₂ < u₂)
    (zZ:ContinuousOn R₁ (Icc l₁ u₁)) (z1:ContinuousOn R₂ (Icc l₂ u₂))
    (z2:ContinuousOn R₃ (Icc (a*l₁+b*l₂) (a*u₁+b*u₂)))
    (hp₁:∀ x ∈ Ioo l₁ u₁,0 < R₁ x) (hp₂:∀ y ∈ Ioo l₂ u₂,0 < R₂ y)
    (z3:∀ x ∈ Ioo l₁ u₁,∀ y ∈ Ioo l₂ u₂,a * R₁ x + b * R₂ y <= R₃ (a*x+b*y))
    (uf:0 < ∫ x in l₁..u₁,R₁ x ^ m) (ug:0 < ∫ y in l₂..u₂,R₂ y ^ m) :
    min (∫ x in l₁..u₁,R₁ x ^ m) (∫ y in l₂..u₂,R₂ y ^ m)
      <= ∫ z in (a*l₁+b*l₂)..(a*u₁+b*u₂),R₃ z ^ m:=by
  apply d4 ha hb uW uX
    (zZ.pow m) (z1.pow m) (z2.pow m)
  · exact fun x hx => pow_pos (hp₁ x hx) _
  · exact fun y hy => pow_pos (hp₂ y hy) _
  · exact uf
  · exact ug
  · intro x hx y hy
    have hs:=hp₁ x hx
    have ht:=hp₂ y hy
    have tC:=gk m (x:=1) (y:=1)
      ha hb J8 J8 hs ht uf ug
    simp only [aY,one_pow,div_one,mul_one,hab] at tC
    refine tC.trans ?_
    apply Jr
    · exact Kw (KU (Jx ha.le hs.le) (Jx hb.le ht.le))
        (z3 x hx y hy) _
    · exact KU (Jx ha.le (JN uf.le (Ke hs.le _)))
        (Jx hb.le (JN ug.le (Ke ht.le _)))
end sK
section vS
open scoped Pointwise ENNReal NNReal
open MeasureTheory.Measure
variable {W:Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
def a2 (a b:ℝ) (A B:Set W):Set W:=a • A + b • B
theorem a0 {a b:ℝ} {A B:Set W} {z:W} :
    z ∈ a2 a b A B ↔ ∃ x ∈ A,∃ y ∈ B,z = a • x + b • y:=by
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,he⟩
    exact ⟨x,hx,y,hy,he.symm⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
theorem d0 {a b:ℝ} {A B:Set W}
    (hA:IsCompact A) (hB:IsCompact B) :
    IsCompact (a2 a b A B):=by
  have h:=(hA.prod hB).image (f:=fun p:W × W => a • p.1 + b • p.2)
    ((KW.const_smul a).add (Lm.const_smul b))
  convert h using 1
  ext z
  constructor
  · intro dB
    obtain ⟨x,hx,y,hy,hz⟩:=a0.mp dB
    exact ⟨(x,y),⟨hx,hy⟩,hz.symm⟩
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact a0.mpr ⟨x,hx,y,hy,rfl⟩
theorem pG {a b:ℝ} {A B:Set W}
    (hA:Convex ℝ A) (hB:Convex ℝ B) :
    Convex ℝ (a2 a b A B):=(hA.smul a).add (hB.smul b)
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
def bZ (μ:Measure V):Prop :=
  let m:ℝ:=Module.finrank ℝ V
  ∀ A B:Set V,IsCompact A -> IsCompact B -> Convex ℝ A -> Convex ℝ B ->
    0 < μ.real A -> 0 < μ.real B ->
    ∀ a b:ℝ,0 < a -> 0 < b -> a+b=1 ->
      a * μ.real A ^ m⁻¹ + b * μ.real B ^ m⁻¹ <= (μ.real (a2 a b A B)) ^ m⁻¹
structure dP (A:Set (ℝ × V)) where
  lower:ℝ
  upper:ℝ
  n6:V
  n7:V
  ig:(lower,n6) ∈ A
  upper_mem:(upper,n7) ∈ A
  bounds:∀ p ∈ A,p.1 ∈ Icc lower upper
omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem mq {A:Set (ℝ × V)} (hA:IsCompact A) (rG:A.Nonempty) :
    Nonempty (dP A):=by
  obtain ⟨⟨l,yl⟩,hl,cR⟩:=hA.exists_isMinOn rG KW.continuousOn
  obtain ⟨⟨u,yu⟩,hu,qg⟩:=hA.exists_isMaxOn rG KW.continuousOn
  exact ⟨⟨l,u,yl,yu,hl,hu,fun p hp => ⟨cR hp,qg hp⟩⟩⟩
omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem dP.le {A:Set (ℝ × V)} (H:dP A):H.lower <= H.upper :=
  (H.bounds _ H.ig).2
def dP.mix {A B:Set (ℝ × V)} (H:dP A) (J:dP B)
    {a b:ℝ} (ha:0 <= a) (hb:0 <= b) :
    dP (a2 a b A B) where
  lower:=a*H.lower + b*J.lower
  upper:=a*H.upper + b*J.upper
  n6:=a • H.n6 + b • J.n6
  n7:=a • H.n7 + b • J.n7
  ig:=a0.mpr ⟨_,H.ig,_,J.ig,rfl⟩
  upper_mem:=a0.mpr ⟨_,H.upper_mem,_,J.upper_mem,rfl⟩
  bounds:=by
    rintro p hp
    obtain ⟨x,hx,y,hy,rfl⟩:=a0.mp hp
    have h₁:=H.bounds x hx
    have h₂:=J.bounds y hy
    exact ⟨Kn (Jn h₁.1 ha) (Jn h₂.1 hb),
      Kn (Jn h₁.2 ha) (Jn h₂.2 hb)⟩
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem jO {A B:Set (ℝ × V)} {a b x y:ℝ} :
    a2 a b (aN A x) (aN B y) ⊆
      aN (a2 a b A B) (a*x+b*y):=by
  intro z hz
  obtain ⟨p,hp,q,hq,rfl⟩:=a0.mp hz
  apply a0.mpr
  exact ⟨(x,p),hp,(y,q),hq,rfl⟩
def cI (m:ℕ) (dJ:Bool) (x:ℝ):ℝ :=
  if dJ then (x^(m+1))⁻¹ else 1
set_option maxHeartbeats 2000000 in
theorem fC (μ:Measure V) [μ.IsAddHaarMeasure]
    (um:bZ μ) (hm:Module.finrank ℝ V ≠ 0)
    (dJ:Bool)
    {A B:Set (ℝ × V)} (dj:IsCompact A) (gJ:IsCompact B)
    (fL:Convex ℝ A) (kF:Convex ℝ B)
    (rF:(interior A).Nonempty) (s8:(interior B).Nonempty)
    (Hn:dJ = true -> ∀ p ∈ A,0 < p.1)
    (Ho:dJ = true -> ∀ p ∈ B,0 < p.1)
    {a b:ℝ} (ha:0 < a) (hb:0 < b) (hab:a+b=1)
    (uo:0 < ∫ p in A,cI (Module.finrank ℝ V) dJ p.1 ∂((volume:Measure ℝ).prod μ))
    (uq:0 < ∫ p in B,cI (Module.finrank ℝ V) dJ p.1 ∂((volume:Measure ℝ).prod μ)) :
    min (∫ p in A,cI (Module.finrank ℝ V) dJ p.1 ∂((volume:Measure ℝ).prod μ))
      (∫ p in B,cI (Module.finrank ℝ V) dJ p.1 ∂((volume:Measure ℝ).prod μ))
      <= ∫ p in a2 a b A B,cI (Module.finrank ℝ V) dJ p.1
            ∂((volume:Measure ℝ).prod μ):=by
  let m:=Module.finrank ℝ V
  let Q:=a2 a b A B
  have xC:IsCompact Q:=d0 dj gJ
  have C_:Convex ℝ Q:=pG fL kF
  obtain ⟨H⟩:=mq dj (rF.mono KQ)
  obtain ⟨J⟩:=mq gJ (s8.mono KQ)
  let M:=H.mix J ha.le hb.le
  let w:=cI m dJ
  let R (C:Set (ℝ × V)) (x:ℝ):=(μ.real (aN C x)) ^ ((m:ℝ)⁻¹)
  have hc {C:Set (ℝ × V)} (oB:IsCompact C) (vC:Convex ℝ C)
      (L:dP C):ContinuousOn (R C) (Icc L.lower L.upper) :=
    (ja μ oB vC L.ig L.upper_mem).rpow_const
      (fun _ _ => Or.inr (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have mr:m ≠ 0:=hm
  have hR {C:Set (ℝ × V)} (x:ℝ) :
      R C x ^ m = μ.real (aN C x) :=
    Real.rpow_inv_natCast_pow measureReal_nonneg mr
  have wJ {C:Set (ℝ × V)} (L:dP C)
      (hp:dJ = true -> 0 < L.lower):ContinuousOn w (Icc L.lower L.upper):=by
    cases dJ
    · exact continuousOn_const
    · exact (continuousOn_id.pow _).inv₀ (fun x hx => (pow_pos ((hp rfl).trans_le hx.1) _).ne')
  have z5:dJ = true -> 0 < H.lower:=fun hc => Hn hc _ H.ig
  have z6:dJ = true -> 0 < J.lower:=fun hc => Ho hc _ J.ig
  have Hp:dJ = true -> 0 < M.lower:=fun hc =>
    add_pos (mul_pos ha (z5 hc)) (mul_pos hb (z6 hc))
  have xD:=eB μ dj H.le H.bounds (wJ H z5)
  have xE:=eB μ gJ J.le J.bounds (wJ J z6)
  have qv:=eB μ xC M.le M.bounds (wJ M Hp)
  rw [xD] at uo
  rw [xE] at uq
  have Da:H.lower < H.upper:=JQ H.le (by
    intro heq
    rw [heq,intervalIntegral.integral_same] at uo
    exact (lt_irrefl 0) uo)
  have Db:J.lower < J.upper:=JQ J.le (by
    intro heq
    rw [heq,intervalIntegral.integral_same] at uq
    exact (lt_irrefl 0) uq)
  have hPos {C:Set (ℝ × V)} (oB:IsCompact C) (vC:Convex ℝ C)
      (Hq:(interior C).Nonempty) (L:dP C) :
      ∀ x ∈ Ioo L.lower L.upper,0 < μ.real (aN C x):=by
    intro x hx
    exact ENNReal.toReal_pos (measure_pos_of_nonempty_interior μ
      (nJ vC Hq L.ig L.upper_mem hx)).ne'
        (eC oB x).measure_ne_top
  have z7:∀ x ∈ Ioo H.lower H.upper,∀ y ∈ Ioo J.lower J.upper,
      a * R A x + b * R B y <= R Q (a*x+b*y):=by
    intro x hx y hy
    have h:=um (aN A x) (aN B y)
      (eC dj _) (eC gJ _)
      (iG fL _) (iG kF _)
      (hPos dj fL rF H x hx) (hPos gJ kF s8 J y hy) a b ha hb hab
    exact h.trans (Real.rpow_le_rpow measureReal_nonneg
      (measureReal_mono jO
        (eC xC (a*x+b*y)).measure_ne_top)
      (inv_nonneg.mpr (Nat.cast_nonneg _)))
  rw [xD,xE,qv]
  cases dJ
  · simp only [w,cI,Bool.false_eq_true,LP,one_mul] at uo uq ⊢
    have dC:=oT m ha hb hab Da Db
      (hc dj fL H) (hc gJ kF J) (hc xC C_ M)
      (fun x hx => Real.rpow_pos_of_pos (hPos dj fL rF H x hx) _)
      (fun y hy => Real.rpow_pos_of_pos (hPos gJ kF s8 J y hy) _) z7
      (by simpa only [hR] using uo) (by simpa only [hR] using uq)
    simp only [hR] at dC
    exact dC
  · simp only [w,cI,if_true,<- JR] at uo uq ⊢
    have dC:=ma m ha hb Da Db
      (z5 rfl) (z6 rfl) (hc dj fL H) (hc gJ kF J) (hc xC C_ M)
      (fun x hx => Real.rpow_pos_of_pos (hPos dj fL rF H x hx) _)
      (fun y hy => Real.rpow_pos_of_pos (hPos gJ kF s8 J y hy) _) z7
      (by simpa only [aY,hR] using uo)
      (by simpa only [aY,hR] using uq)
    simp only [aY,hR] at dC
    exact dC
theorem d5 (μ:Measure V) [μ.IsAddHaarMeasure]
    {A:Set V} (fL:Convex ℝ A) (hA:0 < μ.real A) :
    (interior A).Nonempty:=by
  by_contra hn
  have he:interior A = ∅:=not_nonempty_iff_eq_empty.mp hn
  have cB:A ⊆ frontier A:=by
    rw [frontier,he,diff_empty]
    exact LI
  have hm:=measure_mono_null cB (fL.addHaar_frontier μ)
  simp [measureReal_def,hm] at hA
def lS (μ:Measure V):Prop :=
  ∀ A B:Set V,IsCompact A -> IsCompact B -> Convex ℝ A -> Convex ℝ B ->
    0 < μ.real A -> 0 < μ.real B ->
    ∀ a b:ℝ,0 < a -> 0 < b -> a+b=1 ->
      min (μ.real A) (μ.real B) <= μ.real (a2 a b A B)
theorem n8 (μ:Measure V) [μ.IsAddHaarMeasure]
    (um:bZ μ) (hm:Module.finrank ℝ V ≠ 0) :
    lS ((volume:Measure ℝ).prod μ):=by
  intro A B dj gJ fL kF Dc Dd a b ha hb hab
  let ν:=(volume:Measure ℝ).prod μ
  have rF:=d5 ν fL Dc
  have s8:=d5 ν kF Dd
  have uY (C:Set (ℝ × V)) :
      ∫ p in C,cI (Module.finrank ℝ V) false p.1 ∂ν = ν.real C:=by
    simp [cI]
  have h:=fC μ um hm false dj gJ fL kF
    rF s8 (by simp) (by simp) ha hb hab ((uY A).symm ▸ Dc) ((uY B).symm ▸ Dd)
  dsimp only [ν] at uY
  simpa only [uY] using h
theorem g7 (μ:Measure V) [μ.IsAddHaarMeasure]
    {r:ℝ} (hr:0 <= r) (A:Set V) :
    μ.real (r • A) = r^(Module.finrank ℝ V) * μ.real A:=by
  rw [measureReal_def,addHaar_smul,ENNReal.toReal_mul,JW (Ke hr _),
    ENNReal.toReal_ofReal (Ke hr _),<- measureReal_def]
set_option maxHeartbeats 1500000 in
theorem oG (μ:Measure V) [μ.IsAddHaarMeasure]
    (hm:Module.finrank ℝ V ≠ 0) (Ek:lS μ) :
    bZ μ:=by
  intro A B dj gJ fL kF hA hB a b ha hb _
  let m:=Module.finrank ℝ V
  let α:=μ.real A ^ ((m:ℝ)⁻¹)
  let β:=μ.real B ^ ((m:ℝ)⁻¹)
  let D:=a*α + b*β
  let a':=a*α/D
  let b':=b*β/D
  have mr:m ≠ 0:=hm
  have hα:0 < α:=Real.rpow_pos_of_pos hA _
  have hβ:0 < β:=Real.rpow_pos_of_pos hB _
  have hD:0 < D:=add_pos (mul_pos ha hα) (mul_pos hb hβ)
  have ou:0 < a':=div_pos (mul_pos ha hα) hD
  have pU:0 < b':=div_pos (mul_pos hb hβ) hD
  have wa:a'+b'=1:=by
    change a*α/D + b*β/D = 1
    rw [<- add_div]
    exact K3 hD.ne'
  have Hr:α ^ m = μ.real A:=Real.rpow_inv_natCast_pow hA.le mr
  have Hs:β ^ m = μ.real B:=Real.rpow_inv_natCast_pow hB.le mr
  have rG:μ.real (α⁻¹ • A) = 1:=by
    rw [g7 μ (inv_nonneg.mpr hα.le)]
    change (α⁻¹)^m * μ.real A = 1
    rw [inv_pow,Hr,JA hA.ne']
  have xF:μ.real (β⁻¹ • B) = 1:=by
    rw [g7 μ (inv_nonneg.mpr hβ.le)]
    change (β⁻¹)^m * μ.real B = 1
    rw [inv_pow,Hs,JA hB.ne']
  have hs:min (μ.real (α⁻¹ • A)) (μ.real (β⁻¹ • B)) <=
      μ.real (a2 a' b' (α⁻¹ • A) (β⁻¹ • B)) :=
    Ek _ _ (dj.smul _) (gJ.smul _) (fL.smul _) (kF.smul _)
      (rG.symm ▸ J8) (xF.symm ▸ J8) a' b' ou pU wa
  have hp (x y:V):a' • (α⁻¹ • x) + b' • (β⁻¹ • y) =
      D⁻¹ • (a • x + b • y):=by
    simp only [K9,JH]
    have Ht:a'*α⁻¹ = D⁻¹*a:=by
      dsimp only [a']
      field_simp [hD.ne',hα.ne']
    have Hu:b'*β⁻¹ = D⁻¹*b:=by
      dsimp only [b']
      field_simp [hD.ne',hβ.ne']
    rw [Ht,Hu]
  have El:a2 a' b' (α⁻¹ • A) (β⁻¹ • B) =
      D⁻¹ • a2 a b A B:=by
    ext z
    constructor
    · intro hz
      obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩:=a0.mp hz
      exact ⟨a • x + b • y,a0.mpr ⟨x,hx,y,hy,rfl⟩,(hp x y).symm⟩
    · rintro ⟨zz,hz,rfl⟩
      obtain ⟨x,hx,y,hy,rfl⟩:=a0.mp hz
      exact a0.mpr ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,(hp x y).symm⟩
  rw [rG,xF,min_self,El,g7 μ (inv_nonneg.mpr hD.le)] at hs
  change 1 <= (D⁻¹)^m * μ.real (a2 a b A B) at hs
  rw [inv_pow,<- JR] at hs
  have hr:D^m <= μ.real (a2 a b A B) :=
    (one_mul _).symm.trans_le ((KD (pow_pos hD _)).mp hs)
  change D <= (μ.real (a2 a b A B)) ^ ((m:ℝ)⁻¹)
  rw [<- Real.pow_rpow_inv_natCast hD.le mr]
  exact Real.rpow_le_rpow (Ke hD.le _) hr (inv_nonneg.mpr (Nat.cast_nonneg _))
theorem pH (μ:Measure V) [μ.IsAddHaarMeasure]
    (um:bZ μ) (hm:Module.finrank ℝ V ≠ 0) :
    bZ ((volume:Measure ℝ).prod μ):=by
  apply oG
  · simp [Module.finrank_prod]
  · exact n8 μ um hm
variable {V':Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [FiniteDimensional ℝ V'] [MeasurableSpace V'] [BorelSpace V']
omit [FiniteDimensional ℝ V] [BorelSpace V] [FiniteDimensional ℝ V'] in
theorem dT {μ:Measure V} {ν:Measure V'}
    (e:V ≃L[ℝ] V') (he:MeasurePreserving e μ ν) (h:bZ ν) :
    bZ μ:=by
  intro A B dj gJ fL kF hA hB a b ha hb hab
  have qh (K:Set V) (hK:IsCompact K):ν.real (e '' K) = μ.real K:=by
    rw [measureReal_def,measureReal_def,<- he.map_eq,
      Measure.map_apply he.measurable (hK.image e.continuous).measurableSet,
      e.injective.preimage_image]
  have heq:a2 a b (e '' A) (e '' B) = e '' a2 a b A B:=by
    ext z
    constructor
    · intro hz
      obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩:=a0.mp hz
      exact ⟨_,a0.mpr ⟨x,hx,y,hy,rfl⟩,by simp⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨x,hx,y,hy,rfl⟩:=a0.mp hz
      exact a0.mpr ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,by simp⟩
  have hr:=h (e '' A) (e '' B) (dj.image e.continuous) (gJ.image e.continuous)
    (fL.linear_image e.toLinearMap) (kF.linear_image e.toLinearMap)
    (by rwa [qh A dj]) (by rwa [qh B gJ]) a b ha hb hab
  change a * ν.real (e '' A) ^ ((Module.finrank ℝ V':ℝ)⁻¹) +
    b * ν.real (e '' B) ^ ((Module.finrank ℝ V':ℝ)⁻¹) <=
      ν.real (a2 a b (e '' A) (e '' B)) ^ ((Module.finrank ℝ V':ℝ)⁻¹) at hr
  rw [heq,qh A dj,qh B gJ,qh _ (d0 dj gJ),
    <- e.toLinearEquiv.finrank_eq] at hr
  exact hr
private theorem kg {A:Set ℝ} (dj:IsCompact A) (fL:Convex ℝ A)
    (rG:A.Nonempty):∃ l u,l <= u ∧ A = Icc l u:=by
  obtain ⟨l,hl,cR⟩:=dj.exists_isMinOn rG JV.continuousOn
  obtain ⟨u,hu,qg⟩:=dj.exists_isMaxOn rG JV.continuousOn
  have mo:l <= u:=cR hu
  refine ⟨l,u,mo,Kh (fun x hx => ⟨cR hx,qg hx⟩) ?_⟩
  rw [<- segment_eq_Icc mo]
  exact fL.segment_subset hl hu
theorem pI:bZ (volume:Measure ℝ):=by
  intro A B dj gJ fL kF hA hB a b ha hb _
  have rG:A.Nonempty:=by
    by_contra hn
    simp [not_nonempty_iff_eq_empty.mp hn] at hA
  have xF:B.Nonempty:=by
    by_contra hn
    simp [not_nonempty_iff_eq_empty.mp hn] at hB
  obtain ⟨l,u,mo,rfl⟩:=kg dj fL rG
  obtain ⟨l',u',wL,rfl⟩:=kg gJ kF xF
  have sn:a*l+b*l' <= a*u+b*u' :=
    Kn (Jn mo ha.le) (Jn wL hb.le)
  have hs:Icc (a*l+b*l') (a*u+b*u') ⊆ a2 a b (Icc l u) (Icc l' u'):=by
    intro t ht
    obtain ⟨c,d,hc,hd,De,pP⟩:=(Convex.mem_Icc sn).mp ht
    refine a0.mpr ⟨c*l+d*u,?_,c*l'+d*u',?_,?_⟩
    · exact (Convex.mem_Icc mo).mpr ⟨c,d,hc,hd,De,rfl⟩
    · exact (Convex.mem_Icc wL).mpr ⟨c,d,hc,hd,De,rfl⟩
    · simp only [Ju]
      linear_combination -pP
  have hv:=measureReal_mono (μ:=(volume:Measure ℝ)) hs
    (d0 dj gJ).measure_ne_top
  rw [Real.volume_real_Icc_of_le sn] at hv
  simp only [Module.finrank_self,Nat.cast_one,inv_one,Real.rpow_one,
    Real.volume_real_Icc_of_le mo,Real.volume_real_Icc_of_le wL]
  exact le_of_eq (by ring) |>.trans hv
private def m8 (m:ℕ):(Fin (m+1) -> ℝ) ≃ₗ[ℝ] ℝ × (Fin m -> ℝ) :=
  { toEquiv:=(MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0:Fin (m+1))).toEquiv
    map_add':=fun _ _ => rfl
    map_smul':=fun _ _ => rfl }
theorem m9 (m:ℕ) (hm:m ≠ 0) :
    bZ (volume:Measure (Fin m -> ℝ)):=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hm
  induction k with
  | zero =>
    exact dT
      (LinearEquiv.funUnique (Fin 1) ℝ ℝ).toContinuousLinearEquiv
      (volume_preserving_funUnique (Fin 1) ℝ) pI
  | succ k ih =>
    have lH:bZ ((volume:Measure ℝ).prod (volume:Measure (Fin (k+1) -> ℝ))) :=
      pH _ (ih (Nat.succ_ne_zero _)) (by simp [Module.finrank_fintype_fun_eq_card])
    have Hv:MeasurePreserving (m8 (k+1)).toContinuousLinearEquiv
        (volume:Measure (Fin ((k+1)+1) -> ℝ))
        ((volume:Measure ℝ).prod (volume:Measure (Fin (k+1) -> ℝ))) :=
      volume_preserving_piFinSuccAbove (fun _:Fin ((k+1)+1) => ℝ) (0:Fin ((k+1)+1))
    exact dT (m8 (k+1)).toContinuousLinearEquiv
      Hv lH
theorem lT {ν:Measure V} (h:bZ ν)
    {c:ℝ≥0} (hc:0 < c) :
    bZ (c • ν):=by
  intro A B dj gJ fL kF hA hB a b ha hb hab
  have hc':(0:ℝ) < c:=hc
  simp only [measureReal_nnreal_smul_apply] at hA hB
  have Em:=KH hA hc'.le
  have En:=KH hB hc'.le
  have hp:=h A B dj gJ fL kF Em En a b ha hb hab
  let m:=(Module.finrank ℝ V:ℝ)
  simp only [measureReal_nnreal_smul_apply,Real.mul_rpow hc'.le measureReal_nonneg]
  have hm:=Jn hp (Real.rpow_nonneg hc'.le m⁻¹)
  change (c:ℝ)^m⁻¹ * (a * ν.real A ^ m⁻¹ + b * ν.real B ^ m⁻¹) <=
    (c:ℝ)^m⁻¹ * ν.real (a2 a b A B) ^ m⁻¹ at hm
  calc
    _ = (c:ℝ)^m⁻¹ * (a * ν.real A ^ m⁻¹ + b * ν.real B ^ m⁻¹):=by ring
    _ <= _:=hm
theorem n9 (μ:Measure V) [μ.IsAddHaarMeasure]
    (hm:Module.finrank ℝ V ≠ 0):bZ μ:=by
  let m:=Module.finrank ℝ V
  let W:=Fin m -> ℝ
  let e:V ≃L[ℝ] W:=(LinearEquiv.ofFinrankEq _ _ (by
    simp [W,m,Module.finrank_fintype_fun_eq_card])).toContinuousLinearEquiv
  let ν:Measure W:=volume
  let ν':=μ.map e
  letI:ν'.IsAddHaarMeasure:=e.isAddHaarMeasure_map μ
  let c:=addHaarScalarFactor ν' ν
  have hc:0 < c:=addHaarScalarFactor_pos_of_isAddHaarMeasure ν' ν
  have he:MeasurePreserving e μ ν':=⟨e.continuous.measurable,rfl⟩
  apply dT e he
  rw [show ν' = c • ν from isAddLeftInvariant_eq_smul ν' ν]
  exact lT (m9 m hm) hc
end vS
end
end ag
namespace ag
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology Pointwise ENNReal InnerProductSpace RealInnerProductSpace
variable {n d:ℕ} {U:Fin n -> E d} {t:ℝ} {i j:Fin n}
namespace a4
variable (P:a4 (U i) (U j) t)
abbrev horizontal (_P:a4 (U i) (U j) t):=ah (U i) (U j)
abbrev mJ:=(volume:Measure ℝ).prod (volume:Measure P.horizontal)
def cq (x:ℝ × P.horizontal):E d:=P.projective (x.2,x.1)
theorem lU:Continuous P.cq :=
  (cY _ _ _).comp continuous_swap
theorem oH (x y:ℝ × P.horizontal) {a b:ℝ} (h:a+b=1) :
    P.cq (a • x + b • y) = a • P.cq x + b • P.cq y:=by
  let p:=P.a⁻¹ • P.e
  change (((a • x.2 + b • y.2:P.horizontal):E d) + (a*x.1 + b*y.1) • P.x₀) + p =
    a • (((x.2:E d) + x.1 • P.x₀) + p) + b • (((y.2:E d) + y.1 • P.x₀) + p)
  have hp:a • p + b • p = p:=by rw [<- Lj,h,Kt]
  simp only [Submodule.coe_add,Submodule.coe_smul,Lj,K9,JH]
  conv_lhs => rw [<- hp]
  abel
theorem oI (ht:0 < t) (q:ℝ × P.horizontal) :
    aB U t i (P.cq q) = q.1:=by
  change t⁻¹ * ⟪U i,P.projective (q.2,q.1)⟫_ℝ = q.1
  rw [(P.oF (q.2,q.1)).2,<- Kd,JA ht.ne',one_mul]
theorem dQ (ht:0 < t) {A:Set (E d)} (hA:IsCompact A) :
    IsCompact (P.cq ⁻¹' A):=by
  let ξ:=aB U t i
  have hξ:Continuous ξ:=((t⁻¹:ℝ) • innerSL ℝ (U i)).continuous
  obtain ⟨M,hM⟩:=hA.isBounded.exists_norm_le
  obtain ⟨N,hN⟩:=(hA.image hξ).isBounded.exists_norm_le
  let R:=max N (M + ‖P.a⁻¹ • P.e‖ + N * ‖P.x₀‖)
  apply (isCompact_closedBall (0:ℝ × P.horizontal) R).of_isClosed_subset
    (hA.isClosed.preimage P.lU)
  intro y hy
  have hq:‖y.1‖ <= N:=by
    have h:=hN _ ⟨P.cq y,hy,rfl⟩
    rwa [show ξ (P.cq y) = y.1 from P.oI ht y] at h
  have he:((y.2:P.horizontal):E d) =
      (P.cq y - P.a⁻¹ • P.e) - y.1 • P.x₀:=by
    simp [cq,a4.projective,aX]
  have h:=(KK (P.cq y - P.a⁻¹ • P.e) (y.1 • P.x₀)).trans
    (Lh (KK _ _) _)
  rw [<- he] at h
  have z8:‖y.1 • P.x₀‖ <= N * ‖P.x₀‖:=by
    rw [Jy]
    exact Jr hq (Jw _)
  have z9:=h.trans (Kn (Lh (hM _ hy) _) z8)
  apply mem_closedBall_zero_iff.mpr
  rw [Prod.norm_def]
  exact max_le (hq.trans (le_max_left _ _)) (z9.trans (le_max_right _ _))
theorem fu {A:Set (E d)} (hA:Convex ℝ A) :
    Convex ℝ (P.cq ⁻¹' A):=by
  intro x hx y hy a b ha hb hab
  change P.cq (a • x + b • y) ∈ A
  rw [P.oH x y hab]
  exact hA hx hy ha hb hab
theorem eR (ht:0 < t) {A:Set (E d)}
    (tZ:A ⊆ aP U t i j) :
    ∀ y ∈ P.cq ⁻¹' A,0 < (y:ℝ × P.horizontal).1:=by
  intro y hy
  have h:=(tZ hy).2.1
  rw [P.oI ht] at h
  exact h
def jP:Prop :=
  ∀ F:E d -> ℝ≥0∞,Measurable F ->
    (∫⁻ z,F z ∂ao U t i j) =
      ENNReal.ofReal P.a⁻¹ * ∫⁻ q in Ioi (0:ℝ),ENNReal.ofReal ((q^(d-1))⁻¹) *
        ∫⁻ y:P.horizontal,F (P.projective (y,q))
abbrev eL (q:ℝ × P.horizontal):ℝ:=cI (Module.finrank ℝ P.horizontal) true q.1
theorem ij {S:Set (ℝ × P.horizontal)}
    (hs:∀ q ∈ S,0 < q.1) :
    ContinuousOn P.eL S:=by
  change ContinuousOn (fun q:ℝ × P.horizontal => (q.1^(Module.finrank ℝ P.horizontal+1))⁻¹) S
  exact (KW.continuousOn.pow _).inv₀ fun q hq => (pow_pos (hs q hq) _).ne'
set_option maxHeartbeats 1000000 in
theorem eW (ht:0 < t) (cS:Module.finrank ℝ P.horizontal + 1 = d-1)
    (iE:P.jP)
    {A:Set (E d)} (dj:IsCompact A) (tZ:A ⊆ aP U t i j) :
    (ao U t i j).real A =
      P.a⁻¹ * ∫ q in P.cq ⁻¹' A,P.eL q ∂P.mJ:=by
  classical
  let S:=P.cq ⁻¹' A
  let sN (r:ℝ):=ENNReal.ofReal ((r^(d-1))⁻¹)
  let F:=A.indicator (1:E d -> ℝ≥0∞)
  let G:=S.indicator (fun q:ℝ × P.horizontal => sN q.1)
  have hS:=P.dQ ht dj
  have bE:=P.eR ht tZ
  have hf:Measurable F:=JE.indicator dj.measurableSet
  have BZ:Measurable sN:=(Lc.pow_const _).inv.ennreal_ofReal
  have hG:Measurable G:=(BZ.comp J7).indicator hS.measurableSet
  have wM :
      (∫⁻ r in Ioi (0:ℝ),sN r * ∫⁻ y:P.horizontal,F (P.projective (y,r))) =
        ∫⁻ q,G q ∂P.mJ:=by
    rw [<- lintegral_indicator Kf,lintegral_prod G hG.aemeasurable]
    apply lintegral_congr
    intro r
    by_cases hr:0 < r
    · have Hw:Measurable (fun y:P.horizontal => F (P.projective (y,r))) :=
        hf.comp (P.lU.comp (Jm.prodMk JV)).measurable
      rw [indicator_of_mem (mem_Ioi.mpr hr),<- lintegral_const_mul _ Hw]
      apply lintegral_congr
      intro y
      by_cases hy:P.projective (y,r) ∈ A
      · have eu:(r,y) ∈ S:=hy
        simp [F,G,hy,eu]
      · have eu:(r,y) ∉ S:=hy
        simp [F,G,hy,eu]
    · rw [indicator_of_notMem (mem_Ioi.not.mpr hr)]
      have hh (y:P.horizontal):G (r,y) = 0:=by
        have hn:(r,y) ∉ S:=fun h => hr (bE _ h)
        simp [G,hn]
      simp_rw [hh,lintegral_zero]
  have uY:=P.ij bE
  have hn:0 ≤ᵐ[P.mJ.restrict S] P.eL:=by
    filter_upwards [ae_restrict_mem hS.measurableSet] with q hq
    exact inv_nonneg.mpr (Ke (bE q hq).le _)
  have hval (q:ℝ × P.horizontal) :
      sN q.1 = ENNReal.ofReal (P.eL q):=by
    change ENNReal.ofReal ((q.1^(d-1))⁻¹) =
      ENNReal.ofReal ((q.1^(Module.finrank ℝ P.horizontal+1))⁻¹)
    rw [cS]
  have heq:=iE F hf
  change (∫⁻ z,F z ∂ao U t i j) =
    ENNReal.ofReal P.a⁻¹ * ∫⁻ r in Ioi (0:ℝ),sN r *
      ∫⁻ y:P.horizontal,F (P.projective (y,r)) at heq
  rw [show (∫⁻ z,F z ∂ao U t i j) = ao U t i j A from
      lintegral_indicator_one dj.measurableSet,wM] at heq
  rw [measureReal_def,heq,ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr P.a_pos.le)]
  change _ * (∫⁻ q,S.indicator (fun q:ℝ × P.horizontal => sN q.1) q ∂P.mJ).toReal = _
  rw [lintegral_indicator hS.measurableSet]
  simp_rw [hval]
  rw [<- integral_eq_lintegral_of_nonneg_ae hn (uY.aestronglyMeasurable hS.measurableSet)]
theorem kW {A B:Set (E d)}
    (hA:A ⊆ aP U t i j) (hB:B ⊆ aP U t i j)
    {a b:ℝ} (ha:0 < a) (hb:0 < b) (hab:a+b=1) :
    a2 a b A B ⊆ aP U t i j:=by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩:=a0.mp hz
  obtain ⟨rB,y7,mY⟩:=hA hx
  obtain ⟨vr,Hx,Hy⟩:=hB hy
  refine ⟨?_,?_,?_⟩
  · change aC (innerSL ℝ (U i)) (innerSL ℝ (U j)) (a • x + b • y) = 1
    change aC (innerSL ℝ (U i)) (innerSL ℝ (U j)) x = 1 at rB
    change aC (innerSL ℝ (U i)) (innerSL ℝ (U j)) y = 1 at vr
    simp only [map_add,map_smul,Ju,rB,vr,mul_one]
    exact hab
  · simp only [map_add,map_smul,Ju]
    exact add_pos (mul_pos ha y7) (mul_pos hb Hx)
  · simp only [map_add,map_smul,Ju]
    calc
      _ <= ‖a • x‖ + ‖b • y‖:=norm_add_le _ _
      _ = a*‖x‖ + b*‖y‖:=by simp [Jy,Real.norm_eq_abs,JL ha,JL hb]
      _ <= _:=Kn (Jn mY ha.le)
        (Jn Hy hb.le)
theorem eX {A:Set (E d)} (ht:0 < t)
    (dj:IsCompact A) (hA:A ⊆ aP U t i j) :
    ao U t i j A ≠ ⊤:=by
  let ξ:=aB U t i
  have hξ:Continuous ξ:=((t⁻¹:ℝ) • innerSL ℝ (U i)).continuous
  obtain ⟨H,hH⟩:=(dj.image hξ).bddAbove
  apply measure_ne_top_of_subset _ (cX (U:=U) (i:=i) (j:=j) ht H)
  exact fun z hz => ⟨hA hz,hH ⟨z,hz,rfl⟩⟩
private theorem eF (C:Set (E d))
    (Hz:Convex ℝ C)
    (bE:0 < ∫ q in P.cq ⁻¹' C,P.eL q ∂P.mJ) :
    (interior (P.cq ⁻¹' C)).Nonempty:=by
  by_contra hn
  let D:=P.cq ⁻¹' C
  have he:interior D = ∅:=not_nonempty_iff_eq_empty.mp hn
  have hd:D ⊆ frontier D:=by
    rw [frontier,he,diff_empty]
    exact LI
  have hz:=measure_mono_null hd ((P.fu Hz).addHaar_frontier P.mJ)
  have hh:=setIntegral_measure_zero P.eL hz
  exact (lt_irrefl 0) (hh ▸ bE)
set_option maxHeartbeats 1800000 in
theorem ly
    (ht:0 < t) (cS:Module.finrank ℝ P.horizontal + 1 = d-1)
    (hm:Module.finrank ℝ P.horizontal ≠ 0)
    (iE:P.jP) :
    cN U t i j:=by
  intro A B dj gJ fL kF xG xH B0 B1 θ hθ
  let μ:=ao U t i j
  let a:=1-θ
  let b:=θ
  let C:=a2 a b A B
  let I (K:Set (ℝ × P.horizontal)):=∫ q in K,P.eL q ∂P.mJ
  let Ap:=P.cq ⁻¹' A
  let Bp:=P.cq ⁻¹' B
  let Cp:=P.cq ⁻¹' C
  have ha:0 < a:=sub_pos.mpr hθ.2
  have hb:0 < b:=hθ.1
  have hab:a+b=1:=JO _ _
  have oB:IsCompact C:=d0 dj gJ
  have Ac:C ⊆ aP U t i j :=
    kW xG xH ha hb hab
  have Ad:=eX ht dj xG
  have Df:=eX ht gJ xH
  have HA:=eX ht oB Ac
  have Dg:μ.real A = P.a⁻¹ * I Ap:=P.eW ht cS iE dj xG
  have Dh:μ.real B = P.a⁻¹ * I Bp:=P.eW ht cS iE gJ xH
  have HB:μ.real C = P.a⁻¹ * I Cp:=P.eW ht cS iE oB Ac
  have Ae:0 < I Ap:=by
    have hh:0 < μ.real A:=ENNReal.toReal_pos B0.ne' Ad
    rw [Dg] at hh
    exact KH hh (inv_nonneg.mpr P.a_pos.le)
  have Af:0 < I Bp:=by
    have hh:0 < μ.real B:=ENNReal.toReal_pos B1.ne' Df
    rw [Dh] at hh
    exact KH hh (inv_nonneg.mpr P.a_pos.le)
  have rF:=P.eF A fL Ae
  have s8:=P.eF B kF Af
  have um:=n9 (volume:Measure P.horizontal) hm
  have lH:=fC _ um hm true
    (P.dQ ht dj) (P.dQ ht gJ)
    (P.fu fL) (P.fu kF)
    rF s8 (fun _ => P.eR ht xG) (fun _ => P.eR ht xH)
    ha hb hab Ae Af
  have Eo:a2 a b Ap Bp ⊆ Cp:=by
    intro q hq
    obtain ⟨x,hx,y,hy,rfl⟩:=a0.mp hq
    change P.cq (a • x + b • y) ∈ C
    rw [P.oH x y hab]
    exact a0.mpr ⟨_,hx,_,hy,rfl⟩
  have bE:=P.eR ht Ac
  have Ag:=P.dQ ht oB
  have hle:I (a2 a b Ap Bp) <= I Cp:=by
    apply setIntegral_mono_set ((P.ij bE).integrableOn_compact Ag)
    · filter_upwards [ae_restrict_mem Ag.measurableSet] with q hq
      exact inv_nonneg.mpr (Ke (bE q hq).le _)
    · exact Eventually.of_forall Eo
  have hh:min (I Ap) (I Bp) <= I Cp:=lH.trans hle
  have HC:min (μ.real A) (μ.real B) <= μ.real C:=by
    rw [Dg,Dh,HB,<- mul_min_of_nonneg _ _ (inv_nonneg.mpr P.a_pos.le)]
    exact Jn hh (inv_nonneg.mpr P.a_pos.le)
  have HG:c_ θ A B = C:=by
    ext z
    exact a0.symm
  rw [HG]
  apply (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top Ad (LC _ _)) HA).mp
  rw [ENNReal.toReal_min Ad Df]
  exact HC
end a4
end
end ag
namespace ag
open scoped InnerProductSpace RealInnerProductSpace
theorem kr
    {n d:ℕ} {U:Fin n -> E d} {t:ℝ} {i j:Fin n}
    (hd:3 <= d) (xI:‖U i‖ = 1) (Di:‖U j‖ = 1) (ht:0 < t)
    (bH : -1 < ⟪U i,U j⟫_ℝ) (bI:⟪U i,U j⟫_ℝ < 1) :
    cN U t i j:=by
  let P:=qt xI Di bH bI ht
  have cS:Module.finrank ℝ P.horizontal = d-2:=by
    simpa [a4.horizontal,Jt] using
      bn xI Di bH bI
  exact P.ly ht (by omega) (by omega)
    (P.gI ht)
end ag
namespace ag
open scoped InnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def dm (u v x:E):E :=
  x - (⟪u - v,x⟫_ℝ / (1 - ⟪u,v⟫_ℝ)) • (u - v)
private theorem lb {x:E} (hx:‖x‖ = 1) :
    ⟪x,x⟫_ℝ = 1:=by simp [Kc,hx]
theorem nK {u v:E} (hu:‖u‖ = 1)
    (hc:⟪u,v⟫_ℝ ≠ 1):dm u v u = v:=by
  have h:⟪u - v,u⟫_ℝ = 1 - ⟪u,v⟫_ℝ:=by
    rw [JC,lb hu,Jq u v]
  rw [dm,h,K3 (sub_ne_zero.mpr hc.symm),Kt]
  abel
theorem m_ {u v:E} (hv:‖v‖ = 1)
    (hc:⟪u,v⟫_ℝ ≠ 1):dm u v v = u:=by
  have h:⟪u - v,v⟫_ℝ = -(1 - ⟪u,v⟫_ℝ):=by
    rw [JC,lb hv]
    ring
  rw [dm,h,neg_div,K3 (sub_ne_zero.mpr hc.symm),
    neg_smul,Kt]
  abel
theorem nL {u v x:E} {t:ℝ} (hx:⟪u,x⟫_ℝ = t) (k:E) :
    t - ⟪k,dm u v x⟫_ℝ =
       (t - ⟪k,x⟫_ℝ) +
         ((⟪u,k⟫_ℝ - ⟪v,k⟫_ℝ) / (1 - ⟪u,v⟫_ℝ)) * (t - ⟪v,x⟫_ℝ):=by
  simp only [dm,JC,Js,
    Jk,hx]
  rw [Jq u k,Jq v k]
  ring
end ag
namespace ag
noncomputable section
open Set MeasureTheory
open scoped ENNReal InnerProductSpace RealInnerProductSpace
variable {n d:ℕ}
def bS (U:Fin n -> E d) (i j:Fin n):E d ≃ₗᵢ[ℝ] E d :=
  (ℝ ∙ (U i - U j))ᗮ.reflection
theorem fw (U:Fin n -> E d) (i j:Fin n) (hU:ai U)
    (Jc:⟪U i,U j⟫_ℝ ≠ 1) (x:E d) :
    bS U i j x = dm (U i) (U j) x:=by
  let u:=U i; let v:=U j
  have xI:⟪u,u⟫_ℝ = 1:=by simp [u,Jl,hU i]
  have HI:⟪v,v⟫_ℝ = 1:=by simp [v,Jl,hU j]
  have bm:‖u-v‖ ^ 2 = 2 * (1 - ⟪u,v⟫_ℝ):=by
    rw [<- Jl]
    simp only [JC,Js,xI,HI]
    rw [show ⟪v,u⟫_ℝ = ⟪u,v⟫_ℝ from Jq _ _]
    ring
  change (ℝ ∙ (u-v))ᗮ.reflection x = dm u v x
  rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_apply,
    Submodule.starProjection_singleton,bm,dm,neg_sub]
  rw [two_nsmul,<- two_smul ℝ,JH]
  congr 2
  change (2:ℝ) * (⟪u-v,x⟫_ℝ / (2 * (1 - ⟪u,v⟫_ℝ))) = _
  field_simp
theorem fM (U:Fin n -> E d) (i j:Fin n) (hU:ai U)
    (hc:⟪U i,U j⟫_ℝ ≠ 1) (x:E d) :
    ⟪U j,bS U i j x⟫_ℝ = ⟪U i,x⟫_ℝ ∧
      ⟪U i,bS U i j x⟫_ℝ = ⟪U j,x⟫_ℝ:=by
  let R:=bS U i j
  have hi:R (U i) = U j :=
    (fw U i j hU hc _).trans (nK (hU i) hc)
  have hj:R (U j) = U i :=
    (fw U i j hU hc _).trans (m_ (hU j) hc)
  exact ⟨(congrArg (fun a:E d => ⟪a,R x⟫_ℝ) hi.symm).trans (R.inner_map_map _ _),
    (congrArg (fun a:E d => ⟪a,R x⟫_ℝ) hj.symm).trans (R.inner_map_map _ _)⟩
theorem fN {U:Fin n -> E d} {i j:Fin n}
    (hU:ai U) (hc:⟪U i,U j⟫_ℝ ≠ 1) :
    bS U i j ⁻¹' aM U j i = aM U i j:=by
  ext x
  obtain ⟨h₁,h₂⟩:=fM U i j hU hc x
  change (⟪U j,bS U i j x⟫_ℝ - ⟪U i,bS U i j x⟫_ℝ = 1) ↔
    ⟪U i,x⟫_ℝ - ⟪U j,x⟫_ℝ = 1
  rw [h₁,h₂]
theorem jQ {U:Fin n -> E d} {t:ℝ} {i j:Fin n}
    (hU:ai U) (hc:⟪U i,U j⟫_ℝ ≠ 1) (x:E d) :
    aB U t j (bS U i j x) = aB U t i x:=by
  change t⁻¹ * ⟪U j,bS U i j x⟫_ℝ = t⁻¹ * ⟪U i,x⟫_ℝ
  rw [(fM U i j hU hc x).1]
theorem il {U:Fin n -> E d} {t:ℝ} {i j:Fin n}
    (hU:ai U) (hc:⟪U i,U j⟫_ℝ ≠ 1) (θ:ℝ) :
    bS U i j ⁻¹' aA U t j i (1-θ) = aA U t i j θ:=by
  let R:=bS U i j
  let A (a b:Fin n) (z:E d) :=
    aC (innerSL ℝ (U a)) (innerSL ℝ (U b)) z
  have hP (z:E d):R z ∈ aM U j i ↔ z ∈ aM U i j :=
    Set.ext_iff.mp (fN hU hc) z
  have hK (z:E d):R z ∈ aP U t j i ↔ z ∈ aP U t i j:=by
    have hH:aB U t j (R z) = aB U t i z :=
      jQ hU hc z
    simp only [aP,mem_setOf_eq,hP,R.norm_map,hH]
  have hδ (k:Fin n):bt U j i k = -bt U i j k:=by
    simp only [bt,a_,
      show ⟪U j,U i⟫_ℝ = ⟪U i,U j⟫_ℝ from Jq _ _,<- neg_div,neg_sub]
  have hA (z:E d) (hz:z ∈ aM U i j) (k:Fin n) :
      A j k (R z) = A i k z + bt U i j k:=by
    have k7:⟪U i,z⟫_ℝ - ⟪U j,z⟫_ℝ = 1:=hz
    have dG:=nL (u:=U i) (v:=U j)
      (x:=z) (t:=⟪U i,z⟫_ℝ) rfl (U k)
    rw [<- fw U i j hU hc,k7,mul_one] at dG
    change ⟪U i,z⟫_ℝ - ⟪U k,R z⟫_ℝ =
      (⟪U i,z⟫_ℝ - ⟪U k,z⟫_ℝ) + bt U i j k at dG
    change ⟪U j,R z⟫_ℝ - ⟪U k,R z⟫_ℝ = _
    rw [(fM U i j hU hc z).1]
    exact dG
  ext z
  change (R z ∈ aP U t j i ∧
      ∀ k,k ≠ j -> k ≠ i -> 0 <= A j k (R z) + (1-θ) * bt U j i k) ↔
    (z ∈ aP U t i j ∧
      ∀ k,k ≠ i -> k ≠ j -> 0 <= A i k z + θ * bt U i j k)
  rw [hK]
  apply JZ
  intro hz
  have heq (k:Fin n) :
      A j k (R z) + (1-θ) * bt U j i k = A i k z + θ * bt U i j k:=by
    rw [hA z hz.1 k,hδ]
    ring
  simp_rw [heq]
  constructor <;> intro h k h₁ h₂ <;> exact h k h₂ h₁
theorem j7 {U:Fin n -> E d} {t:ℝ} {i j:Fin n}
    (hU:ai U) (hc:⟪U i,U j⟫_ℝ ≠ 1) :
    MeasurePreserving (bS U i j) (ao U t i j)
      (ao U t j i):=by
  let R:=bS U i j
  let μ:Measure (E d):=al (d-1)
  let W (i j:Fin n) (z:E d):ℝ≥0∞ :=
    if 0 < aB U t i z then
      ENNReal.ofReal (((aB U t i z) ^ (d-1))⁻¹ / (t * ‖U i - U j‖)) else 0
  have hm (i j:Fin n):Measurable (W i j):=by
    have hξ:Continuous (aB U t i):=((t⁻¹:ℝ) • innerSL ℝ (U i)).continuous
    exact ((hξ.measurable.pow_const _).inv.div_const _).ennreal_ofReal.ite
      (J3 Jm hξ).measurableSet JE
  have hw (z:E d):W j i (R z) = W i j z:=by
    simp [W,R,jQ hU hc,norm_sub_rev (U j) (U i)]
  have hR:MeasurePreserving R μ μ:=by
    refine ⟨R.continuous.measurable,?_⟩
    change Measure.map R (c5 (d-1) • Measure.hausdorffMeasure ((d-1:ℕ):ℝ)) = _
    rw [Measure.map_smul]
    exact congrArg (fun m:Measure (E d) => c5 (d-1) • m)
      (R.toIsometryEquiv.map_hausdorffMeasure _)
  refine ⟨hR.measurable,?_⟩
  ext S hs
  rw [Measure.map_apply hR.measurable hs]
  change (((μ.restrict (aM U i j)).withDensity (W i j)) (R ⁻¹' S)) =
    (((μ.restrict (aM U j i)).withDensity (W j i)) S)
  rw [withDensity_apply _ (hs.preimage hR.measurable),withDensity_apply _ hs,
    Measure.restrict_restrict (hs.preimage hR.measurable),Measure.restrict_restrict hs]
  have HK:MeasurableSet (aM U j i) :=
    (JX ((((innerSL ℝ (U j)) - innerSL ℝ (U i))).continuous) Jm).measurableSet
  have heq:(R ⁻¹' S) ∩ aM U i j = R ⁻¹' (S ∩ aM U j i):=by
    rw [preimage_inter,fN hU hc]
  rw [heq,<- hR.setLIntegral_comp_preimage (hs.inter HK) (hm j i)]
  apply lintegral_congr
  exact fun z => (hw z).symm
end
end ag
namespace ag
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal BigOperators
theorem oU {a b s θ δ q:ℝ} (ha:0 < a+θ*δ*b) :
    0 <= a*q+θ*δ*(s+b*q) ↔ -(θ*δ/(a+θ*δ*b))*s <= q:=by
  have heq : -(θ*δ/(a+θ*δ*b))*s = -(θ*δ*s)/(a+θ*δ*b):=by
    field_simp
  rw [heq,Km ha]
  constructor <;> intro h <;> nlinarith only [h]
theorem gC {s α b r:ℝ} (hr:0 <= r) (jf:r <= 1)
    (hα : |α*b| < 1):0 < s+b*((-α*s)*r) ↔ 0 < s:=by
  have hs:s+b*((-α*s)*r) = s*(1-α*b*r):=by ring
  rw [hs]
  have HL:α*b*r < 1:=calc
    _ <= |α*b| *r:=Jr (KT _) hr
    _ <= |α*b| *1:=Jn jf (J6 _)
    _ < 1:=by simpa using hα
  exact mul_pos_iff_of_pos_right (sub_pos.mpr HL)
theorem kG (F:ℝ -> ℝ) (s α b:ℝ)
    (hα : |α*b| < 1) :
    (∫ q in (-α*s)..0,if 0 < s+b*q then F q / (s+b*q) else 0) =
      if 0 < s then α * ∫ r in (0:ℝ)..1,F ((-α*s)*r) / (1-α*b*r) else 0:=by
  let G:ℝ -> ℝ:=fun q => if 0 < s+b*q then F q / (s+b*q) else 0
  have hc:=intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) G (-α*s)
  simp only [Ju,mul_zero,mul_one] at hc
  change (∫ q in (-α*s)..0,G q) = _
  rw [KY (a:=0) (b:=-α*s),<- hc]
  by_cases hs:0 < s
  · rw [if_pos hs]
    have hG:EqOn (fun r => G ((-α*s)*r))
        (fun r => s⁻¹ * (F ((-α*s)*r) / (1-α*b*r))) (uIcc 0 1):=by
      intro r hr
      rw [uIcc_of_le J9] at hr
      have h:=(gC hr.1 hr.2 hα).mpr hs
      simp only [G,if_pos h,show s+b*((-α*s)*r) = s*(1-α*b*r) by ring,
        Kz,mul_inv]
      ring
    rw [intervalIntegral.integral_congr hG,KL]
    have uu : -(-α*s)*s⁻¹ = α:=by field_simp
    rw [<- neg_mul,<- Kd,uu]
  · rw [if_neg hs]
    have hG:EqOn (fun r => G ((-α*s)*r)) (fun _ => 0) (uIcc 0 1):=by
      intro r hr
      rw [uIcc_of_le J9] at hr
      exact if_neg (fun h => hs ((gC hr.1 hr.2 hα).mp h))
    rw [intervalIntegral.integral_congr hG,intervalIntegral.integral_zero,mul_zero,LO]
def fG {X:Type*} (f:ℝ -> X -> ℝ -> ℝ) (s:X -> ℝ)
    (α:ℝ -> ℝ) (b:ℝ) (θ:ℝ) (p:X × ℝ):ℝ :=
  f θ p.1 ((-α θ*s p.1)*p.2) / (1-α θ*b*p.2)
theorem jR (F:ℝ -> ℝ) (a b:ℝ) :
    (∫ q:ℝ,F q * ((if b <= q then 1 else 0) - (if a <= q then 1 else 0))) =
      ∫ q in b..a,F q:=by
  by_cases hab:b <= a
  · have hs:(fun q:ℝ => F q * ((if b <= q then 1 else 0) - (if a <= q then 1 else 0))) =
        (Ico b a).indicator F:=by
      funext q
      by_cases hB:b <= q
      · by_cases hA:a <= q
        · simp [hB,hA,not_lt.mpr hA]
        · simp [hB,hA,not_le.mp hA]
      · have hA:¬ a <= q:=fun hA => hB (hab.trans hA)
        simp [hB,hA]
    rw [hs,integral_indicator Ku,
      Measure.restrict_congr_set Ico_ae_eq_Ioc,J0 hab]
  · have hs:(fun q:ℝ => F q * ((if b <= q then 1 else 0) - (if a <= q then 1 else 0))) =
        fun q => - (Ico a b).indicator F q:=by
      funext q
      by_cases hA:a <= q
      · by_cases hB:b <= q
        · simp [hB,hA,not_lt.mpr hB]
        · simp [hB,hA,not_le.mp hB]
      · have hB:¬ b <= q:=fun hB => hA ((Lo (not_le.mp hab)).trans hB)
        simp [hB,hA]
    rw [hs,integral_neg,integral_indicator Ku,
      Measure.restrict_congr_set Ico_ae_eq_Ioc,
      intervalIntegral.integral_of_ge (Lo (not_le.mp hab))]
section Measure
variable {X:Type*} [MeasurableSpace X]
theorem fZ (μ:Measure X) [IsFiniteMeasure μ]
    {f:ℝ -> X -> ℝ -> ℝ} {s:X -> ℝ} {α:ℝ -> ℝ} {b:ℝ}
    (hα:Tendsto α (𝓝[≠] (0:ℝ)) (𝓝 0))
    (mK:∀ θ (p:X × ℝ),|f θ p.1 ((-α θ*s p.1)*p.2)| <= 1) :
    ∀ᶠ θ in 𝓝[≠] (0:ℝ),
      ∀ᵐ p ∂(μ.prod ((volume:Measure ℝ).restrict (Ioc 0 1))),
        ‖fG f s α b θ p‖ <= 2:=by
  let ν:Measure ℝ:=volume.restrict (Ioc 0 1)
  have hI:∀ᵐ p ∂(μ.prod ν),p.2 ∈ Ioc (0:ℝ) 1:=by
    have hh:∀ᵐ y ∂ν,y ∈ Ioc (0:ℝ) 1:=ae_restrict_mem Lu
    exact (Measure.ae_prod_iff_ae_ae (J2 Lu)).mpr
      (Eventually.of_forall fun _ => hh)
  have ei:∀ᶠ θ in 𝓝[≠] (0:ℝ),|α θ*b| < (1/2:ℝ):=by
    have hh:Tendsto (fun θ => |α θ*b|) (𝓝[≠] (0:ℝ)) (𝓝 0):=by
      simpa using (hα.mul_const b).abs
    exact hh.eventually_lt KC (by norm_num)
  filter_upwards [ei] with θ hθ
  filter_upwards [hI] with p hp
  have hh:(1/2:ℝ) < 1-α θ*b*p.2:=by
    have hle:α θ*b*p.2 <= |α θ*b|:=calc
      _ <= |α θ*b| *p.2:=Jr (KT _) hp.1.le
      _ <= |α θ*b|:=KS (J6 _) hp.2
    linarith
  have bE:0 < 1-α θ*b*p.2:=by linarith
  rw [fG,Real.norm_eq_abs,abs_div,JL bE]
  exact (Km bE).mpr (by linarith [mK θ p])
private theorem jm {f:ℝ -> X -> ℝ -> ℝ} {s:X -> ℝ}
    {α:ℝ -> ℝ} {b θ:ℝ}
    (hθ:Measurable (fun p:X × ℝ => f θ p.1 ((-α θ*s p.1)*p.2))) :
    Measurable (fG f s α b θ) :=
  hθ.div (JE.sub (JE.mul J2))
theorem kX (μ:Measure X) [IsFiniteMeasure μ]
    {f:ℝ -> X -> ℝ -> ℝ} {f₀ s:X -> ℝ} {α:ℝ -> ℝ} {b:ℝ}
    (hα:Tendsto α (𝓝[≠] (0:ℝ)) (𝓝 0))
    (rj:∀ᶠ θ in 𝓝[≠] (0:ℝ),
      Measurable (fun p:X × ℝ => f θ p.1 ((-α θ*s p.1)*p.2)))
    (mK:∀ θ (p:X × ℝ),|f θ p.1 ((-α θ*s p.1)*p.2)| <= 1)
    (uv:∀ᵐ p ∂(μ.prod ((volume:Measure ℝ).restrict (Ioc 0 1))),
      Tendsto (fun θ => f θ p.1 ((-α θ*s p.1)*p.2)) (𝓝[≠] (0:ℝ)) (𝓝 (f₀ p.1))) :
    Tendsto (fun θ => ∫ p,fG f s α b θ p
      ∂(μ.prod ((volume:Measure ℝ).restrict (Ioc 0 1)))) (𝓝[≠] (0:ℝ))
      (𝓝 (∫ p:X × ℝ,f₀ p.1 ∂(μ.prod ((volume:Measure ℝ).restrict (Ioc 0 1))))):=by
  let ν:Measure ℝ:=volume.restrict (Ioc 0 1)
  let M:Measure (X × ℝ):=μ.prod ν
  letI:IsFiniteMeasure ν:=by
    constructor
    simp [ν]
  letI:IsFiniteMeasure M:=by dsimp [M]; infer_instance
  refine tendsto_integral_filter_of_dominated_convergence (μ:=M)
    (fun _ => (2:ℝ)) ?_ (fZ μ hα mK)
      (integrable_const _) ?_
  · filter_upwards [rj] with θ hθ
    exact (jm hθ).aestronglyMeasurable
  · filter_upwards [uv] with p hp
    have kn:Tendsto (fun θ => 1-α θ*b*p.2) (𝓝[≠] (0:ℝ)) (𝓝 1):=by
      simpa using (KC.sub ((hα.mul_const b).mul_const p.2))
    have hq:=hp.div kn one_ne_zero
    simp only [fG,div_one] at hq ⊢
    exact hq
def b0 (a δ b θ:ℝ):ℝ:=θ*δ/(a+θ*δ*b)
def jS (μ:Measure X) (f:ℝ -> X -> ℝ -> ℝ) (s:X -> ℝ)
    (a δ b θ:ℝ):ℝ :=
  ∫ x,(∫ q in (-(b0 a δ b θ)*s x)..0,
    if 0 < s x+b*q then f θ x q / (s x+b*q) else 0) ∂μ
@[simp] theorem rr (μ:Measure X) (f:ℝ -> X -> ℝ -> ℝ) (s:X -> ℝ)
    (a δ b:ℝ):jS μ f s a δ b 0 = 0:=by
  simp [jS,b0]
theorem oV (μ:Measure X) [IsFiniteMeasure μ]
    {f:ℝ -> X -> ℝ -> ℝ} {f₀ s:X -> ℝ} {a δ b:ℝ} (ha:0 < a)
    (hs:∀ᵐ x ∂μ,0 < s x)
    (rj:∀ᶠ θ in 𝓝[≠] (0:ℝ),
      Measurable (fun p:X × ℝ => f θ p.1 ((-b0 a δ b θ*s p.1)*p.2)))
    (mK:∀ θ (p:X × ℝ),
      |f θ p.1 ((-b0 a δ b θ*s p.1)*p.2)| <= 1)
    (uv:∀ᵐ p ∂(μ.prod ((volume:Measure ℝ).restrict (Ioc 0 1))),
      Tendsto (fun θ => f θ p.1 ((-b0 a δ b θ*s p.1)*p.2))
        (𝓝[≠] (0:ℝ)) (𝓝 (f₀ p.1))) :
    HasDerivAt (jS μ f s a δ b) (δ/a * ∫ x,f₀ x ∂μ) 0:=by
  let α:=b0 a δ b
  let ν:Measure ℝ:=volume.restrict (Ioc 0 1)
  let M:=μ.prod ν
  let K:=fG f s α b
  let J:ℝ -> ℝ:=fun θ => ∫ p,K θ p ∂M
  letI:IsFiniteMeasure ν:=by constructor; simp [ν]
  letI:IsFiniteMeasure M:=by dsimp [M]; infer_instance
  have HM:ContinuousAt α 0:=by
    change ContinuousAt (fun θ:ℝ => θ*δ/(a+θ*δ*b)) 0
    fun_prop (disch:=simp [ha.ne'])
  have hα:Tendsto α (𝓝[≠] (0:ℝ)) (𝓝 0):=by
    simpa [α,b0] using HM.tendsto.mono_left Jz
  have hJ:Tendsto J (𝓝[≠] (0:ℝ)) (𝓝 (∫ x,f₀ x ∂μ)):=by
    have h:=kX μ (b:=b) hα rj mK uv
    change Tendsto J _ (𝓝 (∫ p:X × ℝ,f₀ p.1 ∂M)) at h
    rw [integral_fun_fst (ν:=ν)] at h
    have hν:ν.real univ = 1:=by simp [ν,measureReal_def]
    simpa only [hν,Kt] using h
  have ei:∀ᶠ θ in 𝓝[≠] (0:ℝ),|α θ*b| < 1:=by
    have hh:Tendsto (fun θ => |α θ*b|) (𝓝[≠] (0:ℝ)) (𝓝 0):=by
      simpa using (hα.mul_const b).abs
    exact hh.eventually_lt KC J8
  have nY:∀ᶠ θ in 𝓝[≠] (0:ℝ),
      jS μ f s a δ b θ = α θ * J θ:=by
    filter_upwards [rj,fZ μ hα mK,ei]
      with θ hθ hb yb
    have hint:Integrable (K θ) M :=
      (integrable_const (2:ℝ)).mono' (jm (α:=α) (b:=b) hθ).aestronglyMeasurable hb
    unfold jS
    calc
      _ = ∫ x,(α θ * (∫ r in (0:ℝ)..1,K θ (x,r))) ∂μ:=by
        apply integral_congr_ae
        filter_upwards [hs] with x hx
        rw [kG (f θ x) (s x) (α θ) b yb,if_pos hx]
        rfl
      _ = _:=by
        rw [integral_const_mul,show J θ = ∫ p,K θ p ∂M from rfl,integral_prod _ hint]
        simp only [ν,J0 (by norm_num:(0:ℝ) <= 1)]
  have e3:ContinuousAt (fun θ:ℝ => δ/(a+θ*δ*b)) 0:=by
    fun_prop (disch:=simp [ha.ne'])
  have uu:Tendsto (fun θ => α θ / θ) (𝓝[≠] (0:ℝ)) (𝓝 (δ/a)):=by
    have h₁:Tendsto (fun θ:ℝ => δ/(a+θ*δ*b)) (𝓝[≠] (0:ℝ)) (𝓝 (δ/a)):=by
      simpa using e3.tendsto.mono_left Jz
    have hθ:∀ᶠ θ:ℝ in 𝓝[≠] (0:ℝ),θ ≠ 0:=J5
    have kn:∀ᶠ θ:ℝ in 𝓝[≠] (0:ℝ),a+θ*δ*b ≠ 0:=by
      have ht:ContinuousAt (fun θ:ℝ => a+θ*δ*b) 0:=by fun_prop
      have HN:Tendsto (fun θ:ℝ => a+θ*δ*b) (𝓝[≠] (0:ℝ)) (𝓝 a):=by
        simpa using ht.tendsto.mono_left Jz
      exact (KC.eventually_lt HN ha).mono fun _ h => KI h
    refine h₁.congr' ?_
    filter_upwards [hθ,kn] with θ hθ kn
    dsimp [α,b0]
    field_simp [hθ,kn]
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (uu.mul hJ).congr' ?_
  filter_upwards [nY] with θ hm
  simp only [LA,K7,rr,hm]
  rw [K4]
end Measure
end
section Telescope
open Filter Set MeasureTheory
open scoped Topology ENNReal BigOperators
variable {X:Type*} [MeasurableSpace X]
def a9 (μ:Measure X) (A B:Set X):Prop :=
  μ (A \ B) ≠ ⊤ ∧ μ (B \ A) ≠ ⊤
theorem a9.refl (μ:Measure X) (A:Set X) :
    a9 μ A A:=by simp [a9]
theorem a9.trans {μ:Measure X} {A B C:Set X}
    (o9:a9 μ A B) (uZ:a9 μ B C) :
    a9 μ A C:=by
  constructor
  · apply measure_ne_top_of_subset (s:=(A \ B) ∪ (B \ C)) _ (measure_union_ne_top o9.1 uZ.1)
    intro x hx
    by_cases hb:x ∈ B
    · exact Or.inr ⟨hb,hx.2⟩
    · exact Or.inl ⟨hx.1,hb⟩
  · apply measure_ne_top_of_subset (s:=(C \ B) ∪ (B \ A)) _ (measure_union_ne_top uZ.2 o9.2)
    intro x hx
    by_cases hb:x ∈ B
    · exact Or.inr ⟨hb,hx.2⟩
    · exact Or.inl ⟨hx.1,hb⟩
private noncomputable def gl (A B:Set X):X -> ℝ :=
  fun x => B.indicator (fun _ => (1:ℝ)) x - A.indicator (fun _ => (1:ℝ)) x
omit [MeasurableSpace X] in
private theorem uw (A B:Set X) :
    gl A B =
      fun x => (B \ A).indicator (fun _ => (1:ℝ)) x - (A \ B).indicator (fun _ => (1:ℝ)) x:=by
  classical
  funext x
  by_cases hA:x ∈ A <;> by_cases hB:x ∈ B <;> simp [gl,hA,hB]
private theorem oJ (μ:Measure X) {A B:Set X}
    (hA:MeasurableSet A) (hB:MeasurableSet B) (h:a9 μ A B) :
    Integrable (gl A B) μ:=by
  rw [uw]
  exact ((integrable_indicator_iff (hB.diff hA)).mpr (integrableOn_const h.2)).sub
    ((integrable_indicator_iff (hA.diff hB)).mpr (integrableOn_const h.1))
theorem cM (μ:Measure X) {A B:Set X}
    (hA:MeasurableSet A) (hB:MeasurableSet B) (h:a9 μ A B) :
    ay μ A B = ∫ x,(B.indicator (fun _ => (1:ℝ)) x -
      A.indicator (fun _ => (1:ℝ)) x) ∂μ:=by
  change ay μ A B = ∫ x,gl A B x ∂μ
  rw [uw,integral_sub
    ((integrable_indicator_iff (hB.diff hA)).mpr (integrableOn_const h.2))
    ((integrable_indicator_iff (hA.diff hB)).mpr (integrableOn_const h.1))]
  simp [ay,integral_indicator_const,hB.diff hA,hA.diff hB,Ju]
theorem lV (μ:Measure X) {A B C:Set X}
    (hA:MeasurableSet A) (hB:MeasurableSet B) (hC:MeasurableSet C)
    (o9:a9 μ A B) (uZ:a9 μ B C) :
    ay μ A C = ay μ A B + ay μ B C:=by
  rw [cM μ hA hC (o9.trans uZ),
    cM μ hA hB o9,
    cM μ hB hC uZ]
  change (∫ x,gl A C x ∂μ) = (∫ x,gl A B x ∂μ)+(∫ x,gl B C x ∂μ)
  rw [<- integral_add (oJ μ hA hB o9) (oJ μ hB hC uZ)]
  congr 1
  funext x
  unfold gl
  ring
theorem nc {ι:Type*} [Fintype ι] [DecidableEq ι]
    (C W:ι -> ι -> ℝ) {i j:ι} (hij:i ≠ j)
    (hC:∀ k l,C k l = C l k) (ix:∀ k,C k k = 1)
    (hc:C i j ≠ 1)
    (heq:∀ l,∑ k,C l k * W i k = 0) :
    (∑ k ∈ (Finset.univ.erase i).erase j,(C i k - C j k) / (1 - C i j) * W i k) =
      W i j - W i i:=by
  let f:ι -> ℝ:=fun k => (C i k - C j k)*W i k
  have hsum:∑ k,f k = 0:=by simp [f,sub_mul,Finset.sum_sub_distrib,heq]
  have hi:=Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  have hj:=Finset.sum_erase_add (Finset.univ.erase i) f
    (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩)
  have HO:f i = (1 - C i j) * W i i:=by
    simp only [f,ix,hC j i]
  have HP:f j = - (1 - C i j) * W i j:=by
    dsimp [f]
    rw [ix]
    ring
  have Ep:∑ k ∈ (Finset.univ.erase i).erase j,f k = (W i j - W i i)*(1-C i j):=by
    rw [hsum,HO] at hi
    rw [HP] at hj
    nlinarith only [hi,hj]
  calc
    _ = (∑ k ∈ (Finset.univ.erase i).erase j,f k) / (1-C i j):=by
      rw [Kz,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      simp only [f,Kz]
      ring
    _ = _:=by rw [Ep,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hc.symm)]
end Telescope
section wN
open Filter Set MeasureTheory Metric
open scoped Topology ENNReal InnerProductSpace
variable {n d:ℕ}
def cC (U:Fin n -> E d) (t:ℝ) (i j:Fin n) (θ:ℝ):Set (E d) :=
  {x | x ∈ aZ U t i j ∧ ‖x‖ <= 1 ∧
    ∀ k,k ≠ i -> k ≠ j ->
      0 <= aj U t k x + θ * bt U i j k * aj U t j x}
theorem fD (U:Fin n -> E d) (t:ℝ) (i j:Fin n) :
    MeasurableSet (aZ U t i j):=by
  change MeasurableSet (({x | aj U t i x = 0}:Set (E d)) ∩
    {x | 0 < aj U t j x})
  have h (k:Fin n):Continuous (aj U t k):=by
    change Continuous (fun x => t - ⟪U k,x⟫_ℝ)
    fun_prop
  exact (JX (h i) Jm).measurableSet.inter
    (J3 Jm (h j)).measurableSet
theorem dV
    {U:Fin n -> E d} {t θ:ℝ} {i j:Fin n} (ht:0 < t)
    {x:E d} (hx:x ∈ aZ U t i j) :
    aU U t j x ∈ aA U t i j θ ↔
      x ∈ cC U t i j θ:=by
  let s:=aj U t j x
  have hs:0 < s:=hx.2
  let z:=aU U t j x
  have hz:z = s⁻¹ • x:=rfl
  have qV:⟪U i,x⟫_ℝ = t:=(K8.mp hx.1).symm
  have k7 (k:Fin n) :
      aC (innerSL ℝ (U i)) (innerSL ℝ (U k)) z = aj U t k x / s:=by
    simp [aC,hz,aj,qV,JR]
  have hξ:aB U t i z = s⁻¹:=by
    simp only [aB,ck,hz,LinearMap.smul_apply,map_smul,
      Ju,ContinuousLinearMap.coe_coe,innerSL_apply_apply,qV]
    field_simp [ht.ne']
  have oA:z ∈ aM U i j:=by
    change aC (innerSL ℝ (U i)) (innerSL ℝ (U j)) z = 1
    rw [k7]
    exact K3 hs.ne'
  have bm:‖z‖ <= aB U t i z ↔ ‖x‖ <= 1:=by
    rw [hξ,hz,Jy,Real.norm_eq_abs,JL (inv_pos.mpr hs)]
    simpa only [mul_one] using (mul_le_mul_iff_right₀ (inv_pos.mpr hs) :
      s⁻¹ * ‖x‖ <= s⁻¹ * 1 ↔ ‖x‖ <= 1)
  have cb (k:Fin n) :
        0 <= aC (innerSL ℝ (U i)) (innerSL ℝ (U k)) z + θ * bt U i j k ↔
        0 <= aj U t k x + θ * bt U i j k * aj U t j x:=by
    have he:aj U t k x / s + θ * bt U i j k =
        (aj U t k x + θ * bt U i j k * s) / s:=by
      field_simp
    rw [k7,he]
    rw [KD hs,zero_mul]
  change (z ∈ aA U t i j θ) ↔ _
  constructor
  · rintro ⟨⟨_,_,hb⟩,hw⟩
    exact ⟨hx,bm.mp hb,fun k vT vU => (cb k).mp (hw k vT vU)⟩
  · rintro ⟨_,hb,hw⟩
    exact ⟨⟨oA,hξ ▸ inv_pos.mpr hs,bm.mpr hb⟩,
      fun k vT vU => (cb k).mpr (hw k vT vU)⟩
theorem jT (U:Fin n -> E d) (t:ℝ) (i j:Fin n) (θ:ℝ) :
    MeasurableSet (aA U t i j θ):=by
  classical
  let W:=(Finset.univ.erase i).erase j
  have hA (k:Fin n) :
      Continuous (aC (innerSL ℝ (U i)) (innerSL ℝ (U k))) :=
    (innerSL ℝ (U i) - innerSL ℝ (U k)).continuous
  have hξ:Continuous (aB U t i) :=
    ((t⁻¹:ℝ) • innerSL ℝ (U i)).continuous
  have B3:MeasurableSet (aP U t i j):=by
    change MeasurableSet ({z | aC (innerSL ℝ (U i)) (innerSL ℝ (U j)) z = 1} ∩
      ({z | 0 < aB U t i z} ∩ {z | ‖z‖ <= aB U t i z}))
    exact (JX (hA j) Jm).measurableSet.inter
      ((J3 Jm hξ).measurableSet.inter
        (JG JM hξ).measurableSet)
  have hE:aA U t i j θ =
      aP U t i j ∩ (⋂ k:{k // k ∈ W},
        {z | 0 <= aC (innerSL ℝ (U i)) (innerSL ℝ (U k)) z + θ * bt U i j k}):=by
    ext x
    simp only [aA,mem_setOf_eq,mem_inter_iff,mem_iInter]
    constructor
    · rintro ⟨hx,cb⟩
      exact ⟨hx,fun k => cb k (Finset.mem_erase.mp
        (Finset.mem_erase.mp k.property).2).1 (Finset.mem_erase.mp k.property).1⟩
    · rintro ⟨hx,cb⟩
      exact ⟨hx,fun k vT vU =>
        cb ⟨k,Finset.mem_erase.mpr ⟨vU,Finset.mem_erase.mpr ⟨vT,Finset.mem_univ _⟩⟩⟩⟩
  rw [hE]
  exact B3.inter (MeasurableSet.iInter fun k =>
    (JG Jm ((hA k).add Jm)).measurableSet)
theorem lz (U:Fin n -> E d) (t:ℝ) (j:Fin n) :
    Measurable (aU U t j):=by
  change Measurable (fun x => (t - ⟪U j,x⟫_ℝ)⁻¹ • x)
  fun_prop
theorem pJ (U:Fin n -> E d) (t:ℝ) (i j:Fin n) :
    ∀ᵐ x ∂aE U t i j,x ∈ aZ U t i j:=by
  have Ah:=fD U t i j
  have hzero:(aE U t i j) (aZ U t i j)ᶜ = 0:=by
    rw [aE,withDensity_apply _ Ah.compl,
      Measure.restrict_restrict Ah.compl]
    simp
  exact ae_iff.mpr hzero
theorem gD
    {U:Fin n -> E d} {t:ℝ} {i j:Fin n} (ht:0 < t)
    (sO:dw U t i j) (α β:ℝ) :
    ao U t i j (aA U t i j α \ aA U t i j β) =
      aE U t i j (cC U t i j α \ cC U t i j β):=by
  change (aE U t i j).map (aU U t j) =
    ao U t i j at sO
  rw [<- sO,Measure.map_apply (lz U t j)
    ((jT U t i j α).diff (jT U t i j β))]
  apply measure_congr
  filter_upwards [pJ U t i j] with x hx
  have hα:=dV (θ:=α) ht hx
  have hβ:=dV (θ:=β) ht hx
  change ((aU U t j x ∈ aA U t i j α ∧
    aU U t j x ∉ aA U t i j β)) =
      (x ∈ cC U t i j α ∧ x ∉ cC U t i j β)
  simp only [hα,hβ]
theorem gE
    {U:Fin n -> E d} {t:ℝ} {i j:Fin n} (ht:0 < t)
    (sO:dw U t i j) (θ:ℝ) :
    aJ U t i j θ =
      ay (aE U t i j) (cC U t i j 0)
        (cC U t i j θ):=by
  simp only [aJ,ay,measureReal_def,
    gD ht sO]
end wN
section rQ
open Set MeasureTheory Filter
open scoped Topology ENNReal
variable {X:Type*} [MeasurableSpace X]
noncomputable def dc (f:X × ℝ -> ℝ) (s:X -> ℝ) (α b:ℝ) (p:X × ℝ):ℝ :=
  (if 0 < s p.1+b*p.2 then f p/(s p.1+b*p.2) else 0) *
    ((if -α*s p.1 <= p.2 then 1 else 0) - (if 0 <= p.2 then 1 else 0))
theorem n_ {f:X × ℝ -> ℝ} {s:X -> ℝ}
    (hf:Measurable f) (hs:Measurable s) (α b:ℝ) :
    Measurable (dc f s α b):=by
  have dG:Measurable (fun p:X × ℝ => s p.1+b*p.2) :=
    (hs.comp J7).add (JE.mul J2)
  have eh:Measurable (fun p:X × ℝ => -α*s p.1) :=
    JE.mul (hs.comp J7)
  exact ((hf.div dG).ite (KJ JE dG) JE).mul
    ((JE.ite (Kq eh J2) JE).sub
      (JE.ite (Kq JE J2) JE))
omit [MeasurableSpace X] in
private theorem oW {f:X × ℝ -> ℝ} {s:X -> ℝ} {α b:ℝ}
    (hα : |α*b| < (1/2:ℝ)) (hf:∀ p,|f p| <= 1) {x:X} (hx:0 < s x) (q:ℝ) :
    ‖dc f s α b (x,q)‖ <=
      (Ico (min (-α*s x) 0) (max (-α*s x) 0)).indicator (fun _ => 2/s x) q:=by
  let v:=-α*s x
  let A:=Ico (min v 0) (max v 0)
  by_cases hq:q ∈ A
  · have sW:q ∈ uIcc v 0:=⟨hq.1,hq.2.le⟩
    have he:(v * ·) '' uIcc 1 0 = uIcc v 0:=by
      rw [image_const_mul_uIcc,mul_one,mul_zero]
    rw [<- he] at sW
    obtain ⟨r,hr,rfl⟩:=sW
    have jf:r ∈ Icc 0 1:=by simpa [uIcc] using hr
    have hle:α*b*r <= |α*b| :=
      (Jr (KT _) jf.1).trans
        (KS (J6 _) jf.2)
    have dG:s x + b*(v*r) = s x*(1-α*b*r):=by dsimp [v]; ring
    have hh:s x/2 < s x+b*(v*r):=by
      rw [dG]
      nlinarith [mul_pos hx (show 0 < (1:ℝ)/2-α*b*r by linarith)]
    have hp:0 < s x+b*(v*r):=by linarith
    rw [Set.indicator_of_mem hq,dc]
    change ‖(if 0 < s x+b*(v*r) then f (x,v*r)/(s x+b*(v*r)) else 0) *
      ((if v <= v*r then 1 else 0) - (if 0 <= v*r then 1 else 0))‖ <= 2/s x
    rw [if_pos hp,Real.norm_eq_abs,abs_mul,abs_div,JL hp]
    have eh : |(if v <= v*r then (1:ℝ) else 0) - (if 0 <= v*r then 1 else 0)| <= 1:=by
      split_ifs <;> norm_num
    refine (KS (JN (J6 _) hp.le) eh).trans ?_
    apply (div_le_div_iff₀ hp hx).mpr
    nlinarith [Jr (hf (x,v*r)) hx.le]
  · rw [Set.indicator_of_notMem hq]
    have he:(if v <= q then (1:ℝ) else 0) - (if 0 <= q then 1 else 0) = 0:=by
      by_cases h:v <= 0
      · change q ∉ Ico (min v 0) (max v 0) at hq
        rw [min_eq_left h,LS h] at hq
        have hh:v <= q ↔ 0 <= q:=by
          constructor
          · intro ha
            by_contra! hb
            exact hq ⟨ha,hb⟩
          · exact h.trans
        simp [hh]
      · have h':=Lo (not_le.mp h)
        change q ∉ Ico (min v 0) (max v 0) at hq
        rw [LR h',max_eq_left h'] at hq
        have hh:0 <= q ↔ v <= q:=by
          constructor
          · intro ha
            by_contra! hb
            exact hq ⟨ha,hb⟩
          · exact h'.trans
        simp [hh]
    change ‖(if 0 < s x+b*q then f (x,q)/(s x+b*q) else 0) *
      ((if v <= q then 1 else 0) - (if 0 <= q then 1 else 0))‖ <= 0
    rw [he,mul_zero,norm_zero]
theorem oa (μ:Measure X) [IsFiniteMeasure μ]
    {f:X × ℝ -> ℝ} {s:X -> ℝ} {α b:ℝ}
    (hα : |α*b| < (1/2:ℝ)) (hf:∀ p,|f p| <= 1)
    (HQ:Measurable f) (z8:Measurable s) (hs:∀ᵐ x ∂μ,0 < s x) :
    Integrable (dc f s α b) (μ.prod volume):=by
  let G:=dc f s α b
  have Ai:Measurable G:=n_ HQ z8 α b
  have hx (x:X) (hx:0 < s x) :
      Integrable (fun q:ℝ => G (x,q)) ∧
        (∫ q:ℝ,‖G (x,q)‖) <= 2*|α|:=by
    let v:=-α*s x
    let A:=Ico (min v 0) (max v 0)
    let H:=A.indicator (fun _ => 2/s x)
    have ng:MeasurableSet A:=Ku
    have B4:volume A ≠ ⊤:=by simp [A,Real.volume_Ico]
    have hH:Integrable H:=(integrable_indicator_iff ng).mpr (integrableOn_const B4)
    have hb:∀ q:ℝ,‖G (x,q)‖ <= H q:=oW hα hf hx
    have yS:AEStronglyMeasurable (fun q:ℝ => G (x,q)) volume :=
      (Ai.comp (JE.prodMk Lc)).aestronglyMeasurable
    have hint:Integrable (fun q:ℝ => G (x,q)):=hH.mono' yS (Eventually.of_forall hb)
    refine ⟨hint,(integral_mono_ae hint.norm hH (Eventually.of_forall hb)).trans ?_⟩
    rw [show H = A.indicator (fun _ => 2/s x) from rfl,integral_indicator_const _ ng]
    have B5:volume.real A = |v|:=by
      rw [measureReal_def,show volume A = ENNReal.ofReal (max v 0-min v 0) from Real.volume_Ico]
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_max))]
      by_cases h:0 <= v
      · simp [max_eq_left h,LR h,JW h]
      · have hh:=Lo (not_le.mp h)
        simp [LS hh,min_eq_left hh,abs_of_nonpos hh]
    rw [B5,Ju,show |v| = |α| * s x from
      by rw [show v = -α*s x from rfl,abs_mul,abs_neg,JL hx]]
    field_simp
    exact le_rfl
  rw [integrable_prod_iff Ai.aestronglyMeasurable]
  constructor
  · filter_upwards [hs] with x j_
    exact (hx x j_).1
  · apply (integrable_const (2*|α|)).mono'
    · exact Ai.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    · filter_upwards [hs] with x j_
      rw [Real.norm_eq_abs,JW (integral_nonneg fun _ => Jw _)]
      exact (hx x j_).2
private theorem kt {μ:Measure X} {A B:Set X}
    (hA:MeasurableSet A) (hB:MeasurableSet B) (h:Integrable (gl A B) μ) :
    a9 μ A B:=by
  classical
  have hs (S:Set X) (hS:MeasurableSet S) (hle:∀ x,‖S.indicator (fun _ => (1:ℝ)) x‖ <=
      ‖gl A B x‖):μ S ≠ ⊤:=by
    have hi:Integrable (S.indicator (fun _ => (1:ℝ))) μ :=
      h.norm.mono' (stronglyMeasurable_const.indicator hS).aestronglyMeasurable
        (Eventually.of_forall hle)
    have su:=(integrableOn_const_iff (C:=(1:ℝ))).mp ((integrable_indicator_iff hS).mp hi)
    rcases su with hz | hf
    · norm_num at hz
    · exact hf.ne
  constructor
  · apply hs _ (hA.diff hB)
    intro x
    by_cases ha:x ∈ A <;> by_cases hb:x ∈ B <;> simp [gl,ha,hb]
  · apply hs _ (hB.diff hA)
    intro x
    by_cases ha:x ∈ A <;> by_cases hb:x ∈ B <;> simp [gl,ha,hb]
noncomputable def a1 (μ:Measure X) (s:X -> ℝ) (b:ℝ) :
    Measure (X × ℝ) :=
  (μ.prod volume).withDensity (fun p => ENNReal.ofReal
    (if 0 < s p.1+b*p.2 then (s p.1+b*p.2)⁻¹ else 0))
def cv (C:Set (X × ℝ)) (s:X -> ℝ) (α:ℝ):Set (X × ℝ) :=
  C ∩ {p | -α*s p.1 <= p.2}
theorem fO (μ:Measure X) [IsFiniteMeasure μ]
    {s:X -> ℝ} {C:Set (X × ℝ)} {α b:ℝ} (hα : |α*b| < (1/2:ℝ))
    (hs:Measurable s) (tD:∀ᵐ x ∂μ,0 < s x) (hC:MeasurableSet C) :
    a9 (a1 μ s b) (cv C s 0) (cv C s α) ∧
      ay (a1 μ s b) (cv C s 0) (cv C s α) =
        ∫ x,(∫ q in (-α*s x)..0,
          if 0 < s x+b*q then C.indicator (fun _ => (1:ℝ)) (x,q) / (s x+b*q) else 0) ∂μ:=by
  classical
  let g:=C.indicator (fun _ => (1:ℝ))
  let A:=cv C s 0
  let B:=cv C s α
  let ρ:X × ℝ -> ℝ≥0∞:=fun p => ENNReal.ofReal
    (if 0 < s p.1+b*p.2 then (s p.1+b*p.2)⁻¹ else 0)
  let μw:=a1 μ s b
  have dG:Measurable (fun p:X × ℝ => s p.1+b*p.2) :=
    (hs.comp J7).add (JE.mul J2)
  have hρ:Measurable ρ :=
    ((dG.inv.ite (KJ JE dG) JE).ennreal_ofReal)
  have xJ:∀ᵐ p ∂μ.prod volume,ρ p < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have ng (a:ℝ):MeasurableSet (cv C s a) :=
    hC.inter (Kq (JE.mul (hs.comp J7)) J2)
  have xK:(fun p => (ρ p).toReal • gl A B p) = dc g s α b:=by
    funext p
    by_cases hp:p ∈ C
    · by_cases h:0 < s p.1 + b*p.2
      · rw [dc,if_pos h]
        simp only [ρ,if_pos h,ENNReal.toReal_ofReal (inv_nonneg.mpr h.le),Ju,gl,
          A,B,cv,indicator_apply,mem_inter_iff,hp,true_and,mem_setOf_eq,LO,
          zero_mul,g,Kz,if_true,one_mul]
      · simp [ρ,h,dc]
    · simp [gl,A,B,cv,hp,dc,g]
  have hi:Integrable (dc g s α b) (μ.prod volume):=by
    apply oa μ hα _ (JE.indicator hC) hs tD
    intro p
    by_cases hp:p ∈ C <;> simp [hp]
  have HS:Integrable (gl A B) μw :=
    (integrable_withDensity_iff_integrable_smul' hρ xJ).mpr (xK ▸ hi)
  have dC:=kt (ng 0) (ng α) HS
  refine ⟨dC,?_⟩
  rw [cM μw (ng 0) (ng α) dC]
  change (∫ p,gl A B p ∂((μ.prod volume).withDensity ρ)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hρ xJ,xK,integral_prod _ hi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  exact jR
    (fun q => if 0 < s x+b*q then g (x,q)/(s x+b*q) else 0) 0 (-α*s x)
theorem nh (μ:Measure X) [SFinite μ] {B:Set X}
    (hB:MeasurableSet B) (s:X -> ℝ) (b:ℝ) :
    a1 (μ.restrict B) s b =
      (a1 μ s b).restrict (B ×ˢ univ):=by
  rw [a1,a1,
    restrict_withDensity (hB.prod MeasurableSet.univ),
    <- Measure.prod_restrict,Measure.restrict_univ]
theorem oK {z q:ℝ}
    (h:(z <= q ∧ ¬ 0 <= q) ∨ (0 <= q ∧ ¬ z <= q)):q ∈ uIcc z 0:=by
  rcases h with (⟨h1,h2⟩ | ⟨h1,h2⟩)
  · exact ⟨(LC _ _).trans h1,((not_le.mp h2).le).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans h1,((not_le.mp h2).le).trans (le_max_left _ _)⟩
theorem kH (μ:Measure X) [SFinite μ]
    {C:Set (X × ℝ)} {B:Set X} {s:X -> ℝ} {α b:ℝ}
    (hB:MeasurableSet B) (hs:Measurable s) (hC:MeasurableSet C)
    (Aj:∀ p ∈ C,p.1 ∈ B) (hα : |α*b| < 1) :
    (let B':=B ∩ {x | 0 < s x}
     let M:=a1 μ s b
     let M':=a1 (μ.restrict B') s b
     let A:=cv C s 0
     let D:=cv C s α
     M (D \ A) = M' (D \ A) ∧ M (A \ D) = M' (A \ D)):=by
  let B':=B ∩ {x | 0 < s x}
  let S:Set (X × ℝ):=B' ×ˢ univ
  let M:=a1 μ s b
  let M':=a1 (μ.restrict B') s b
  let A:=cv C s 0
  let D:=cv C s α
  have Dj:MeasurableSet B':=hB.inter (KJ JE hs)
  have hS:MeasurableSet S:=Dj.prod MeasurableSet.univ
  have hR:M' = M.restrict S:=nh μ Dj s b
  have ng (a:ℝ):MeasurableSet (cv C s a) :=
    hC.inter (Kq (JE.mul (hs.comp J7)) J2)
  have Ak (K:Set (X × ℝ)) (Al:MeasurableSet K)
      (hK:∀ q ∈ K,q ∈ C ∧ q.2 ∈ uIcc (-α*s q.1) 0):M K = M' K:=by
    have hz:M (K \ S) = 0:=by
      rw [show M = a1 μ s b from rfl,
        a1,withDensity_apply _ (Al.diff hS)]
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ae_restrict_mem (Al.diff hS)] with q hq
      have dB:=hK q hq.1
      have hn:¬ 0 < s q.1:=by
        intro h
        exact hq.2 ⟨⟨Aj q dB.1,h⟩,mem_univ _⟩
      have he:((-α*s q.1) * ·) '' uIcc 1 0 = uIcc (-α*s q.1) 0:=by
        rw [image_const_mul_uIcc,mul_one,mul_zero]
      have hm:=dB.2
      rw [<- he] at hm
      obtain ⟨r,hr,hh⟩:=hm
      have jf:r ∈ Icc 0 1:=by simpa [uIcc] using hr
      have kj:¬ 0 < s q.1+b*q.2:=by
        rw [<- hh]
        exact fun hp => hn ((gC jf.1 jf.2 hα).mp hp)
      simp [kj]
    rw [hR,Measure.restrict_apply Al,<- measure_inter_add_diff (μ:=M) K hS,hz,add_zero]
  change M (D \ A) = M' (D \ A) ∧ M (A \ D) = M' (A \ D)
  constructor
  · apply Ak _ ((ng α).diff (ng 0))
    intro q hq
    have hr : -α*s q.1 <= q.2:=hq.1.2
    have s4:¬ 0 <= q.2:=by
      intro h0
      exact hq.2 ⟨hq.1.1,by simpa using h0⟩
    exact ⟨hq.1.1,oK (Or.inl ⟨hr,s4⟩)⟩
  · apply Ak _ ((ng 0).diff (ng α))
    intro q hq
    have s4:0 <= q.2:=by simpa using hq.1.2
    have hr:¬ -α*s q.1 <= q.2:=fun h => hq.2 ⟨hq.1.1,h⟩
    exact ⟨hq.1.1,oK (Or.inr ⟨s4,hr⟩)⟩
theorem pK (μ:Measure X) [IsFiniteMeasure μ]
    {s:X -> ℝ} {C:ℝ -> Set (X × ℝ)} {a δ b:ℝ} (ha:0 < a)
    (hs:Measurable s) (tD:∀ᵐ x ∂μ,0 < s x)
    (hC:∀ θ,MeasurableSet (C θ))
    (kT:∀ᵐ p ∂(μ.prod ((volume:Measure ℝ).restrict (Ioc 0 1))),
      Tendsto (fun θ => (C θ).indicator (fun _ => (1:ℝ))
        (p.1,(-b0 a δ b θ*s p.1)*p.2))
        (𝓝[≠] (0:ℝ)) (𝓝 ((C 0).indicator (fun _ => (1:ℝ)) (p.1,0)))) :
    HasDerivAt (fun θ => ay (a1 μ s b)
      (cv (C θ) s 0) (cv (C θ) s (b0 a δ b θ)))
      (δ/a * ∫ x,(C 0).indicator (fun _ => (1:ℝ)) (x,0) ∂μ) 0:=by
  let α:=b0 a δ b
  let f:ℝ -> X -> ℝ -> ℝ:=fun θ x q => (C θ).indicator (fun _ => (1:ℝ)) (x,q)
  have hf (θ:ℝ):Measurable (fun p:X × ℝ => f θ p.1 ((-α θ*s p.1)*p.2)):=by
    change Measurable ((C θ).indicator (fun _ => (1:ℝ)) ∘
      fun p:X × ℝ => (p.1,(-α θ*s p.1)*p.2))
    exact (JE.indicator (hC θ)).comp
      (J7.prodMk ((JE.mul (hs.comp J7)).mul J2))
  have hb:∀ θ (p:X × ℝ),|f θ p.1 ((-α θ*s p.1)*p.2)| <= 1:=by
    classical
    intro θ p
    unfold f
    rw [indicator_apply]
    split_ifs <;> norm_num
  have kp:=oV μ (f:=f) (f₀:=fun x => f 0 x 0) (b:=b) ha tD (Eventually.of_forall hf) hb kT
  apply kp.congr_of_eventuallyEq
  have ux:ContinuousAt α 0:=by
    change ContinuousAt (fun θ:ℝ => θ*δ/(a+θ*δ*b)) 0
    fun_prop (disch:=simp [ha.ne'])
  have ou:Tendsto (fun θ:ℝ => |α θ*b|) (𝓝 (0:ℝ)) (𝓝 0):=by
    simpa [α,b0] using (ux.tendsto.mul_const b).abs
  filter_upwards [ou.eventually_lt KC (show (0:ℝ) < 1/2 by norm_num)]
    with θ hθ
  exact (fO μ hθ hs tD (hC θ)).2
end rQ
section q3
open Filter
open scoped Topology
theorem jb {ι:Type*} [Finite ι]
    {g:ι -> ℝ -> ℝ} (e3:∀ k,ContinuousAt (g k) 0)
    (eH:∀ k,g k 0 ≠ 0) :
    ∀ᶠ θ in 𝓝 (0:ℝ),(∀ k,0 <= g k θ) ↔ (∀ k,0 <= g k 0):=by
  have hg (k:ι):∀ᶠ θ in 𝓝 (0:ℝ),0 <= g k θ ↔ 0 <= g k 0:=by
    rcases Ky (eH k) with h | h
    · filter_upwards [(e3 k).tendsto.eventually_lt KC h] with θ hθ
      simp [not_le.mpr hθ,not_le.mpr h]
    · filter_upwards [KC.eventually_lt (e3 k).tendsto h] with θ hθ
      simp [hθ.le,h.le]
  filter_upwards [Filter.eventually_all.mpr hg] with θ h
  exact KR h
end q3
section sv
open Set
open scoped Topology InnerProductSpace
theorem lW {m m':ℝ -> ℝ} {c:ℝ}
    (hd:HasDerivWithinAt m' c (Icc (0:ℝ) 1) 0)
    (sH:∀ θ ∈ Icc (0:ℝ) 1,m θ = m 1 + m' (1 - θ)) :
    HasDerivWithinAt m (-c) (Icc (0:ℝ) 1) 1:=by
  have yc:HasDerivAt (fun θ:ℝ => 1-θ) (-1) 1:=by
    exact (hasDerivAt_id' (x:=(1:ℝ))).const_sub 1
  have sA:MapsTo (fun θ:ℝ => 1-θ) (Icc 0 1) (Icc 0 1):=fun θ hθ =>
    ⟨sub_nonneg.mpr hθ.2,sub_le_self _ hθ.1⟩
  have hc:=hd.comp_of_eq 1 yc.hasDerivWithinAt sA (by norm_num)
  have hc':HasDerivWithinAt (fun θ => m 1 + m' (1-θ)) (-c) (Icc (0:ℝ) 1) 1:=by
    simpa [Function.comp_def] using hc.const_add (m 1)
  exact hc'.congr sH (sH 1 ⟨J9,le_rfl⟩)
theorem g8
    {n d:ℕ} {U:Fin n -> E d} {t:ℝ} {i j:Fin n} (hij:i ≠ j)
    (qn:HasDerivWithinAt (aJ U t i j)
      (ak d U t i j - ak d U t i i) (Icc (0:ℝ) 1) 0)
    (Am:HasDerivWithinAt (aJ U t j i)
      (ak d U t j i - ak d U t j j) (Icc (0:ℝ) 1) 0)
    (sH:∀ θ ∈ Icc (0:ℝ) 1,aJ U t i j θ =
      aJ U t i j 1 + aJ U t j i (1-θ)) :
    dN U t i j:=by
  refine ⟨qn,?_⟩
  have fk:ak d U t j i = ak d U t i j:=by
    simpa [ak,hij,hij.symm] using d9 d U t j i
  simpa only [fk,neg_sub] using lW Am sH
end sv
end ag
namespace ag
noncomputable section
open Set MeasureTheory
open scoped ENNReal InnerProductSpace RealInnerProductSpace
variable {n d:ℕ}
theorem iI {X Y:Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ:Measure X} {ν:Measure Y}
    {f:X -> Y} (hf:MeasurePreserving f μ ν) {A B:Set Y}
    (hA:MeasurableSet A) (hB:MeasurableSet B) :
    ay μ (f ⁻¹' A) (f ⁻¹' B) = ay ν A B:=by
  unfold ay Measure.real
  rw [<- preimage_diff,<- preimage_diff,hf.measure_preimage (hB.diff hA).nullMeasurableSet,
    hf.measure_preimage (hA.diff hB).nullMeasurableSet]
set_option maxHeartbeats 450000 in
theorem lA {U:Fin n -> E d} {t:ℝ} {i j k:Fin n}
    (hd:2 <= d) (hU:ai U) (hinj:Function.Injective U)
    (ht:0 < t) (hij:i ≠ j) (bk:k ≠ i) (bC:k ≠ j) (θ:ℝ) :
    aJ U t i j θ =
      aJ U t i j 1 + aJ U t j i (1-θ):=by
  let C:=aA U t i j
  let D:=aA U t j i
  let μ:=ao U t i j
  let ν:=ao U t j i
  let R:=bS U i j
  have hc:⟪U i,U j⟫_ℝ ≠ 1:=(dh U hU hinj hij).ne
  have hρ:MeasurePreserving R μ ν:=j7 hU hc
  have hC (s:ℝ):MeasurableSet (C s):=by
    change MeasurableSet (aA U t i j s)
    rw [<- bF U t bk bC s]
    exact (cP ..).measurableSet
  have hD (s:ℝ):MeasurableSet (D s):=by
    change MeasurableSet (aA U t j i s)
    rw [<- bF U t bC bk s]
    exact (cP ..).measurableSet
  have dC (s:ℝ):a9 μ (C 0) (C s):=by
    obtain ⟨h₁,h₂⟩:=iW hd hU hinj ht hij s
    exact ⟨h₂,h₁⟩
  have B6:a9 μ (C 1) (C θ) :=
    (show a9 μ (C 1) (C 0) from ⟨(dC 1).2,(dC 1).1⟩).trans (dC θ)
  have B7:R ⁻¹' D 0 = C 1:=by
    simpa only [Ks] using il (t:=t) hU hc 1
  have B8:R ⁻¹' D (1-θ) = C θ:=il hU hc θ
  have i6:ay μ (C 1) (C θ) =
      ay ν (D 0) (D (1-θ)):=by
    calc
      ay μ (C 1) (C θ) = ay μ (R ⁻¹' D 0) (R ⁻¹' D (1-θ)) :=
        congrArg₂ (ay μ) B7.symm B8.symm
      _ = _:=iI hρ (hD 0) (hD (1-θ))
  exact (lV μ (hC 0) (hC 1) (hC θ) (dC 1) B6).trans
    (congrArg (ay μ (C 0) (C 1) + ·) i6)
end
end ag
namespace ag
noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal
theorem jn {n:ℕ} (hn:3 <= n) (i j:Fin n) :
    ∃ k:Fin n,k ≠ i ∧ k ≠ j:=by
  classical
  let S:Finset (Fin n):={i,j}
  have zi:S.card <= 2:=by
    have h:=Finset.card_insert_le j ({i}:Finset (Fin n))
    simpa [S,Finset.pair_comm] using h
  have hc:S.card < (Finset.univ:Finset (Fin n)).card:=by
    rw [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨k,_,hk⟩:=Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨k,fun he => hk (by simp [S,he]),fun he => hk (by simp [S,he])⟩
def lX:Prop :=
  ∀ {n d:ℕ} (U:Fin n -> E d) {t:ℝ},3 <= n -> 3 <= d -> 0 < t -> t < 1 ->
    ai U -> Function.Injective U ->
    (∀ l,∑ k,ak d U t l k • U k = 0) ->
    ∀ i j,a8 (ak d U t) i j ->
      HasDerivWithinAt (aJ U t i j)
        (ak d U t i j - ak d U t i i) (Icc (0:ℝ) 1) 0
theorem gP (H:dF)
    (L:lX):cL:=by
  apply d3 H
  · intro n d U t hn ea ht hm hi i j hij
    obtain ⟨k,bk,bC⟩:=jn hn i j
    obtain ⟨bH,bI⟩:=jJ hm.1 hi hij
    exact mI hm.1 hi (cH hn ea ht)
      ht.1 hij.1 bk bC bH bI
  · intro n d U t hn ea ht hm hi i j hij
    obtain ⟨bH,bI⟩:=jJ hm.1 hi hij
    exact kr (cH hn ea ht)
      (hm.1 i) (hm.1 j) ht.1 bH bI
  · intro n d U t hn ea ht hm hi i j hij
    have hd:=cH hn ea ht
    have gf:=ht.2.1.trans (f3 hn)
    have iU:=i_ H hd ht.1 gf hm hi
    obtain ⟨k,bk,bC⟩:=jn hn i j
    have jg:a8 (ak d U t) j i:=by
      refine ⟨hij.1.symm,?_⟩
      simpa [ak,hij.1,hij.1.symm,
        d9 d U t j i] using hij.2
    exact g8 hij.1
      (L U hn hd ht.1 gf hm.1 hi iU i j hij) (L U hn hd ht.1 gf hm.1 hi iU j i jg)
      (fun θ _ => lA (by omega) hm.1 hi ht.1 hij.1 bk bC θ)
end
end ag
namespace ag
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace RealInnerProductSpace Pointwise
variable {n d:ℕ}
def aq (u:E d):Submodule ℝ (E d):=(ℝ ∙ u)ᗮ
def a3 (t:ℝ):ℝ:=Real.sqrt (1 - t ^ 2)
def c3 (u:E d) (t:ℝ)
    (z:sphere (0:aq u) 1):E d :=
  t • u + a3 t • ((z:aq u):E d)
def dW (U:Fin n -> E d) (t:ℝ) (i:Fin n) (v:E d):ℝ :=
  -(a3 t ^ (d - 2) *
    ∫ z in c3 (U i) t ⁻¹' facet U t i,
      ⟪v,((z:aq (U i)):E d)⟫_ℝ
      ∂((volume:Measure (aq (U i))).toSphere))
def ld (U:Fin n -> E d) (t:ℝ):Prop :=
  ∀ i v,⟪U i,v⟫_ℝ = 0 ->
    HasDerivAt (fun h =>
      (aS d univ).toReal * (cdf (cn U i v h) t).toReal)
      (dW U t i v) 0
def mw (U:Fin n -> E d) (t:ℝ):Prop :=
  ∀ i v,⟪U i,v⟫_ℝ = 0 ->
    dW U t i v = ∑ j,ak d U t i j * ⟪v,U j⟫_ℝ
theorem fx
    {U:Fin n -> E d} {t:ℝ}
    (Ao:ld U t) (kQ:mw U t) :
    du U t (aS d univ).toReal (ak d U t):=by
  intro i v hv
  rw [<- kQ i v hv]
  exact Ao i v hv
end
end ag
namespace ag
noncomputable section
open Set Metric MeasureTheory Filter Matrix
open scoped ENNReal InnerProductSpace RealInnerProductSpace BigOperators Pointwise Topology
section yd
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
theorem eM (hd:2 <= Module.finrank ℝ V)
    {v:V} (hv:v ≠ 0) (a:ℝ) :
    (volume:Measure V).toSphere {x | ⟪v,(x:V)⟫_ℝ = a} = 0:=by
  let m:=Module.finrank ℝ V
  let f:V ≃ₗᵢ[ℝ] E m:=(stdOrthonormalBasis ℝ V).repr
  let w:=f v
  have vm:0 < ‖w‖:=norm_pos_iff.mpr (by simpa [w] using hv)
  let u:=‖w‖⁻¹ • w
  let t:=a / ‖w‖
  have hu:‖u‖ = 1:=by
    change ‖‖w‖⁻¹ • w‖ = 1
    rw [Jy,Real.norm_of_nonneg (inv_nonneg.mpr vm.le),JA vm.ne']
  have heq (x:V):⟪v,x⟫_ℝ = a ↔ ⟪u,f x⟫_ℝ = t:=by
    change ⟪v,x⟫_ℝ = a ↔ ⟪‖f v‖⁻¹ • f v,f x⟫_ℝ = a / ‖f v‖
    rw [Jo,f.inner_map_map,<- JR]
    exact (div_left_inj' (show ‖f v‖ ≠ 0 from vm.ne')).symm
  have hzero:av m (cZ u t) = 0:=by
    by_cases ht : |t| <= 1
    · exact lO hd hu ht
    · have t7:cZ u t = ∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx,hi⟩
        have mY:‖x‖ = 1:=by simpa [Metric.mem_sphere] using hx
        change ⟪u,x⟫_ℝ = t at hi
        have h:=JK u x
        rw [hi,hu,mY,mul_one] at h
        exact ht h
      simp [t7]
  have Aq:(volume:Measure (E m)) (bX (cZ u t)) = 0:=by
    rw [cJ (fj u t)] at hzero
    change (aS m univ)⁻¹ * ((m:ℝ≥0∞) * volume
      (bX (cZ u t))) = 0 at hzero
    have ym:(m:ℝ≥0∞) ≠ 0:=by exact_mod_cast (show m ≠ 0 by omega)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left
      (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)))).resolve_left ym
  let A:Set (sphere (0:V) 1):={x | ⟪v,(x:V)⟫_ℝ = a}
  have hA:MeasurableSet A :=
    (JX (Jm.inner Kp) Jm).measurableSet
  have u3:(Ioo (0:ℝ) 1 • (Subtype.val '' A):Set V) =
      f ⁻¹' bX (cZ u t):=by
    ext x
    constructor
    · rintro ⟨r,hr,y,⟨z,hz,rfl⟩,rfl⟩
      refine ⟨r,hr,f z,⟨?_,?_,(heq z).mp hz⟩,(f.map_smul _ _).symm⟩
      · have hs:=z.property
        simpa [Metric.mem_sphere,f.norm_map] using hs
      · have hs:=z.property
        simpa [Metric.mem_sphere,f.norm_map] using hs
    · rintro ⟨r,hr,y,⟨hy,_,HT⟩,HU⟩
      have tI:f.symm y ∈ sphere (0:V) 1:=by
        simpa [Metric.mem_sphere] using hy
      let z:sphere (0:V) 1:=⟨f.symm y,tI⟩
      refine ⟨r,hr,z,⟨z,?_,rfl⟩,?_⟩
      · change ⟪v,(z:V)⟫_ℝ = a
        apply (heq z).mpr
        change ⟪u,f (f.symm y)⟫_ℝ = t
        rw [f.apply_symm_apply]
        exact HT
      · apply f.injective
        rw [f.map_smul]
        simpa [z] using HU
  change (volume:Measure V).toSphere A = 0
  rw [Measure.toSphere_apply' _ hA,u3,
    f.measurePreserving.measure_preimage
      (jz (fj u t)).nullMeasurableSet,
    Aq,mul_zero]
end yd
section rR
variable {d n:ℕ} {U:Fin n -> E d} {t:ℝ}
theorem cU {u x:E d} :
    x ∈ aq u ↔ ⟪u,x⟫_ℝ = 0:=by
  rw [aq,Submodule.mem_orthogonal_singleton_iff_inner_right]
theorem iJ {u:E d} (hu:‖u‖ = 1) :
    Module.finrank ℝ (aq u) = d - 1:=by
  have HV:u ≠ 0:=norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have h:=(ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [JY HV,Jt,Fintype.card_fin] at h
  unfold aq
  omega
theorem ej {t:ℝ} (ht : |t| < 1):0 < a3 t:=by
  apply Real.sqrt_pos.mpr
  rw [abs_lt] at ht
  nlinarith [mul_pos (sub_pos.mpr ht.2) (by linarith [ht.1]:0 < 1 + t)]
theorem p_ {t:ℝ} (ht : |t| < 1):a3 t ^ 2 = 1 - t ^ 2:=by
  apply Real.sq_sqrt
  rw [abs_lt] at ht
  nlinarith [mul_pos (sub_pos.mpr ht.2) (by linarith [ht.1]:0 < 1 + t)]
def bO (U:Fin n -> E d) (hU:ai U) (i j:Fin n) :
    aq (U i) :=
  ⟨U j - ⟪U i,U j⟫_ℝ • U i,cU.mpr (by
    rw [Js,Jk,Jl,hU i]
    ring)⟩
def aV (U:Fin n -> E d) (t:ℝ) (i j:Fin n):ℝ :=
  t * (1 - ⟪U i,U j⟫_ℝ)
theorem fS (hU:ai U) (hinj:Function.Injective U)
    (ht:0 < t) {i j:Fin n} (hij:i ≠ j) :
    0 < aV U t i j:=by
  have hp:=sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hinj.ne hij)))
  rw [Kx,hU,hU] at hp
  exact mul_pos ht (by linarith)
theorem dY (hU:ai U) (i j:Fin n)
    (x:aq (U i)) :
    ⟪bO U hU i j,x⟫_ℝ = ⟪U j,(x:E d)⟫_ℝ:=by
  change ⟪U j - ⟪U i,U j⟫_ℝ • U i,(x:E d)⟫_ℝ = _
  rw [JC,Jo,cU.mp x.property,mul_zero,K7]
theorem qw (hU:ai U) (i j:Fin n) :
    ‖bO U hU i j‖ = Real.sqrt (1 - ⟪U i,U j⟫_ℝ ^ 2):=by
  change ‖U j - ⟪U i,U j⟫_ℝ • U i‖ = _
  rw [<- Real.sqrt_sq (Jw (U j - ⟪U i,U j⟫_ℝ • U i))]
  congr 1
  rw [Kx,Jy,Real.norm_eq_abs,hU,hU,mul_one,
    sq_abs,Jk,<- Jq (U i) (U j)]
  ring
theorem oX (hU:ai U) (i:Fin n)
    (x:aq (U i)) :
    t • U i + (x:E d) ∈ facet U t i ↔
      ∀ j,⟪bO U hU i j,x⟫_ℝ <= aV U t i j:=by
  simp only [dv,bb,Jp,Jk,
    cU.mp x.property,add_zero,Jl,hU i,
    one_pow,mul_one,and_true,dY]
  constructor
  · intro h j
    have hj:=h j
    rw [Jq (U i) (U j)] at hj
    unfold aV
    linarith
  · intro h j
    have hj:=h j
    unfold aV at hj
    rw [Jq (U i) (U j)]
    linarith
theorem oY (hU:ai U) (i:Fin n)
    (x:aq (U i)) :
    ‖t • U i + (x:E d)‖ ^ 2 = t ^ 2 + ‖x‖ ^ 2:=by
  rw [JI,Jo,cU.mp x.property,
    Jy,Real.norm_eq_abs,hU i,mul_one,sq_abs,mul_zero,mul_zero,add_zero]
  rfl
theorem g9 (hU:ai U) (i:Fin n)
    (ht : |t| < 1) (x:aq (U i)) :
    t • U i + (x:E d) ∈ ball 0 1 ↔ x ∈ ball 0 (a3 t):=by
  simp only [Metric.mem_ball,Kj]
  have k2:=oY (t:=t) hU i x
  rw [<- Ly (Jw _) J9,
    <- Ly (Jw _) (ej ht).le,p_ ht]
  constructor <;> intro h <;> nlinarith only [h,k2]
theorem ob (hU:ai U) (hinj:Function.Injective U)
    (ht:0 < t) {i j k:Fin n} (hij:i ≠ j) (pZ:i ≠ k) (sw:j ≠ k) :
    aV U t i k • bO U hU i j ≠
      aV U t i j • bO U hU i k:=by
  let b:=aV U t i j
  let c:=aV U t i k
  have hb:0 < b:=fS hU hinj ht hij
  have hc:0 < c:=fS hU hinj ht pZ
  intro he
  have h:=congrArg (fun x:aq (U i) => (x:E d)) he
  change c • (U j - ⟪U i,U j⟫_ℝ • U i) =
    b • (U k - ⟪U i,U k⟫_ℝ • U i) at h
  have h₀:c * ⟪U i,U j⟫_ℝ + b = b * ⟪U i,U k⟫_ℝ + c:=by
    dsimp [b,c,aV]
    ring
  have ui:c • (U j - U i) = b • (U k - U i):=by
    have h₁:=congrArg (fun x:E d => x + (c * ⟪U i,U j⟫_ℝ) • U i) h
    simp only [LN,JH,JO] at h₁
    have h₂:c • U j - c • U i =
        b • U k + ((c * ⟪U i,U j⟫_ℝ - b * ⟪U i,U k⟫_ℝ) - c) • U i:=by
      rw [h₁,LL,LL]
      abel
    have h₃:(c * ⟪U i,U j⟫_ℝ - b * ⟪U i,U k⟫_ℝ) - c = -b:=by linarith
    rw [h₃,neg_smul,<- LJ,<- LN] at h₂
    simpa only [LN] using h₂
  have Ar:‖U j - U i‖ ^ 2 = 2 * (b / t):=by
    rw [Kx,hU i,hU j,Jq (U i) (U j)]
    dsimp [b,aV]
    rw [mul_div_cancel_left₀ _ ht.ne']
    ring
  have HW:‖U k - U i‖ ^ 2 = 2 * (c / t):=by
    rw [Kx,hU i,hU k,Jq (U i) (U k)]
    dsimp [c,aV]
    rw [mul_div_cancel_left₀ _ ht.ne']
    ring
  have hn:=congrArg (fun x:E d => ‖x‖ ^ 2) ui
  simp only [Jy,Real.norm_of_nonneg hb.le,Real.norm_of_nonneg hc.le,
    mul_pow,Ar,HW] at hn
  have HX:c = b:=by
    have As:=congrArg (fun x:ℝ => x * t) hn
    field_simp [ht.ne'] at As
    exact As
  rw [HX] at ui
  have pT:U j - U i = U k - U i:=(smul_right_injective _ hb.ne') ui
  exact hinj.ne sw (by simpa using congrArg (fun x:E d => x + U i) pT)
end rR
end
end ag
namespace ag
noncomputable section
open Set Metric MeasureTheory
open scoped InnerProductSpace Pointwise ENNReal BigOperators
variable {n d:ℕ} {U:Fin n -> E d} {t:ℝ}
def cm (U:Fin n -> E d) (t:ℝ) (i:Fin n) (y:aq (U i)) :
    E d:=t • U i + (y:E d)
theorem oc (U:Fin n -> E d) (t:ℝ) (i:Fin n) :
    Isometry (cm U t i):=by
  apply Isometry.of_dist_eq
  intro x y
  rw [cm,cm,dist_add_left]
  rfl
theorem f0 (hU:ai U) (i j:Fin n)
    (y:aq (U i)) :
    ⟪U j,cm U t i y⟫_ℝ = t ↔
      ⟪bO U hU i j,y⟫_ℝ = aV U t i j:=by
  rw [cm,Jp,Jk,dY,
    aV,Jq (U i) (U j)]
  constructor <;> intro h <;> linarith only [h]
theorem oL (hU:ai U) (i:Fin n)
    (y:aq (U i)) :
    ⟪bO U hU i i,y⟫_ℝ <= aV U t i i:=by
  rw [dY,cU.mp y.property,aV,
    Jl,hU i]
  simp
theorem ek (hU:ai U) (i:Fin n)
    (y:aq (U i)) :
    cm U t i y ∈ facet U t i ↔
      ∀ j,j ≠ i -> ⟪bO U hU i j,y⟫_ℝ <= aV U t i j:=by
  rw [cm,oX hU]
  constructor
  · exact fun h j _ => h j
  · intro h j
    by_cases hj:j = i
    · subst j
      exact oL hU i y
    · exact h j hj
def g_ (U:Fin n -> E d) (hU:ai U) (t:ℝ)
    (i j:Fin n):Set (aq (U i)) :=
  {y | ‖y‖ < a3 t ∧
    ⟪bO U hU i j,y⟫_ℝ = aV U t i j ∧
      ∀ k,k ≠ i -> ⟪bO U hU i k,y⟫_ℝ <= aV U t i k}
theorem nj (hU:ai U) (ht : |t| < 1)
    (i j:Fin n) :
    cm U t i '' g_ U hU t i j =
      di U t i j ∩ ball (0:E d) 1:=by
  ext x
  constructor
  · rintro ⟨y,⟨cK,cb,ye⟩,rfl⟩
    have hf:=(ek hU i y).mpr ye
    have hp:cm U t i y ∈ bU U t:=(dv.mp hf).1
    have hj:=(f0 hU i j y).mpr cb
    exact ⟨⟨hf,dv.mpr ⟨hp,hj⟩⟩,
      (g9 hU i ht y).mpr
        (by simpa [Metric.mem_ball] using cK)⟩
  · rintro ⟨hr,cK⟩
    obtain ⟨hp,hi,hj⟩:=bD.mp hr
    let y:aq (U i):=⟨x - t • U i,cU.mpr (by
      rw [Js,Jk,hi,Jl,hU i]
      ring)⟩
    have he:cm U t i y = x:=by
      change t • U i + (x - t • U i) = x
      abel
    have qS:cm U t i y ∈ ball 0 1:=he ▸ cK
    have z9:‖y‖ < a3 t:=by
      have h:=(g9 hU i ht y).mp qS
      simpa [Metric.mem_ball] using h
    have yy:⟪bO U hU i j,y⟫_ℝ = aV U t i j:=by
      apply (f0 hU i j y).mp
      rw [he]
      exact hj
    have B9:cm U t i y ∈ facet U t i:=by rw [he]; exact hr.1
    exact ⟨y,⟨z9,yy,(ek hU i y).mp B9⟩,he⟩
theorem jc (hU:ai U) (ht : |t| < 1)
    (i j:Fin n) :
    (al (d-2):Measure (E d)) (di U t i j ∩ ball 0 1) =
      (al (d-2):Measure (aq (U i))) (g_ U hU t i j):=by
  rw [<- nj hU ht i j]
  simp only [al,Measure.smul_apply,Ju]
  rw [(oc U t i).hausdorffMeasure_image (Or.inl (by positivity))]
end
end ag
namespace ag
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology BigOperators ENNReal InnerProductSpace RealInnerProductSpace
section vV
variable {ι X:Type*} [Fintype ι] [Nonempty ι]
def ew (f:ι -> ℝ):ℝ :=
  Finset.univ.inf' Finset.univ_nonempty f
theorem iK {a:ℝ} {f:ι -> ℝ} :
    a <= ew f ↔ ∀ i,a <= f i:=by
  simp [ew,Finset.le_inf'_iff]
theorem dx (f:ι -> ℝ) (i:ι):ew f <= f i :=
  iK.mp le_rfl i
theorem dM (f:ι -> ℝ):∃ i,ew f = f i:=by
  obtain ⟨i,_,h⟩:=Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  exact ⟨i,h⟩
theorem qx [MeasurableSpace X] (f:ι -> X -> ℝ)
    (hf:∀ i,Measurable (f i)):Measurable (fun x => ew (f · x)):=by
  apply measurable_of_Iio
  intro a
  have he:(fun x => ew (f · x)) ⁻¹' Iio a = ⋃ i,f i ⁻¹' Iio a:=by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩:=dM (f · x)
      refine mem_iUnion.mpr ⟨i,?_⟩
      simpa only [mem_preimage,mem_Iio,hi] using hx
    · intro hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      exact (dx (f · x) i).trans_lt hi
  rw [he]
  exact MeasurableSet.iUnion (fun i => hf i KF)
theorem qy (f g:ι -> ℝ) (a:ℝ)
    (h:∀ i,|f i - g i| <= a) : |ew f - ew g| <= a:=by
  obtain ⟨i,hi⟩:=dM f
  obtain ⟨j,hj⟩:=dM g
  have h₁:=dx f j
  have h₂:=dx g i
  have sV:=(abs_le.mp (h j)).2
  have su:=(abs_le.mp (h i)).1
  rw [<- hj] at sV
  rw [<- hi] at su
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem lY (f:ι -> ℝ -> ℝ) (i:ι) (b:ℝ)
    (hc:∀ j,ContinuousAt (f j) 0)
    (eH:∀ j,j ≠ i -> f i 0 < f j 0)
    (hd:HasDerivAt (f i) b 0) :
    HasDerivAt (fun h => ew (f · h)) b 0:=by
  have uU:∀ᶠ h in 𝓝 (0:ℝ),∀ j,f i h <= f j h:=by
    refine Filter.eventually_all.mpr fun j => ?_
    by_cases he:j = i
    · subst j
      exact Eventually.of_forall (fun _ => le_rfl)
    · exact ((hc i).eventually_lt (hc j) (eH j he)).mono (fun _ h => h.le)
  apply hd.congr_of_eventuallyEq
  apply uU.mono
  intro h hh
  exact Kl (dx (f · h) i) ((iK).mpr hh)
end vV
section Scalar
def bB (R s q h:ℝ):ℝ :=
  h * q + Real.sqrt (R ^ 2 - h ^ 2 * (s ^ 2 - q ^ 2))
def bq (R b p q h:ℝ):ℝ :=
  if b <= 4 * R * q then (b + h * p) / q else 2 * R
theorem cW {R s q:ℝ} (hR:0 <= R) :
    bB R s q 0 = R:=by
  simp [bB,Real.sqrt_sq hR]
theorem kh {R s q:ℝ} (hR:0 < R) :
    HasDerivAt (bB R s q) q 0:=by
  have hc:HasDerivAt (fun h:ℝ => R ^ 2 - h ^ 2 * (s ^ 2 - q ^ 2)) 0 0:=by
    simpa using (Lg (0:ℝ) (R ^ 2)).fun_sub
      (((Ka (0:ℝ)).pow 2).mul_const (s ^ 2 - q ^ 2))
  have zt:=hc.sqrt (by simpa using (LB 2 hR.ne'))
  have he:bB R s q = fun h => h * q + Real.sqrt (R ^ 2 - h ^ 2 * (s ^ 2 - q ^ 2)):=rfl
  rw [he]
  simpa using ((Ka (0:ℝ)).mul_const q).fun_add zt
theorem d1 {R s q h:ℝ} (hR:0 < R)
    (hs:0 <= s) (ei : |h| * s < R) :
    0 < Real.sqrt (R ^ 2 - h ^ 2 * (s ^ 2 - q ^ 2)) ∧
      |h * q| < Real.sqrt (R ^ 2 - h ^ 2 * (s ^ 2 - q ^ 2)):=by
  have hh:h ^ 2 * s ^ 2 < R ^ 2:=by
    have he:=(Ly (Jx (J6 h) hs) hR.le).mpr ei
    simpa only [mul_pow,sq_abs] using he
  have HY:0 <= (h * q) ^ 2:=Ko _
  have hD:0 < R ^ 2 - h ^ 2 * (s ^ 2 - q ^ 2):=by nlinarith only [hh,HY]
  refine ⟨Real.sqrt_pos.mpr hD,?_⟩
  rw [<- Ly (J6 _) (Real.sqrt_nonneg _),
    Real.sq_sqrt hD.le,sq_abs]
  nlinarith only [hh]
theorem oM {R s q h:ℝ} (hR:0 < R)
    (hs:0 <= s) (ei : |h| * s < R) :
    0 < bB R s q h:=by
  have hh:=(d1 hR hs (q:=q) ei).2
  dsimp [bB]
  linarith [Lq (h * q)]
theorem qK {R s q h r:ℝ} (hR:0 < R)
    (hs:0 <= s) (ei : |h| * s < R) (hr:0 <= r) :
    r <= bB R s q h ↔ r ^ 2 - 2 * r * h * q + h ^ 2 * s ^ 2 <= R ^ 2:=by
  let D:=Real.sqrt (R ^ 2 - h ^ 2 * (s ^ 2 - q ^ 2))
  have hD:=d1 hR hs (q:=q) ei
  have wO:D ^ 2 = R ^ 2 - h ^ 2 * (s ^ 2 - q ^ 2) :=
    Real.sq_sqrt (Real.sqrt_pos.mp hD.1).le
  have bE:0 < (r - (h * q - D)):=by dsimp [D]; linarith [KT (h*q),hD.2]
  have heq:(r - (h * q + D)) * (r - (h * q - D)) =
      r ^ 2 - 2 * r * h * q + h ^ 2 * s ^ 2 - R ^ 2:=by
    nlinarith only [wO]
  calc
    r <= bB R s q h ↔ r - (h * q + D) <= 0:=sub_nonpos.symm
    _ ↔ (r - (h * q + D)) * (r - (h * q - D)) <= 0 :=
      ⟨fun hx => mul_nonpos_of_nonpos_of_nonneg hx bE.le,
        fun hx => LU (fun hp => (Kr hx) (mul_pos hp bE))⟩
    _ ↔ _:=by rw [heq,sub_nonpos]
theorem qz {R s q h:ℝ} (hR:0 < R)
    (hs:0 <= s) (ei : |h| * s < R) :
    bB R s q h ^ 2 - 2 * bB R s q h * h * q + h ^ 2 * s ^ 2 = R ^ 2:=by
  have hD:=(d1 hR hs (q:=q) ei).1
  unfold bB
  nlinarith only [Real.sq_sqrt (Real.sqrt_pos.mp hD).le]
theorem rS {R b p q h:ℝ} (hR:0 < R) (hb:0 < b)
    (ei : |h * p| < b / 2):0 < bq R b p q h:=by
  unfold bq
  split_ifs with he
  · have hq:0 < q:=by
      by_contra! hq
      have h0:=JT (by positivity:0 <= 4 * R) hq
      linarith
    exact div_pos (by linarith [Lq (h*p)]) hq
  · linarith
theorem mx {R b p q h r:ℝ} (hR:0 < R) (hb:0 < b)
    (ei : |h * p| < b / 2) (hr:0 <= r) (jf:r <= 2 * R) :
    r <= bq R b p q h ↔ r * q <= b + h * p:=by
  unfold bq
  split_ifs with he
  · have hq:0 < q:=by
      by_contra! hq
      have h0:=JT (by positivity:0 <= 4 * R) hq
      linarith
    exact KD hq
  · have hq:q < b / (4 * R):=(lt_div_iff₀ (by positivity)).mpr (by simpa [JU] using KO he)
    have hc:r * q <= b / 2:=by
      calc
        r * q <= r * (b / (4 * R)):=Jn hq.le hr
        _ <= (2 * R) * (b / (4 * R)) :=
          Jr jf (JN hb.le (by positivity))
        _ = b / 2:=by field_simp; ring
    exact ⟨fun _ => hc.trans (by linarith [Lq (h*p)]),fun _ => jf⟩
theorem mL {R b p q h:ℝ}
    (hR:0 < R) (hb:0 < b) :
    |bq R b p q h - bq R b p q 0| <=
      |h| * (4 * R / b * |p|):=by
  unfold bq
  split_ifs with he
  · have hq:0 < q:=by
      by_contra! hq
      have h0:=JT (by positivity:0 <= 4 * R) hq
      linarith
    have r4:q⁻¹ <= 4 * R / b:=by
      apply (KD hb).mpr
      rw [inv_mul_eq_div,Km hq]
      exact he
    rw [zero_mul,add_zero,<- sub_div,add_sub_cancel_left,abs_div,abs_mul,JL hq,
      JR]
    calc
      q⁻¹ * (|h| * |p|) <= (4 * R / b) * (|h| * |p|) :=
        Jr r4 (by positivity)
      _ = _:=by ring
  · simp [Ks,abs_zero,show 0 <= |h| * (4 * R / b * |p|) by positivity]
theorem qL {R s q h r:ℝ} (hR:0 < R)
    (hs:0 <= s) (ei : |h| * s < R) (hr:0 <= r) :
    r < bB R s q h ↔ r ^ 2 - 2 * r * h * q + h ^ 2 * s ^ 2 < R ^ 2:=by
  let D:=Real.sqrt (R ^ 2 - h ^ 2 * (s ^ 2 - q ^ 2))
  have hD:=d1 hR hs (q:=q) ei
  have wO:D ^ 2 = R ^ 2 - h ^ 2 * (s ^ 2 - q ^ 2) :=
    Real.sq_sqrt (Real.sqrt_pos.mp hD.1).le
  have bE:0 < (r - (h * q - D)):=by dsimp [D]; linarith [KT (h*q),hD.2]
  have heq:(r - (h * q + D)) * (r - (h * q - D)) =
      r ^ 2 - 2 * r * h * q + h ^ 2 * s ^ 2 - R ^ 2:=by
    nlinarith only [wO]
  calc
    r < bB R s q h ↔ r - (h * q + D) < 0:=sub_neg.symm
    _ ↔ (r - (h * q + D)) * (r - (h * q - D)) < 0 :=
      ⟨fun hx => mul_neg_of_neg_of_pos hx bE,
        fun hx => KO (fun hp => (Kr (Jx hp bE.le)) hx)⟩
    _ ↔ _:=by rw [heq,sub_neg]
theorem qM {R b p q h r:ℝ} (hR:0 < R) (hb:0 < b)
    (ei : |h * p| < b / 2) (hr:0 <= r) (jf:r < 2 * R) :
    r < bq R b p q h ↔ r * q < b + h * p:=by
  unfold bq
  split_ifs with he
  · have hq:0 < q:=by
      by_contra! hq
      have h0:=JT (by positivity:0 <= 4 * R) hq
      linarith
    exact lt_div_iff₀ hq
  · have hq:q < b / (4 * R):=(lt_div_iff₀ (by positivity)).mpr
      (by simpa [JU] using KO he)
    have hc:r * q <= b / 2:=by
      calc
        r * q <= r * (b / (4 * R)):=Jn hq.le hr
        _ <= (2 * R) * (b / (4 * R)) :=
          Jr jf.le (JN hb.le (by positivity))
        _ = b / 2:=by field_simp; ring
    exact ⟨fun _ => hc.trans_lt (by linarith [Lq (h*p)]),fun _ => jf⟩
end Scalar
section rT
variable {V ι:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype ι]
theorem iL {w v:V} (hw:‖w‖ = 1) {r h:ℝ} :
    ‖r • w - h • v‖ ^ 2 =
      r ^ 2 - 2 * r * h * ⟪v,w⟫_ℝ + h ^ 2 * ‖v‖ ^ 2:=by
  rw [Kx,Jy,Jy,Real.norm_eq_abs,Real.norm_eq_abs,
    hw,mul_one,sq_abs,Jo,Jk,
    Jq w v,mul_pow,sq_abs]
  ring
theorem dE {w v:V} (hw:‖w‖ = 1)
    {R h:ℝ} (hR:0 < R) (hh : |h| * ‖v‖ < R) :
    |bB R ‖v‖ ⟪v,w⟫_ℝ h - bB R ‖v‖ ⟪v,w⟫_ℝ 0| <= |h| * ‖v‖:=by
  let r:=bB R ‖v‖ ⟪v,w⟫_ℝ h
  have hr:0 < r:=oM hR (Jw _) hh
  have he:‖r • w - h • v‖ = R:=by
    apply (sq_eq_sq₀ (Jw _) hR.le).mp
    rw [iL hw]
    exact qz hR (Jw _) hh
  have h:=Ll (r • w - h • v) (r • w)
  rw [he,Jy,Real.norm_of_nonneg hr.le,hw,mul_one,abs_sub_comm R r,
    sub_sub_cancel_left,norm_neg,Jy,Real.norm_eq_abs] at h
  rw [cW hR.le]
  exact h
def aK (R:ℝ) (a:ι -> V) (b:ι -> ℝ) (v w:V) :
    Option ι -> ℝ -> ℝ
  | none => bB R ‖v‖ ⟪v,w⟫_ℝ
  | some i => bq R (b i) ⟪a i,v⟫_ℝ ⟪a i,w⟫_ℝ
def aD (R:ℝ) (a:ι -> V) (b:ι -> ℝ) (v w:V) (h:ℝ):ℝ :=
  ew (aK R a b v w · h)
theorem cF {R:ℝ} (hR:0 < R) {a:ι -> V} {b:ι -> ℝ}
    (hb:∀ i,0 < b i) {v w:V} {h:ℝ}
    (hh : |h| * ‖v‖ < R) (k3:∀ i,|h * ⟪a i,v⟫_ℝ| < b i / 2) :
    0 < aD R a b v w h:=by
  obtain ⟨i,hi⟩:=dM (aK R a b v w · h)
  rw [aD,hi]
  cases i
  · exact oM hR (Jw _) hh
  · exact rS hR (hb _) (k3 _)
theorem dr {R:ℝ} (hR:0 < R) {a:ι -> V} {b:ι -> ℝ}
    {v w:V} (hw:‖w‖ = 1) {h:ℝ} (hh : |h| * ‖v‖ < R) :
    aD R a b v w h <= 2 * R:=by
  apply (dx _ none).trans
  change bB R ‖v‖ ⟪v,w⟫_ℝ h <= 2 * R
  have hc:=dE hw hR hh
  rw [cW hR.le] at hc
  linarith [(abs_le.mp hc).2]
theorem jo {R:ℝ} (hR:0 < R) {a:ι -> V} {b:ι -> ℝ}
    (hb:∀ i,0 < b i) {v w:V} (hw:‖w‖ = 1) {h r:ℝ} (hr:0 <= r)
    (hh : |h| * ‖v‖ < R) (k3:∀ i,|h * ⟪a i,v⟫_ℝ| < b i / 2) :
    r <= aD R a b v w h ↔
      ‖r • w - h • v‖ <= R ∧ ∀ i,⟪a i,r • w - h • v⟫_ℝ <= b i:=by
  have cK:r <= aK R a b v w none h ↔ ‖r • w - h • v‖ <= R:=by
    change r <= bB R ‖v‖ ⟪v,w⟫_ℝ h ↔ _
    rw [qK hR (Jw _) hh hr,
      <- sq_le_sq₀ (Jw _) hR.le,iL hw]
  have Au (oN:r <= aK R a b v w none h):r <= 2 * R:=by
    change r <= bB R ‖v‖ ⟪v,w⟫_ℝ h at oN
    have hc:=dE hw hR hh
    rw [cW hR.le] at hc
    linarith [(abs_le.mp hc).2]
  have cb (oN:r <= aK R a b v w none h) (i:ι) :
      r <= aK R a b v w (some i) h ↔ ⟪a i,r • w - h • v⟫_ℝ <= b i:=by
    change r <= bq R (b i) ⟪a i,v⟫_ℝ ⟪a i,w⟫_ℝ h ↔ _
    rw [mx hR (hb i) (k3 i) hr (Au oN),
      Js,Jk,Jk]
    constructor <;> intro hh <;> linarith
  rw [aD,iK]
  constructor
  · intro H
    exact ⟨cK.mp (H none),fun i => (cb (H none) i).mp (H (some i))⟩
  · intro H i
    cases i with
    | none => exact cK.mpr H.1
    | some i => exact (cb (cK.mpr H.1) i).mpr (H.2 i)
theorem jr {R:ℝ} (hR:0 < R) {a:ι -> V} {b:ι -> ℝ}
    (hb:∀ i,0 < b i) {v w:V} (hw:‖w‖ = 1) {h r:ℝ} (hr:0 <= r)
    (hh : |h| * ‖v‖ < R) (k3:∀ i,|h * ⟪a i,v⟫_ℝ| < b i / 2) :
    r < aD R a b v w h ↔
      ‖r • w - h • v‖ < R ∧ ∀ i,⟪a i,r • w - h • v⟫_ℝ < b i:=by
  have cK:r < aK R a b v w none h ↔ ‖r • w - h • v‖ < R:=by
    change r < bB R ‖v‖ ⟪v,w⟫_ℝ h ↔ _
    rw [qL hR (Jw _) hh hr,
      <- Ly (Jw _) hR.le,iL hw]
  have Au (oN:r < aK R a b v w none h):r < 2 * R:=by
    change r < bB R ‖v‖ ⟪v,w⟫_ℝ h at oN
    have hc:=dE hw hR hh
    rw [cW hR.le] at hc
    linarith [(abs_le.mp hc).2]
  have cb (oN:r < aK R a b v w none h) (i:ι) :
      r < aK R a b v w (some i) h ↔ ⟪a i,r • w - h • v⟫_ℝ < b i:=by
    change r < bq R (b i) ⟪a i,v⟫_ℝ ⟪a i,w⟫_ℝ h ↔ _
    rw [qM hR (hb i) (k3 i) hr (Au oN),
      Js,Jk,Jk]
    constructor <;> intro hh <;> linarith
  have he:r < aD R a b v w h ↔ ∀ i,r < aK R a b v w i h:=by
    constructor
    · intro hp i
      exact hp.trans_le (dx _ i)
    · intro hp
      obtain ⟨i,hi⟩:=dM (aK R a b v w · h)
      change r < ew (aK R a b v w · h)
      rw [hi]
      exact hp i
  rw [he]
  constructor
  · intro H
    exact ⟨cK.mp (H none),fun i => (cb (H none) i).mp (H (some i))⟩
  · intro H i
    cases i with
    | none => exact cK.mpr H.1
    | some i => exact (cb (cK.mpr H.1) i).mpr (H.2 i)
end rT
section vW
variable {X:Type*} [MeasurableSpace X] {μ:Measure X}
theorem jw {F:ℝ -> X -> ℝ} {F':X -> ℝ}
    (hF:∀ᶠ h in 𝓝[≠] (0:ℝ),Integrable (F h) μ)
    (Dk:Integrable (F 0) μ)
    (h':∀ᵐ x ∂μ,HasDerivAt (F · x) (F' x) 0) (B:X -> ℝ)
    (hB:Integrable B μ)
    (hbound:∀ᶠ h in 𝓝[≠] (0:ℝ),∀ᵐ x ∂μ,‖(F h x - F 0 x) / h‖ <= B x) :
    HasDerivAt (fun h => ∫ x,F h x ∂μ) (∫ x,F' x ∂μ) 0:=by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have lE:∀ᶠ h in 𝓝[≠] (0:ℝ),AEStronglyMeasurable (fun x => (F h x - F 0 x) / h) μ :=
    hF.mono (fun h hh => by
      simp_rw [JR,<- Ju]
      exact (hh.aestronglyMeasurable.sub Dk.aestronglyMeasurable).const_smul h⁻¹)
  have kT:∀ᵐ x ∂μ,Tendsto (fun h => (F h x - F 0 x) / h) (𝓝[≠] (0:ℝ)) (𝓝 (F' x)) :=
    h'.mono (fun x hx => by simpa [JR,Ju] using hx.tendsto_slope_zero)
  have hd:=tendsto_integral_filter_of_dominated_convergence B lE hbound hB kT
  refine hd.congr' ?_
  apply hF.mono
  intro h hh
  dsimp only
  rw [integral_div,integral_sub hh Dk]
  simp [Ju,JR]
end vW
end
end ag
namespace ag
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology BigOperators ENNReal InnerProductSpace RealInnerProductSpace
variable {V ι:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype ι]
def el (R:ℝ) (a:ι -> V) (b:ι -> ℝ) (v:V)
    (i:Option ι):Set (sphere (0:V) 1) :=
  {w | ∀ j,j ≠ i -> aK R a b v w i 0 < aK R a b v w j 0}
def pL (a:ι -> V) (v w:V):Option ι -> ℝ
  | none => ⟪v,w⟫_ℝ
  | some i => ⟪a i,v⟫_ℝ / ⟪a i,w⟫_ℝ
theorem dR (R:ℝ) (a:ι -> V) (b:ι -> ℝ) (v:V)
    (i:Option ι) (h:ℝ):Measurable (fun w:(sphere (0:V) 1) => aK R a b v w i h):=by
  cases i with
  | none =>
    change Measurable (fun w:(sphere (0:V) 1) => bB R ‖v‖ ⟪v,(w:V)⟫_ℝ h)
    unfold bB
    fun_prop
  | some i =>
    change Measurable (fun w:(sphere (0:V) 1) => bq R (b i) ⟪a i,v⟫_ℝ ⟪a i,(w:V)⟫_ℝ h)
    unfold bq
    apply Measurable.ite
    · exact Kq JE
        (JE.mul ((Jm.inner Kp).measurable))
    · exact JE.div (Jm.inner Kp).measurable
    · exact JE
theorem dt (R:ℝ) (a:ι -> V) (b:ι -> ℝ) (v:V)
    (h:ℝ):Measurable (fun w:(sphere (0:V) 1) => aD R a b v w h) :=
  qx _ (fun i => dR R a b v i h)
theorem iM {R bj p q:ℝ} (hR:0 < R) (hb:0 < bj)
    (h:bq R bj p q 0 <= R) :
    0 < q ∧ bj <= 4 * R * q ∧ bq R bj p q 0 = bj / q:=by
  have eh:bj <= 4 * R * q:=by
    by_contra hc
    simp only [bq,if_neg hc] at h
    linarith
  have hq:0 < q:=by
    by_contra! hh
    have h0:=JT (by positivity:0 <= 4 * R) hh
    linarith
  exact ⟨hq,eh,by simp [bq,eh]⟩
theorem kI (hm:2 <= Module.finrank ℝ V)
    {R:ℝ} (hR:0 < R) (a:ι -> V) (b:ι -> ℝ) (v:V)
    (hb:∀ i,0 < b i) (e7:∀ i j,i ≠ j -> b j • a i ≠ b i • a j) :
    ∀ᵐ w ∂(Measure.toSphere (volume:Measure V)),∃ i,w ∈ el R a b v i:=by
  have B_:∀ᵐ w:(sphere (0:V) 1) ∂(Measure.toSphere (volume:Measure V)),∀ i,⟪a i,(w:V)⟫_ℝ ≠ b i / R:=by
    refine Filter.eventually_all.mpr fun i => ?_
    by_cases Dl:a i = 0
    · exact Eventually.of_forall fun _ => by simp [Dl,(div_pos (hb i) hR).ne]
    · apply ae_iff.mpr
      simpa only [not_not] using eM hm Dl (b i / R)
  have pQ:∀ᵐ w:(sphere (0:V) 1) ∂(Measure.toSphere (volume:Measure V)),∀ i j,i ≠ j ->
      ⟪b j • a i - b i • a j,(w:V)⟫_ℝ ≠ 0:=by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases hij:i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · have h:=eM hm (sub_ne_zero.mpr (e7 i j hij)) 0
      exact (show ∀ᵐ w:(sphere (0:V) 1) ∂(Measure.toSphere (volume:Measure V)),⟪b j • a i - b i • a j,(w:V)⟫_ℝ ≠ 0 from
        ae_iff.mpr (by simpa only [not_not] using h)).mono (fun _ h _ => h)
  filter_upwards [B_,pQ] with w hf hc
  let f:=aK R a b v (w:V)
  let p:=ew (f · 0)
  obtain ⟨i,hi⟩:=dM (f · 0)
  have cK:f none 0 = R:=cW hR.le
  have HZ:p <= R:=(dx _ none).trans_eq cK
  refine ⟨i,fun j hn => ?_⟩
  change f i 0 < f j 0
  have hle:p <= f j 0:=dx _ j
  apply JQ (hi ▸ hle)
  intro he
  have Av:f i 0 <= R:=hi ▸ HZ
  have Dm:f j 0 <= R:=he ▸ Av
  have cb {k:ι} (hk:f (some k) 0 <= R) :
      0 < ⟪a k,(w:V)⟫_ℝ ∧ f (some k) 0 = b k / ⟪a k,(w:V)⟫_ℝ :=
    let h:=iM hR (hb k) hk
    ⟨h.1,h.2.2⟩
  have hnot {k:ι} (hk:f (some k) 0 <= R):f (some k) 0 ≠ R:=by
    intro he
    have vX:=cb hk
    rw [vX.2,Li vX.1.ne'] at he
    exact hf k ((Lv hR.ne').mpr (by linarith [JU R (⟪a k,(w:V)⟫_ℝ)]))
  cases i <;> cases j
  · exact hn rfl
  · exact hnot Dm (he.symm.trans cK)
  · exact hnot Av (he.trans cK)
  · rename_i i j
    have hij:i ≠ j:=fun h => hn (congrArg Option.some h.symm)
    have su:=cb Av
    have sV:=cb Dm
    rw [su.2,sV.2,div_eq_div_iff su.1.ne' sV.1.ne'] at he
    apply hc i j hij
    rw [JC,Jo,Jo]
    linarith
theorem ku {R:ℝ} (hR:0 < R)
    (a:ι -> V) (b:ι -> ℝ) (v:V) (hb:∀ i,0 < b i)
    {w:(sphere (0:V) 1)} {i:Option ι} (hi:w ∈ el R a b v i) :
    HasDerivAt (aD R a b v w) (pL a v w i) 0:=by
  let f:=aK R a b v (w:V)
  have cK:f none 0 = R:=cW hR.le
  have xL:f i 0 <= R:=by
    by_cases he:i = none
    · rw [he,cK]
    · exact ((hi none (Ne.symm he)).le).trans_eq cK
  apply lY f i _ ?_ hi
  · cases i with
    | none => exact kh hR
    | some i =>
      have hc:=iM hR (hb i) xL
      change HasDerivAt (fun h => bq R (b i) ⟪a i,v⟫_ℝ ⟪a i,(w:V)⟫_ℝ h)
        (⟪a i,v⟫_ℝ / ⟪a i,(w:V)⟫_ℝ) 0
      simp only [bq,if_pos hc.2.1]
      simpa using ((Ka (0:ℝ)).mul_const ⟪a i,v⟫_ℝ).const_add (b i) |>.div_const
        (⟪a i,(w:V)⟫_ℝ)
  · intro j
    cases j with
    | none => exact (kh (s:=‖v‖) (q:=⟪v,(w:V)⟫_ℝ) hR).continuousAt
    | some j =>
      change ContinuousAt (bq R (b j) ⟪a j,v⟫_ℝ ⟪a j,(w:V)⟫_ℝ) 0
      unfold bq
      split_ifs
      · fun_prop
      · exact Jv
def eo (R:ℝ) (a:ι -> V) (b:ι -> ℝ) (v:V):Option ι -> ℝ
  | none => ‖v‖
  | some i => 4 * R / b i * |⟪a i,v⟫_ℝ|
theorem kv {R:ℝ} (hR:0 < R) {a:ι -> V} {b:ι -> ℝ}
    (hb:∀ i,0 < b i) (v:V) (w:(sphere (0:V) 1)) {h:ℝ} (hh : |h| * ‖v‖ < R) :
    |aD R a b v w h - aD R a b v w 0| <=
      |h| * ∑ i:Option ι,eo R a b v i:=by
  classical
  have hbound:∀ i,0 <= eo R a b v i:=by
    intro i
    cases i with
    | none => exact Jw _
    | some i =>
      exact Jx (JN (by linarith) (hb i).le) (J6 _)
  have hs:∀ i,eo R a b v i <= ∑ j:Option ι,eo R a b v j :=
    fun i => Finset.single_le_sum (fun j _ => hbound j) (Finset.mem_univ i)
  unfold aD
  apply qy
  intro i
  apply le_trans ?_ (Jn (hs i) (J6 _))
  cases i with
  | none =>
    exact dE (mem_sphere_zero_iff_norm.mp w.property) hR hh
  | some i => exact mL hR (hb i)
def cz (m:ℕ) (R:ℝ) (a:ι -> V) (b:ι -> ℝ) (v:V) (i:Option ι)
    (w:(sphere (0:V) 1)):ℝ :=
  (el R a b v i).indicator
    (fun x => (m:ℝ) * aD R a b v x 0 ^ (m - 1) * pL a v x i) w
theorem fh {R:ℝ} (hR:0 < R) (a:ι -> V) (b:ι -> ℝ)
    (v:V) (hb:∀ i,0 < b i) :
    ∀ᶠ h in 𝓝 (0:ℝ),|h| * ‖v‖ < R ∧ ∀ i,|h * ⟪a i,v⟫_ℝ| < b i / 2:=by
  refine ((continuous_abs.mul Jm).continuousAt.eventually_lt
    Jv (by simpa using hR)).and ?_
  refine Filter.eventually_all.mpr fun i => ?_
  exact (((JV.mul Jm).abs).continuousAt.eventually_lt
    Jv (by simpa using (half_pos (hb i))))
theorem lB (hm:2 <= Module.finrank ℝ V)
    {R:ℝ} (hR:0 < R) (a:ι -> V) (b:ι -> ℝ) (v:V)
    (hb:∀ i,0 < b i) (e7:∀ i j,i ≠ j -> b j • a i ≠ b i • a j) (m:ℕ) :
    HasDerivAt (fun h => ∫ w:(sphere (0:V) 1),aD R a b v w h ^ m ∂(Measure.toSphere (volume:Measure V)))
      (∫ w:(sphere (0:V) 1),∑ i:Option ι,cz m R a b v i w ∂(Measure.toSphere (volume:Measure V))) 0:=by
  classical
  let p (w:(sphere (0:V) 1)) (h:ℝ):=aD R a b v w h
  let L:=∑ i:Option ι,eo R a b v i
  let B:=L * m * (2 * R) ^ (m - 1)
  have hL:0 <= L:=by
    apply Finset.sum_nonneg
    intro i _
    cases i with
    | none => exact Jw _
    | some i => exact Jx (JN (by linarith) (hb i).le) (J6 _)
  have ei:=fh hR a b v hb
  have h0 : |(0:ℝ)| * ‖v‖ < R ∧ ∀ i,|0 * ⟪a i,v⟫_ℝ| < b i / 2:=by
    simp [hR,half_pos (hb _)]
  have pE {h:ℝ} (hh : |h| * ‖v‖ < R) (k3:∀ i,|h * ⟪a i,v⟫_ℝ| < b i / 2) :
      Integrable (fun w:(sphere (0:V) 1) => p w h ^ m) (Measure.toSphere (volume:Measure V)):=by
    refine (integrable_const ((2 * R) ^ m)).mono'
      ((dt R a b v h).pow_const m).aestronglyMeasurable ?_
    exact Eventually.of_forall fun w => by
      have hp:0 <= p w h:=(cF hR hb (w:=(w:V)) hh k3).le
      rw [Real.norm_of_nonneg (Ke hp _)]
      exact Kw hp (dr hR
        (mem_sphere_zero_iff_norm.mp w.2) hh) _
  apply jw (B:=fun _ => B)
  · exact (ei.filter_mono Jz).mono (fun _ h => pE h.1 h.2)
  · exact pE h0.1 h0.2
  · filter_upwards [kI hm hR a b v hb e7] with w hw
    obtain ⟨i,hi⟩:=hw
    have hd:=(ku hR a b v hb hi).fun_pow m
    have he:(∑ j:Option ι,cz m R a b v j w) =
        (m:ℝ) * p w 0 ^ (m - 1) * pL a v w i:=by
      rw [Finset.sum_eq_single i]
      · exact indicator_of_mem hi _
      · intro j _ jg
        apply indicator_of_notMem
        intro hj
        exact (Kr (hi j jg).le) (hj i jg.symm)
      · simp
    simpa only [p,he] using hd
  · exact integrable_const B
  · have Ca:∀ᶠ h in 𝓝[≠] (0:ℝ),h ≠ 0:=J5
    filter_upwards [ei.filter_mono Jz,Ca] with h hh dg
    refine Eventually.of_forall fun w => ?_
    have sZ:0 <= p w 0:=(cF hR hb (w:=(w:V)) h0.1 h0.2).le
    have H3:0 <= p w h:=(cF hR hb (w:=(w:V)) hh.1 hh.2).le
    have pa:‖(w:V)‖ = 1:=mem_sphere_zero_iff_norm.mp w.2
    have s5:p w 0 <= 2 * R:=dr hR pa h0.1
    have H4:p w h <= 2 * R:=dr hR pa hh.1
    have wv:=kv hR (a:=a) hb v w hh.1
    change |p w h - p w 0| <= |h| * L at wv
    rw [Real.norm_eq_abs,abs_div,Km (abs_pos.mpr dg)]
    calc
      |p w h ^ m - p w 0 ^ m| <= |p w h - p w 0| * m *
          max |p w h| |p w 0| ^ (m - 1):=abs_pow_sub_pow_le (p w h) (p w 0) m
      _ <= (|h| * L) * m * (2 * R) ^ (m - 1):=by
        rw [JW H3,JW sZ]
        gcongr
        exact max_le H4 s5
      _ = B * |h|:=by dsimp [B]; ring
end
end ag
namespace ag
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal Pointwise InnerProductSpace BigOperators
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
def i5 (A:Set (sphere (0:V) 1)) (R:sphere (0:V) 1 -> ℝ):Set V :=
  ((↑):({0}ᶜ:Set V) -> V) ''
    ((homeomorphUnitSphereProd V) ⁻¹' {p | p.1 ∈ A ∧ (p.2:ℝ) < R p.1})
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem mz {A:Set (sphere (0:V) 1)} {R:sphere (0:V) 1 -> ℝ}
    {x:V}:x ∈ i5 A R ↔
      ∃ w ∈ A,∃ r:ℝ,0 < r ∧ r < R w ∧ r • (w:V) = x:=by
  constructor
  · rintro ⟨y,hy,rfl⟩
    let p:=homeomorphUnitSphereProd V y
    change p.1 ∈ A ∧ (p.2:ℝ) < R p.1 at hy
    refine ⟨p.1,hy.1,p.2,p.2.2,hy.2,?_⟩
    change (((homeomorphUnitSphereProd V).symm p:({0}ᶜ:Set V)):V) = (y:V)
    simp [p]
  · rintro ⟨w,hw,r,hr,jf,rfl⟩
    refine ⟨(homeomorphUnitSphereProd V).symm (w,⟨r,hr⟩),?_,rfl⟩
    simpa only [mem_preimage,Homeomorph.apply_symm_apply,mem_setOf_eq] using And.intro hw jf
theorem q4 (A:Set (sphere (0:V) 1)) (hA:MeasurableSet A)
    (R:sphere (0:V) 1 -> ℝ) (hR:Measurable R) (xM:∀ w,0 < R w)
    (hm:0 < Module.finrank ℝ V) :
    (volume:Measure V) (i5 A R) =
      ∫⁻ w in A,ENNReal.ofReal
        (R w ^ Module.finrank ℝ V / Module.finrank ℝ V) ∂(volume:Measure V).toSphere:=by
  let m:=Module.finrank ℝ V
  let K:Set (sphere (0:V) 1 × Ioi (0:ℝ)) :=
    {p | p.1 ∈ A ∧ (p.2:ℝ) < R p.1}
  have hK:MeasurableSet K:=(J7 hA).inter
    (KJ (JJ.comp J2) (hR.comp J7))
  unfold i5
  change (volume:Measure V) (((↑):({0}ᶜ:Set V) -> V) ''
    ((homeomorphUnitSphereProd V) ⁻¹' K)) = _
  rw [<- comap_subtype_coe_apply (measurableSet_singleton (0:V)).compl,
    (volume:Measure V).measurePreserving_homeomorphUnitSphereProd.measure_preimage
      hK.nullMeasurableSet,Measure.prod_apply hK,<- lintegral_indicator hA]
  apply lintegral_congr
  intro w
  by_cases h:w ∈ A
  · have q5:Prod.mk w ⁻¹' K = Iio (⟨R w,xM w⟩:Ioi (0:ℝ)):=by
      ext y
      change (w ∈ A ∧ (y:ℝ) < R w) ↔ (y:ℝ) < R w
      simp [h]
    rw [q5,indicator_of_mem h,Measure.volumeIoiPow_apply_Iio]
    have hcast:((Module.finrank ℝ V - 1:ℕ):ℝ) + 1 = (Module.finrank ℝ V:ℝ):=by
      exact_mod_cast Nat.sub_add_cancel hm
    simp [Nat.sub_add_cancel hm,hcast]
  · have q5:Prod.mk w ⁻¹' K = ∅:=by ext y; simp [K,h]
    rw [q5,measure_empty,indicator_of_notMem h]
theorem ki (A:Set (sphere (0:V) 1)) (hA:MeasurableSet A)
    (R:sphere (0:V) 1 -> ℝ) (hR:Measurable R) (xM:∀ w,0 < R w)
    (hm:0 < Module.finrank ℝ V) :
    ((volume:Measure V) (i5 A R)).toReal =
      (∫ w in A,R w ^ Module.finrank ℝ V ∂(volume:Measure V).toSphere) /
        Module.finrank ℝ V:=by
  rw [q4 A hA R hR xM hm,<- integral_div]
  symm
  apply integral_eq_lintegral_of_nonneg_ae
  · exact Filter.Eventually.of_forall fun w =>
      JN (Ke (xM w).le _) (Nat.cast_nonneg _)
  · exact ((hR.pow_const _).div_const _).aestronglyMeasurable
open scoped Interval in
theorem q6 {e:V} (he:‖e‖ = 1) {H:ℝ} (hH:0 < H)
    (S:Set (NormalSpace e)) (hS:MeasurableSet S)
    (dC:(volume:Measure (NormalSpace e)) S ≠ ∞) :
    (volume:Measure V)
        (Ioo (0:ℝ) 1 • ((fun y:NormalSpace e => bA e (y,H)) '' S)) =
      ENNReal.ofReal (H / Module.finrank ℝ V) * (volume:Measure (NormalSpace e)) S:=by
  let μ:Measure (NormalSpace e):=volume
  let k:=Module.finrank ℝ (NormalSpace e)
  let P:Set V:=Ioo (0:ℝ) 1 • ((fun y:NormalSpace e => bA e (y,H)) '' S)
  let K:Set (NormalSpace e × ℝ) :=
    {p | p.2 ∈ Ioo (0:ℝ) H ∧ (H / p.2) • p.1 ∈ S}
  have hK:MeasurableSet K :=
    (J2 Ls).inter
      ((JE.div J2).smul J7 hS)
  have sP (q:NormalSpace e × ℝ) :
      dk he q = bA e q:=rfl
  have i6:bA e ⁻¹' P = K:=by
    ext xy
    constructor
    · rintro ⟨r,hr,y,⟨z,hz,rfl⟩,xc⟩
      have heq:(r • z,r * H) = xy:=by
        apply (dk he).injective
        change bA e (r • z,r * H) = bA e xy
        change r • (z:V) + (r * H) • e = _
        rw [<- JH,<- K9]
        exact xc
      subst xy
      refine ⟨⟨mul_pos hr.1 hH,?_⟩,?_⟩
      · simpa using mul_lt_mul_of_pos_right hr.2 hH
      · change (H / (r * H)) • (r • z) ∈ S
        rw [JH,show H / (r * H) * r = 1 by field_simp [hH.ne',hr.1.ne'],Kt]
        exact hz
    · rintro ⟨hr,hs⟩
      let r:ℝ:=xy.2 / H
      have H5:0 < r:=div_pos hr.1 hH
      have H6:r < 1:=by simpa [r,LH hH] using hr.2
      refine ⟨r,⟨H5,H6⟩,bA e ((H / xy.2) • xy.1,H),
        ⟨_,hs,rfl⟩,?_⟩
      change r • ((((H / xy.2) • xy.1:NormalSpace e):V) + H • e) =
        ((xy.1:NormalSpace e):V) + xy.2 • e
      simp only [Submodule.coe_smul,K9,JH]
      rw [show r * (H / xy.2) = 1 by dsimp [r]; field_simp [hH.ne',hr.1.ne'],
        show r * H = xy.2 by dsimp [r]; field_simp [hH.ne'],Kt]
  have hP:MeasurableSet P:=by
    have h:P = (dk he).symm ⁻¹' K:=by
      rw [<- i6]
      ext x
      change x ∈ P ↔ bA e ((dk he).symm x) ∈ P
      rw [<- sP,LinearEquiv.apply_symm_apply]
    rw [h]
    exact (dk he).symm.continuous_of_finiteDimensional.measurable hK
  change (volume:Measure V) P = _
  rw [<- (eK he).measure_preimage hP.nullMeasurableSet,
    i6,Measure.prod_apply_symm hK]
  let g:ℝ -> ℝ≥0∞:=fun r => ENNReal.ofReal ((r / H) ^ k)
  have q5 (r:ℝ) :
      μ ((fun y:NormalSpace e => (y,r)) ⁻¹' K) =
        (Ioo (0:ℝ) H).indicator (fun z => g z * μ S) r:=by
    by_cases hr:r ∈ Ioo (0:ℝ) H
    · have hsl:(fun y:NormalSpace e => (y,r)) ⁻¹' K = (r / H) • S:=by
        ext y
        change (r ∈ Ioo (0:ℝ) H ∧ (H / r) • y ∈ S) ↔ y ∈ (r / H) • S
        constructor
        · rintro ⟨_,hy⟩
          exact ⟨(H / r) • y,hy,by
            change (r / H) • ((H / r) • y) = y
            rw [JH,show (r / H) * (H / r) = 1 by field_simp [hH.ne',hr.1.ne'],
              Kt]⟩
        · rintro ⟨x,hx,rfl⟩
          exact ⟨hr,by
            rw [JH,show (H / r) * (r / H) = 1 by field_simp [hH.ne',hr.1.ne'],
              Kt]; exact hx⟩
      rw [hsl,indicator_of_mem hr,Measure.addHaar_smul_of_nonneg _ (JN hr.1.le hH.le)]
    · have hsl:(fun y:NormalSpace e => (y,r)) ⁻¹' K = ∅:=by
        ext y
        change (r ∈ Ioo (0:ℝ) H ∧ (H / r) • y ∈ S) ↔ False
        simp [hr]
      rw [hsl,measure_empty,indicator_of_notMem hr]
  rw [lintegral_congr q5,lintegral_indicator Ls,lintegral_mul_const' (μ S) g dC]
  congr 1
  have pE:IntegrableOn (fun r:ℝ => (r / H) ^ k) (Ioo (0:ℝ) H) :=
    ((JV.div_const H).pow k).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [<- ofReal_integral_eq_lintegral_ofReal pE,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    <- J0 hH.le]
  · congr 1
    have heq:Module.finrank ℝ V = k + 1:=by
      change Module.finrank ℝ V = Module.finrank ℝ (ℝ ∙ e)ᗮ + 1
      have hh:=(ℝ ∙ e).finrank_add_finrank_orthogonal
      rw [JY (norm_ne_zero_iff.mp (by rw [he]; norm_num))] at hh
      omega
    simp_rw [div_pow]
    rw [intervalIntegral.integral_div,integral_pow,heq]
    simp only [Nat.cast_add,Nat.cast_one,K_,zero_mul,K7]
    field_simp [hH.ne']
    ring
  · exact ae_restrict_mem Ls |>.mono fun x hx =>
      Ke (JN hx.1.le hH.le) _
end
end ag
namespace ag
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology BigOperators InnerProductSpace RealInnerProductSpace ENNReal Pointwise
variable {V ι:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype ι]
def kJ (R:ℝ) (a:ι -> V) (b:ι -> ℝ):Set V :=
  {x | ‖x‖ < R ∧ ∀ j,⟪a j,x⟫_ℝ < b j}
theorem mM {R:ℝ} (hR:0 < R)
    (a:ι -> V) (b:ι -> ℝ) (v:V) (hb:∀ i,0 < b i)
    {h:ℝ} (hh : |h| * ‖v‖ < R) (k3:∀ i,|h * ⟪a i,v⟫_ℝ| < b i / 2) :
    i5 (Set.univ:Set (sphere (0:V) 1)) (fun w => aD R a b v w h) =
      (fun x:V => x - h • v) ⁻¹' kJ R a b \ {(0:V)}:=by
  ext x
  rw [mz]
  constructor
  · rintro ⟨w,_,r,hr,ky,rfl⟩
    have pa:‖(w:V)‖ = 1:=mem_sphere_zero_iff_norm.mp w.2
    refine ⟨(jr hR hb pa hr.le hh k3).mp ky,?_⟩
    exact smul_ne_zero hr.ne' (norm_ne_zero_iff.mp (by rw [pa]; norm_num))
  · rintro ⟨hx,qR⟩
    have mY:0 < ‖x‖:=norm_pos_iff.mpr qR
    let w':V:=‖x‖⁻¹ • x
    have pa:‖w'‖ = 1:=by
      dsimp [w']
      rw [Jy,Real.norm_of_nonneg (inv_nonneg.mpr mY.le),JA mY.ne']
    let w:(sphere (0:V) 1):=⟨w',mem_sphere_zero_iff_norm.mpr pa⟩
    have he:‖x‖ • (w:V) = x:=by
      exact smul_inv_smul₀ mY.ne' x
    refine ⟨w,mem_univ _,‖x‖,mY,?_,he⟩
    apply (jr hR hb pa mY.le hh k3).mpr
    rwa [he]
theorem lZ {R:ℝ} (hR:0 < R)
    (a:ι -> V) (b:ι -> ℝ) (v:V) (hb:∀ i,0 < b i)
    (hm:0 < Module.finrank ℝ V) {h:ℝ}
    (hh : |h| * ‖v‖ < R) (k3:∀ i,|h * ⟪a i,v⟫_ℝ| < b i / 2) :
    (∫ w:(sphere (0:V) 1),aD R a b v w h ^ Module.finrank ℝ V ∂(Measure.toSphere (volume:Measure V))) =
      ((volume:Measure V) (kJ R a b)).toReal * Module.finrank ℝ V:=by
  letI:Nontrivial V:=Module.finrank_pos_iff.mp hm
  have he:=ki (Set.univ:Set (sphere (0:V) 1)) MeasurableSet.univ
    (fun w => aD R a b v w h)
    (dt R a b v h)
    (fun _ => cF hR hb hh k3) hm
  rw [mM hR a b v hb hh k3,
    measure_diff_null (measure_singleton (0:V)),setIntegral_univ] at he
  have ht:(volume:Measure V) ((fun x:V => x - h • v) ⁻¹' kJ R a b) =
      volume (kJ R a b):=by
    simp only [LJ,measure_preimage_add_right]
  rw [ht] at he
  exact (Lv (by exact_mod_cast hm.ne')).mp he |>.symm
theorem kK (hm:2 <= Module.finrank ℝ V)
    {R:ℝ} (hR:0 < R) (a:ι -> V) (b:ι -> ℝ) (v:V)
    (hb:∀ i,0 < b i) (e7:∀ i j,i ≠ j -> b j • a i ≠ b i • a j) :
    (∫ w:(sphere (0:V) 1),∑ i:Option ι,cz (Module.finrank ℝ V) R a b v i w ∂(Measure.toSphere (volume:Measure V))) = 0:=by
  let m:=Module.finrank ℝ V
  have hd:=lB hm hR a b v hb e7 m
  have he:=(fh hR a b v hb).mono (fun _ h =>
    lZ hR a b v hb (by omega) h.1 h.2)
  exact hd.unique ((Lg (0:ℝ)
    (((volume:Measure V) (kJ R a b)).toReal * (m:ℝ))).congr_of_eventuallyEq he)
def cA (R:ℝ) (a:ι -> V) (b:ι -> ℝ) (v:V)
    (i:Option ι):Set (sphere (0:V) 1) :=
  {w | ∀ j,aK R a b v w i 0 <= aK R a b v w j 0}
theorem ep (R:ℝ) (a:ι -> V) (b:ι -> ℝ) (v:V)
    (i:Option ι):MeasurableSet (cA R a b v i):=by
  have he:cA R a b v i = ⋂ j,
      {w:(sphere (0:V) 1) | aK R a b v w i 0 <= aK R a b v w j 0}:=by
    ext w
    simp [cA]
  rw [he]
  exact MeasurableSet.iInter fun j => Kq
    (dR R a b v i 0) (dR R a b v j 0)
theorem jU (R:ℝ) (a:ι -> V) (b:ι -> ℝ) (v:V)
    (i:Option ι):el R a b v i ⊆ cA R a b v i:=by
  intro w hw j
  by_cases he:j = i
  · simp [he]
  · exact (hw j he).le
theorem jV (hm:2 <= Module.finrank ℝ V)
    {R:ℝ} (hR:0 < R) (a:ι -> V) (b:ι -> ℝ) (v:V)
    (hb:∀ i,0 < b i) (e7:∀ i j,i ≠ j -> b j • a i ≠ b i • a j)
    (i:Option ι) :
    ∀ᵐ w ∂(Measure.toSphere (volume:Measure V)),w ∈ el R a b v i ↔ w ∈ cA R a b v i:=by
  filter_upwards [kI hm hR a b v hb e7] with w hw
  obtain ⟨j,hj⟩:=hw
  refine ⟨fun h => jU R a b v i h,?_⟩
  intro hi
  by_cases h:i = j
  · simpa [h] using hj
  · exact ((Kr (hi j)) (hj i h)).elim
theorem ey
    (R:ℝ) (a:ι -> V) (b:ι -> ℝ) (v:V) (i:Option ι) {w:(sphere (0:V) 1)}
    (hw:w ∈ cA R a b v i) :
    aD R a b v w 0 = aK R a b v w i 0 :=
  Kl (dx _ i) (iK.mpr hw)
def c7 (R:ℝ) (a:ι -> V) (b:ι -> ℝ) (v:V) (j:ι):Set (sphere (0:V) 1) :=
  cA R a b v (some j) ∩
    {w | aK R a b v w (some j) 0 < R}
theorem er (R:ℝ) (a:ι -> V) (b:ι -> ℝ) (v:V) (j:ι) :
    MeasurableSet (c7 R a b v j) :=
  (ep R a b v _).inter
    (KJ (dR R a b v _ 0) JE)
theorem l0 {R:ℝ} (hR:0 < R)
    (a:ι -> V) (b:ι -> ℝ) (v:V) (j:ι) :
    el R a b v (some j) ⊆ c7 R a b v j:=by
  intro w hw
  have he:aK R a b v w none 0 = R:=cW hR.le
  have hh:=hw none (by simp)
  rw [he] at hh
  exact ⟨jU R a b v _ hw,hh⟩
theorem l1 (hm:2 <= Module.finrank ℝ V)
    {R:ℝ} (hR:0 < R) (a:ι -> V) (b:ι -> ℝ) (v:V)
    (hb:∀ i,0 < b i) (e7:∀ i j,i ≠ j -> b j • a i ≠ b i • a j) (j:ι) :
    ∀ᵐ w ∂(Measure.toSphere (volume:Measure V)),w ∈ el R a b v (some j) ↔ w ∈ c7 R a b v j:=by
  filter_upwards [jV hm hR a b v hb e7 (some j)] with w hw
  exact ⟨fun h => l0 hR a b v j h,fun h => hw.mpr h.1⟩
theorem mb {R:ℝ} (hR:0 < R)
    (a:ι -> V) (b:ι -> ℝ) (v:V) (hb:∀ i,0 < b i) (w:(sphere (0:V) 1)) :
    w ∈ cA R a b v none ↔ ∀ j,⟪a j,R • (w:V)⟫_ℝ <= b j:=by
  have hr j:R <= aK R a b v w (some j) 0 ↔
      ⟪a j,R • (w:V)⟫_ℝ <= b j:=by
    change R <= bq R (b j) ⟪a j,v⟫_ℝ ⟪a j,(w:V)⟫_ℝ 0 ↔ _
    rw [mx hR (hb j) (by simpa using half_pos (hb j)) hR.le (by linarith),
      Jk,zero_mul,add_zero]
  have xN:aK R a b v w none 0 = R:=cW hR.le
  constructor
  · intro h j
    have hh:=h (some j)
    rw [xN] at hh
    exact (hr j).mp hh
  · intro h j
    cases j with
    | none => exact le_rfl
    | some j =>
      change aK R a b v w none 0 <= aK R a b v w (some j) 0
      rw [xN]
      exact (hr j).mpr (h j)
def dy (R:ℝ) (a:ι -> V) (b:ι -> ℝ) (j:ι):Set V :=
  {x | ‖x‖ < R ∧ ⟪a j,x⟫_ℝ = b j ∧ ∀ k,⟪a k,x⟫_ℝ <= b k}
theorem oZ (R:ℝ) (a:ι -> V) (b:ι -> ℝ) (j:ι) :
    MeasurableSet (dy R a b j):=by
  refine (J3 JM Jm).measurableSet.inter
    ((JX (Jm.inner JV) Jm).measurableSet.inter ?_)
  change MeasurableSet {x | ∀ k,⟪a k,x⟫_ℝ <= b k}
  rw [show {x:V | ∀ k,⟪a k,x⟫_ℝ <= b k} =
    ⋂ k,{x:V | ⟪a k,x⟫_ℝ <= b k} by ext x; simp]
  exact MeasurableSet.iInter (fun k => (JG (Jm.inner JV)
    Jm).measurableSet)
private theorem iZ {R:ℝ} (hR:0 < R) (a:ι -> V) (b:ι -> ℝ) (v:V)
    (hb:∀ i,0 < b i) :
    |(0:ℝ)| * ‖v‖ < R ∧ ∀ i,|0 * ⟪a i,v⟫_ℝ| < b i / 2:=by
  simp [hR,half_pos (hb _)]
theorem lf {R:ℝ} (hR:0 < R) (a:ι -> V) (b:ι -> ℝ) (v:V)
    (hb:∀ i,0 < b i) {j:ι} {w:(sphere (0:V) 1)} (hw:w ∈ c7 R a b v j) :
    (aD R a b v w 0) • (w:V) ∈ dy R a b j:=by
  let r:=aD R a b v w 0
  have h0:=iZ hR a b v hb
  have hr:0 < r:=cF hR hb h0.1 h0.2
  have he:r = aK R a b v w (some j) 0 :=
    ey R a b v _ hw.1
  have xh:r < R:=he.trans_lt hw.2
  have hc:=iM hR (hb j) (q:=⟪a j,(w:V)⟫_ℝ) (he.symm.trans_le xh.le)
  have pa:‖(w:V)‖ = 1:=mem_sphere_zero_iff_norm.mp w.2
  have hp:=(jo hR hb pa hr.le h0.1 h0.2).mp
    (show r <= aD R a b v (w:V) 0 from le_rfl)
  refine ⟨?_,?_,?_⟩
  · rw [Jy,Real.norm_of_nonneg hr.le,pa,mul_one]
    exact xh
  · change ⟪a j,r • (w:V)⟫_ℝ = b j
    have vN:=he.trans hc.2.2
    rw [Jk,vN,JF _ hc.1.ne']
  · simpa using hp.2
theorem o0 {R:ℝ} (hR:0 < R) (a:ι -> V) (b:ι -> ℝ) (v:V)
    (hb:∀ i,0 < b i) {j:ι} {x:V} (hx:x ∈ dy R a b j) :
    ∃ w ∈ c7 R a b v j,(aD R a b v w 0) • (w:V) = x:=by
  have qR:x ≠ 0:=by
    rintro rfl
    exact (hb j).ne' (by simpa using hx.2.1.symm)
  have mY:0 < ‖x‖:=norm_pos_iff.mpr qR
  let w':V:=‖x‖⁻¹ • x
  have pa:‖w'‖ = 1:=by
    dsimp [w']
    rw [Jy,Real.norm_of_nonneg (inv_nonneg.mpr mY.le),JA mY.ne']
  let w:(sphere (0:V) 1):=⟨w',mem_sphere_zero_iff_norm.mpr pa⟩
  have bm:‖x‖ • (w:V) = x:=smul_inv_smul₀ mY.ne' x
  let q:=⟪a j,(w:V)⟫_ℝ
  have wP:‖x‖ * q = b j:=by
    have hp:=hx.2.1
    rw [<- bm,Jk] at hp
    exact hp
  have hq:0 < q:=by
    by_contra! h
    have hn:=JT mY.le h
    rw [wP] at hn
    exact (KM (hb j)) hn
  have eh:b j <= 4 * R * q:=by
    have he:=Jr (show ‖x‖ <= 4 * R by linarith [hx.1]) hq.le
    rwa [wP] at he
  have he:aK R a b v w (some j) 0 = ‖x‖:=by
    change bq R (b j) ⟪a j,v⟫_ℝ q 0 = ‖x‖
    rw [bq,if_pos eh,zero_mul,add_zero,Li hq.ne']
    exact wP.symm
  have h0:=iZ hR a b v hb
  have hp:‖x‖ <= aD R a b v w 0 :=
    (jo hR hb pa mY.le h0.1 h0.2).mpr
      (by rw [bm]; simp [hx.1.le,hx.2.2])
  refine ⟨w,⟨?_,he.trans_lt hx.1⟩,?_⟩
  · intro i
    exact he.trans_le (hp.trans (dx _ i))
  · have vN:aD R a b v w 0 = ‖x‖ :=
      Kl ((dx _ (some j)).trans_eq he) hp
    simpa [vN] using bm
theorem kL {R:ℝ} (hR:0 < R)
    (a:ι -> V) (b:ι -> ℝ) (v:V) (hb:∀ i,0 < b i) (j:ι) :
    i5 (c7 R a b v j) (fun w => aD R a b v w 0) =
      Ioo (0:ℝ) 1 • dy R a b j:=by
  ext x
  rw [mz]
  constructor
  · rintro ⟨w,hw,r,hr,xL,rfl⟩
    let p:=aD R a b v w 0
    have hp:0 < p:=hr.trans xL
    refine ⟨r / p,⟨div_pos hr hp,(div_lt_one hp).mpr xL⟩,p • (w:V),
      lf hR a b v hb hw,?_⟩
    change (r / p) • (p • (w:V)) = r • (w:V)
    rw [JH,JF _ hp.ne']
  · rintro ⟨s,hs,y,hy,rfl⟩
    obtain ⟨w,hw,H7⟩:=o0 hR a b v hb hy
    let p:=aD R a b v w 0
    have h0:=iZ hR a b v hb
    have hp:0 < p:=cF hR hb h0.1 h0.2
    refine ⟨w,hw,s * p,mul_pos hs.1 hp,?_,?_⟩
    · simpa using mul_lt_mul_of_pos_right hs.2 hp
    · rw [<- JH]
      exact congrArg (fun z:V => s • z) H7
theorem oO {R:ℝ} (hR:0 < R)
    (a:ι -> V) (b:ι -> ℝ) (hb:∀ i,0 < b i) (j:ι) :
    ((volume:Measure V) (Ioo (0:ℝ) 1 • dy R a b j)).toReal =
      (b j / ‖a j‖ / Module.finrank ℝ V) *
        ((al (Module.finrank ℝ V - 1):Measure V) (dy R a b j)).toReal:=by
  by_cases hj:a j = 0
  · have H8:dy R a b j = ∅:=by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => (hb j).ne' ?_
      simpa [hj] using hx.2.1.symm
    simp [H8]
  have Aw:0 < ‖a j‖:=norm_pos_iff.mpr hj
  let e:=‖a j‖⁻¹ • a j
  let H:=b j / ‖a j‖
  have hH:0 < H:=div_pos (hb j) Aw
  have he:‖e‖ = 1:=by
    dsimp [e]
    rw [Jy,Real.norm_of_nonneg (inv_nonneg.mpr Aw.le),JA Aw.ne']
  let A:=dy R a b j
  let f:NormalSpace e -> V:=fun y => bA e (y,H)
  let S:=f ⁻¹' A
  have hf:Isometry f:=Isometry.of_dist_eq fun y z => by
    change dist ((y:V) + H • e) ((z:V) + H • e) = dist (y:V) (z:V)
    rw [KV]
  have hS:MeasurableSet S:=hf.continuous.measurable (oZ R a b j)
  have ga:f '' S = A:=by
    refine Kh (image_preimage_subset f A) ?_
    intro x hx
    have p8:⟪e,x⟫_ℝ = H:=by
      change ⟪‖a j‖⁻¹ • a j,x⟫_ℝ = _
      rw [Jo,hx.2.1,<- JR]
    have hy:x - H • e ∈ NormalSpace e:=by
      rw [ct,Js,Jk,Jl,
        he,one_pow,mul_one,p8,Ks]
    refine ⟨⟨x - H • e,hy⟩,?_,?_⟩
    · change x - H • e + H • e ∈ A
      rwa [JO]
    · change x - H • e + H • e = x
      rw [JO]
  have Cc:(volume:Measure (NormalSpace e)) S ≠ ∞:=by
    have cB:S ⊆ closedBall (0:NormalSpace e) (R + H):=by
      intro y hy
      have H9:f y ∈ A:=hy
      have yA:‖f y‖ < R:=H9.1
      have hs:=KK (f y) (H • e)
      have xd:f y - H • e = (y:V):=by simp [f,bA]
      rw [xd,Jy,Real.norm_of_nonneg hH.le,he,mul_one] at hs
      apply mem_closedBall_zero_iff.mpr
      exact hs.trans (by linarith [yA.le])
    exact ((measure_mono cB).trans_lt measure_closedBall_lt_top).ne
  have lF:(al (Module.finrank ℝ V - 1):Measure V) A =
      (volume:Measure (NormalSpace e)) S:=by
    rw [<- ga]
    exact bT hf
      (ml (norm_ne_zero_iff.mp (by rw [he]; norm_num))) _
  have hp:=q6 he hH S hS Cc
  change (volume:Measure V) (Ioo (0:ℝ) 1 • f '' S) =
    ENNReal.ofReal (H / Module.finrank ℝ V) * volume S at hp
  rw [ga,<- lF] at hp
  rw [show dy R a b j = A from rfl,hp,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (JN hH.le (Nat.cast_nonneg _))]
theorem jW (hm:2 <= Module.finrank ℝ V)
    {R:ℝ} (hR:0 < R) (a:ι -> V) (b:ι -> ℝ) (v:V)
    (hb:∀ i,0 < b i) (e7:∀ i j,i ≠ j -> b j • a i ≠ b i • a j) (m:ℕ) :
    cz m R a b v none =ᵐ[(Measure.toSphere (volume:Measure V))]
      (cA R a b v none).indicator
        (fun w => ((m:ℝ) * R ^ (m - 1)) * ⟪v,(w:V)⟫_ℝ):=by
  filter_upwards [jV hm hR a b v hb e7 none] with w hw
  by_cases h:w ∈ el R a b v none
  · have ox:=hw.mp h
    have he:=ey R a b v none ox
    have xO:aK R a b v w none 0 = R:=cW hR.le
    rw [cz,indicator_of_mem h,indicator_of_mem ox,he,xO]
    rfl
  · rw [cz,indicator_of_notMem h,indicator_of_notMem (fun hh => h (hw.mpr hh))]
theorem jX (hm:2 <= Module.finrank ℝ V)
    {R:ℝ} (hR:0 < R) (a:ι -> V) (b:ι -> ℝ) (v:V)
    (hb:∀ i,0 < b i) (e7:∀ i j,i ≠ j -> b j • a i ≠ b i • a j) (j:ι)
    {m:ℕ} (mr:0 < m) :
    cz m R a b v (some j) =ᵐ[(Measure.toSphere (volume:Measure V))]
      (c7 R a b v j).indicator
        (fun w => ((m:ℝ) * ⟪a j,v⟫_ℝ / b j) * aD R a b v w 0 ^ m):=by
  filter_upwards [l1 hm hR a b v hb e7 j] with w hw
  by_cases h:w ∈ el R a b v (some j)
  · have ox:=hw.mp h
    let p:=aD R a b v w 0
    have he:p * ⟪a j,(w:V)⟫_ℝ = b j:=by
      have hp:=(lf hR a b v hb ox).2.1
      rw [Jk] at hp
      exact hp
    have hq:⟪a j,(w:V)⟫_ℝ ≠ 0:=by
      intro hz
      rw [hz,mul_zero] at he
      exact (hb j).ne' he.symm
    rw [cz,indicator_of_mem h,indicator_of_mem ox]
    change (m:ℝ) * p ^ (m - 1) * (⟪a j,v⟫_ℝ / ⟪a j,(w:V)⟫_ℝ) =
      ((m:ℝ) * ⟪a j,v⟫_ℝ / b j) * p ^ m
    have hh:p ^ m = p ^ (m - 1) * p:=by
      conv_lhs => rw [<- Nat.sub_add_cancel mr]
      rw [K_]
    have Cd:⟪a j,v⟫_ℝ / ⟪a j,(w:V)⟫_ℝ =
        (⟪a j,v⟫_ℝ / b j) * p:=by
      field_simp [(hb j).ne',hq]
      rw [<- he]
      ring
    rw [Cd,hh]
    ring
  · rw [cz,indicator_of_notMem h,indicator_of_notMem (fun hh => h (hw.mpr hh))]
theorem nk (hm:2 <= Module.finrank ℝ V)
    {R:ℝ} (hR:0 < R) (a:ι -> V) (b:ι -> ℝ) (v:V)
    (hb:∀ i,0 < b i) (e7:∀ i j,i ≠ j -> b j • a i ≠ b i • a j)
    {m:ℕ} (mr:0 < m) (i:Option ι) :
    Integrable (cz m R a b v i) (Measure.toSphere (volume:Measure V)):=by
  cases i with
  | none =>
    have hI:Integrable (fun w:(sphere (0:V) 1) => ⟪v,(w:V)⟫_ℝ) (Measure.toSphere (volume:Measure V)):=by
      refine (integrable_const ‖v‖).mono'
        ((Jm.inner Kp).aestronglyMeasurable) ?_
      exact Eventually.of_forall fun w => by
        simpa [Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp w.2] using JK v (w:V)
    exact ((hI.const_mul _).indicator (ep R a b v none)).congr
      (jW hm hR a b v hb e7 m).symm
  | some j =>
    have h0:=iZ hR a b v hb
    have hI:Integrable (fun w:(sphere (0:V) 1) => aD R a b v w 0 ^ m) (Measure.toSphere (volume:Measure V)):=by
      refine (integrable_const ((2 * R) ^ m)).mono'
        ((dt R a b v 0).pow_const m).aestronglyMeasurable ?_
      exact Eventually.of_forall fun w => by
        have hp:=(cF hR hb (w:=(w:V)) h0.1 h0.2).le
        rw [Real.norm_of_nonneg (Ke hp _)]
        exact Kw hp (dr hR
          (mem_sphere_zero_iff_norm.mp w.2) h0.1) _
    exact ((hI.const_mul _).indicator (er R a b v j)).congr
      (jX hm hR a b v hb e7 j mr).symm
theorem l2 (hm:2 <= Module.finrank ℝ V)
    {R:ℝ} (hR:0 < R) (a:ι -> V) (b:ι -> ℝ) (v:V)
    (hb:∀ i,0 < b i) (e7:∀ i j,i ≠ j -> b j • a i ≠ b i • a j) (j:ι) :
    (∫ w:(sphere (0:V) 1),cz (Module.finrank ℝ V) R a b v (some j) w ∂(Measure.toSphere (volume:Measure V))) =
      (Module.finrank ℝ V:ℝ) *
        (((al (Module.finrank ℝ V - 1):Measure V) (dy R a b j)).toReal *
          (⟪a j,v⟫_ℝ / ‖a j‖)):=by
  let m:=Module.finrank ℝ V
  have mr:0 < m:=by omega
  have h0:=iZ hR a b v hb
  have he:=ki (c7 R a b v j)
    (er R a b v j) (fun w => aD R a b v w 0)
    (dt R a b v 0)
    (fun _ => cF hR hb h0.1 h0.2) mr
  rw [kL hR a b v hb j,
    oO hR a b hb j] at he
  rw [integral_congr_ae (jX hm hR a b v hb e7 j mr),
    integral_indicator (er R a b v j),integral_const_mul]
  have xP:(m:ℝ) ≠ 0:=by exact_mod_cast mr.ne'
  change (b j / ‖a j‖ / (m:ℝ)) *
      ((al (m - 1):Measure V) (dy R a b j)).toReal =
      (∫ w in c7 R a b v j,aD R a b v w 0 ^ m ∂(Measure.toSphere (volume:Measure V))) / m at he
  rw [<- (Lv xP).mp he]
  field_simp [(hb j).ne',xP]
  ring
theorem qA (hm:2 <= Module.finrank ℝ V)
    {R:ℝ} (hR:0 < R) (a:ι -> V) (b:ι -> ℝ) (v:V)
    (hb:∀ i,0 < b i) (e7:∀ i j,i ≠ j -> b j • a i ≠ b i • a j) :
    -(R ^ (Module.finrank ℝ V - 1) *
      ∫ w in cA R a b v none,⟪v,(w:V)⟫_ℝ ∂(Measure.toSphere (volume:Measure V))) =
      ∑ j:ι,((al (Module.finrank ℝ V - 1):Measure V)
        (dy R a b j)).toReal * (⟪a j,v⟫_ℝ / ‖a j‖):=by
  classical
  let m:=Module.finrank ℝ V
  have mr:0 < m:=by omega
  have xP:0 < (m:ℝ):=by exact_mod_cast mr
  have hz:=kK hm hR a b v hb e7
  rw [integral_finset_sum _ (fun i _ => nk hm hR a b v hb e7 mr i),
    Fintype.sum_option] at hz
  rw [integral_congr_ae (jW hm hR a b v hb e7 m),
    integral_indicator (ep R a b v none),integral_const_mul] at hz
  have hsum:(∑ j:ι,∫ w:(sphere (0:V) 1),cz m R a b v (some j) w ∂(Measure.toSphere (volume:Measure V))) =
      ∑ j:ι,(m:ℝ) * (((al (m - 1):Measure V) (dy R a b j)).toReal *
        (⟪a j,v⟫_ℝ / ‖a j‖)):=by
    refine Finset.sum_congr rfl fun j _ => ?_
    exact l2 hm hR a b v hb e7 j
  rw [hsum,<- Finset.mul_sum] at hz
  have he:=(mul_eq_zero.mp (show (m:ℝ) *
      (R ^ (m - 1) * (∫ w in cA R a b v none,⟪v,(w:V)⟫_ℝ ∂(Measure.toSphere (volume:Measure V))) +
        ∑ j:ι,((al (m - 1):Measure V) (dy R a b j)).toReal *
          (⟪a j,v⟫_ℝ / ‖a j‖)) = 0 by
    rw [mul_add,<- Kd]
    exact hz)).resolve_left xP.ne'
  apply neg_eq_iff_add_eq_zero.mpr
  first | exact he | rwa [add_comm]
end
end ag
namespace ag
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal Interval
def df (T z ρ:ℝ):ℝ :=
  (-z + T * Real.sqrt (z ^ 2 + (1 - T ^ 2) * ρ ^ 2)) / (1 - T ^ 2)
private theorem jY (a b ρ:ℝ) :
    |Real.sqrt (a ^ 2 + ρ ^ 2) - Real.sqrt (b ^ 2 + ρ ^ 2)| <= |a - b|:=by
  let A:WithLp 2 (ℝ × ℝ):=WithLp.toLp 2 (a,ρ)
  let B:WithLp 2 (ℝ × ℝ):=WithLp.toLp 2 (b,ρ)
  have ha:‖A‖ = Real.sqrt (a ^ 2 + ρ ^ 2):=by
    rw [WithLp.prod_norm_eq_of_L2]
    simp [A,Real.norm_eq_abs]
  have hb:‖B‖ = Real.sqrt (b ^ 2 + ρ ^ 2):=by
    rw [WithLp.prod_norm_eq_of_L2]
    simp [B,Real.norm_eq_abs]
  have hn:‖A - B‖ = |a - b|:=by
    rw [WithLp.prod_norm_eq_of_L2]
    simp [A,B,Real.norm_eq_abs,WithLp.sub_fst,WithLp.sub_snd,Real.sqrt_sq_eq_abs]
  simpa only [ha,hb,hn] using Ll A B
theorem o1 {T:ℝ} (hT : |T| < 1) (z ρ:ℝ) :
    StrictMono (fun s:ℝ => s + z - T * Real.sqrt (s ^ 2 + ρ ^ 2)):=by
  intro a b hab
  have hd:0 < b - a:=sub_pos.mpr hab
  have hB:=jY b a ρ
  rw [JL hd] at hB
  have hbound :
      T * (Real.sqrt (b ^ 2 + ρ ^ 2) - Real.sqrt (a ^ 2 + ρ ^ 2)) <= |T| * (b - a) :=
    (KT _).trans (by
      rw [abs_mul]
      exact Jn hB (J6 _))
  have ky : |T| * (b - a) < b - a:=mul_lt_of_lt_one_left hd hT
  linarith
theorem jd {T:ℝ} (hT : |T| < 1) (z ρ:ℝ) :
    df T z ρ + z = T * Real.sqrt ((df T z ρ) ^ 2 + ρ ^ 2):=by
  let D:=1 - T ^ 2
  have hD:0 < D:=by
    have h:=abs_lt.mp hT
    dsimp [D]
    nlinarith [mul_pos (show 0 < 1 - T by linarith) (show 0 < 1 + T by linarith)]
  let b:=Real.sqrt (z ^ 2 + D * ρ ^ 2)
  have hb:b ^ 2 = z ^ 2 + D * ρ ^ 2 :=
    Real.sq_sqrt (KU (Ko _) (Jx hD.le (Ko _)))
  let a:=df T z ρ
  have ha:a = (-z + T * b) / D:=rfl
  let w:=(b - T * z) / D
  have hz : |z| <= b:=by
    rw [<- Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (Jx hD.le (Ko _)))
  have hw:0 <= w:=by
    apply JN _ hD.le
    have zd:T * z <= |z|:=calc
      _ <= |T * z|:=KT _
      _ = |T| * |z|:=abs_mul _ _
      _ <= 1 * |z|:=Jr hT.le (J6 _)
      _ = |z|:=one_mul _
    exact sub_nonneg.mpr (zd.trans hz)
  have k2:a ^ 2 + ρ ^ 2 = w ^ 2:=by
    rw [ha]
    dsimp only [w]
    field_simp [hD.ne']
    have H_:D = 1 - T ^ 2:=rfl
    linear_combination -D * hb + (ρ ^ 2 * D - z ^ 2 + b ^ 2) * H_
  change a + z = T * Real.sqrt (a ^ 2 + ρ ^ 2)
  rw [k2,Real.sqrt_sq hw,ha]
  dsimp only [w]
  field_simp [hD.ne']
  dsimp [D]
  ring
theorem qN {T:ℝ} (hT : |T| < 1) (z ρ s:ℝ) :
    s + z <= T * Real.sqrt (s ^ 2 + ρ ^ 2) ↔ s <= df T z ρ:=by
  let f:ℝ -> ℝ:=fun s => s + z - T * Real.sqrt (s ^ 2 + ρ ^ 2)
  have hf:f (df T z ρ) = 0:=K8.mpr (jd hT z ρ)
  have hmono:StrictMono f:=o1 hT z ρ
  calc
    _ ↔ f s <= 0:=sub_nonpos.symm
    _ ↔ f s <= f (df T z ρ):=by rw [hf]
    _ ↔ _:=hmono.le_iff_le
def aF (t c h:ℝ):ℝ :=
  t * Real.sqrt (1 + c * h ^ 2)
def cu (t c B ρ h:ℝ):ℝ :=
  df (aF t c h) (h * B) ρ
theorem f1 (t c:ℝ) :
    HasDerivAt (aF t c) 0 0:=by
  have hp:=(Ka (0:ℝ)).fun_pow 2
  have uR:=(hp.const_mul c).const_add 1
  have hs:=uR.sqrt (by norm_num:(1 + c * (0:ℝ) ^ 2) ≠ 0)
  exact (hs.const_mul t).congr_deriv (by norm_num)
theorem od {t c B ρ:ℝ} (ht : |t| < 1) (hρ:0 < ρ) :
    HasDerivAt (cu t c B ρ) (-B / (1 - t ^ 2)) 0:=by
  have hd:0 < 1 - t ^ 2:=by
    have h:=abs_lt.mp ht
    nlinarith [mul_pos (show 0 < 1 - t by linarith) (show 0 < 1 + t by linarith)]
  have hT:=f1 t c
  have hz:HasDerivAt (fun h:ℝ => h * B) B 0:=by
    simpa using (Ka (0:ℝ)).mul_const B
  have hD:HasDerivAt (fun h => 1 - (aF t c h) ^ 2) 0 0:=by
    simpa using (hT.pow 2).const_sub 1
  have hq:=(hz.pow 2).add (hD.mul_const (ρ ^ 2))
  have hr:(0 * B) ^ 2 +
      (1 - aF t c 0 ^ 2) * ρ ^ 2 ≠ 0:=by
    simpa [aF] using (mul_pos hd (LM hρ)).ne'
  have Ce:=hq.sqrt hr
  have hdiv:1 - aF t c 0 ^ 2 ≠ 0:=by
    simpa [aF] using hd.ne'
  have p9:=(hz.neg.add (hT.mul Ce)).div hD hdiv
  change HasDerivAt (cu t c B ρ) _ 0 at p9
  convert p9 using 1
  simp [aF]
  field_simp [hd.ne']
theorem o2 (T z ρ a b:ℝ) :
    (1 - |T|) * |a - b| <=
      |(a + z - T * Real.sqrt (a ^ 2 + ρ ^ 2)) -
        (b + z - T * Real.sqrt (b ^ 2 + ρ ^ 2))|:=by
  let A:=a - b
  let B:=T * (Real.sqrt (a ^ 2 + ρ ^ 2) - Real.sqrt (b ^ 2 + ρ ^ 2))
  have he:(a + z - T * Real.sqrt (a ^ 2 + ρ ^ 2)) -
        (b + z - T * Real.sqrt (b ^ 2 + ρ ^ 2)) = A - B:=by
    dsimp [A,B]
    ring
  have hB : |B| <= |T| * |A|:=by
    dsimp only [B]
    rw [abs_mul]
    exact Jn (jY a b ρ) (J6 _)
  rw [he]
  linarith [abs_sub_abs_le_abs_sub A B]
theorem kY {t ρ:ℝ} (ht : |t| < 1) (hρ:0 <= ρ) :
    df t 0 ρ = t * ρ / Real.sqrt (1 - t ^ 2):=by
  have hd:0 < 1 - t ^ 2:=by
    have h:=abs_lt.mp ht
    nlinarith [mul_pos (show 0 < 1 - t by linarith) (show 0 < 1 + t by linarith)]
  have hr:=Real.sqrt_pos.mpr hd
  simp only [df,LO,zero_pow (by decide:(2:ℕ) ≠ 0),Kk]
  rw [Real.sqrt_mul hd.le,Real.sqrt_sq hρ]
  apply (div_eq_div_iff hd.ne' hr.ne').2
  linear_combination (t * ρ) * Real.sq_sqrt hd.le
theorem hZ {t ρ:ℝ} (ht : |t| < 1) (hρ:0 <= ρ) :
    Real.sqrt ((df t 0 ρ) ^ 2 + ρ ^ 2) = ρ / Real.sqrt (1 - t ^ 2):=by
  have hd:0 < 1 - t ^ 2:=by
    have h:=abs_lt.mp ht
    nlinarith [mul_pos (show 0 < 1 - t by linarith) (show 0 < 1 + t by linarith)]
  have hr:=Real.sqrt_pos.mpr hd
  rw [kY ht hρ,<- Real.sqrt_sq (JN hρ hr.le)]
  congr 1
  field_simp [hr.ne']
  rw [Real.sq_sqrt hd.le]
  ring
theorem lC {t c h:ℝ} (hc:0 <= c) (hh : |h| <= 1) :
    |aF t c h - t| <= |t| * c * |h|:=by
  have hx:0 <= c * h ^ 2:=Jx hc (Ko _)
  have hs:1 <= Real.sqrt (1 + c * h ^ 2):=calc
    (1:ℝ) = Real.sqrt 1:=Real.sqrt_one.symm
    _ <= Real.sqrt (1 + c * h ^ 2):=Real.sqrt_le_sqrt (by linarith)
  have k2:=Real.sq_sqrt (show 0 <= 1 + c * h ^ 2 by positivity)
  have hk:Real.sqrt (1 + c * h ^ 2) - 1 <= c * h ^ 2:=by
    nlinarith [Ko (Real.sqrt (1 + c * h ^ 2) - 1)]
  have k3:h ^ 2 <= |h|:=by
    have hp:=Jx (J6 h) (sub_nonneg.mpr hh)
    nlinarith [sq_abs h]
  rw [aF,<- mul_sub_one,abs_mul,JW (sub_nonneg.mpr hs),Kd]
  exact Jn (hk.trans (Jn k3 hc)) (J6 _)
theorem q7 {t c k V B ρ h:ℝ} (ht : |t| < 1) (hc:0 <= c)
    (hk:k < 1) (hT : |aF t c h| <= k)
    (hρ:0 <= ρ) (Ia:ρ <= 1) (hB : |B| <= V) (hh : |h| <= 1) :
    |cu t c B ρ h - cu t c B ρ 0| <=
      ((V + |t| * c / Real.sqrt (1 - t ^ 2)) / (1-k)) * |h|:=by
  let T:=aF t c h
  let a:=cu t c B ρ h
  let b:=cu t c B ρ 0
  have hb:b = df t 0 ρ:=by simp [b,cu,aF]
  have ux:=jd (hT.trans_lt hk) (h * B) ρ
  change a + h * B = T * Real.sqrt (a ^ 2 + ρ ^ 2) at ux
  have xO:=jd ht 0 ρ
  rw [<- hb,add_zero] at xO
  have Ib:0 < 1-k:=sub_pos.mpr hk
  have hD:0 < 1 - t ^ 2:=by
    have pP:=abs_lt.mp ht
    nlinarith [mul_pos (show 0 < 1 - t by linarith) (show 0 < 1 + t by linarith)]
  have hr:=Real.sqrt_pos.mpr hD
  have u0:=o2 T (h * B) ρ a b
  have iU:b + h * B - T * Real.sqrt (b ^ 2 + ρ ^ 2) =
      h * B + (t - T) * Real.sqrt (b ^ 2 + ρ ^ 2):=by linear_combination xO
  rw [K8.mpr ux,zero_sub,abs_neg,iU] at u0
  have Ax:Real.sqrt (b ^ 2 + ρ ^ 2) <= 1 / Real.sqrt (1 - t ^ 2):=by
    rw [hb,hZ ht hρ]
    exact J1 Ia hr.le
  have tC : |(t - T) * Real.sqrt (b ^ 2 + ρ ^ 2)| <=
      |t| * c * |h| * (1 / Real.sqrt (1 - t ^ 2)):=by
    rw [abs_mul,abs_sub_comm,JW (Real.sqrt_nonneg _)]
    exact mul_le_mul (lC hc hh) Ax
      (Real.sqrt_nonneg _) (by positivity)
  have hw:(1-k) * |a-b| <= (V + |t| * c / Real.sqrt (1 - t ^ 2)) * |h|:=by
    calc
      _ <= (1 - |T|) * |a-b|:=Jr (sub_le_sub_left hT _) (J6 _)
      _ <= |h * B + (t - T) * Real.sqrt (b ^ 2 + ρ ^ 2)|:=u0
      _ <= |h * B| + |(t - T) * Real.sqrt (b ^ 2 + ρ ^ 2)|:=abs_add_le _ _
      _ <= |h| * V + |t| * c * |h| * (1 / Real.sqrt (1 - t ^ 2)):=by
        rw [abs_mul]
        exact Kn (Jn hB (J6 _)) tC
      _ = _:=by ring
  dsimp only [a,b] at hw
  rw [K4]
  exact (KD Ib).2 (by simpa [JU] using hw)
theorem j8
    {Y:Type*} [MeasurableSpace Y] {μ:Measure Y} [IsFiniteMeasure μ]
    {a:ℝ -> Y -> ℝ} {a':Y -> ℝ} {f:ℝ -> Y -> ℝ} {C:ℝ}
    (Ay:∀ᵐ y ∂μ,HasDerivAt (fun h => a h y) (a' y) 0)
    (e3:∀ᵐ y ∂μ,ContinuousAt (fun s => f s y) (a 0 y))
    (hint:∀ᵐ y ∂μ,Integrable (fun s => f s y))
    (hbound:∀ᵐ y ∂μ,∀ s,‖f s y‖ <= 1)
    (wQ:∀ᶠ h:ℝ in 𝓝 0,∀ᵐ y ∂μ,|a h y - a 0 y| <= C * |h|)
    (lE:∀ h,AEStronglyMeasurable
      (fun y => ∫ s in (a 0 y)..(a h y),f s y) μ) :
    HasDerivAt (fun h => ∫ y,(∫ s in (a 0 y)..(a h y),f s y) ∂μ)
      (∫ y,f (a 0 y) y * a' y ∂μ) 0:=by
  let F (h:ℝ) (y:Y):=∫ s in (a 0 y)..(a h y),f s y
  have vL:(fun y => F 0 y) = 0:=by funext y; simp [F]
  have hl:𝓝[≠] (0:ℝ) <= 𝓝 0:=Jz
  have kT:∀ᵐ y ∂μ,Tendsto (fun h => h⁻¹ * F h y) (𝓝[≠] (0:ℝ))
      (𝓝 (f (a 0 y) y * a' y)):=by
    filter_upwards [Ay,e3,hint] with y hd hc hi
    have hF:=(intervalIntegral.integral_hasDerivAt_right (a:=a 0 y) hi.intervalIntegrable
      hi.aestronglyMeasurable.stronglyMeasurableAtFilter hc).comp 0 hd
    simpa [F,Ju] using hF.tendsto_slope_zero
  have Es:∀ᶠ h:ℝ in 𝓝[≠] (0:ℝ),∀ᵐ y ∂μ,‖h⁻¹ * F h y‖ <= C:=by
    filter_upwards [hl wQ,J5] with h hL hn
    have h₀:h ≠ 0:=hn
    filter_upwards [hL,hbound] with y hy hb
    have w1:‖F h y‖ <= |a h y - a 0 y|:=by
      simpa [F,abs_sub_comm] using
        (intervalIntegral.norm_integral_le_of_norm_le_const (a:=a 0 y) (b:=a h y)
          (C:=1) (fun s _ => hb s))
    rw [norm_mul,Real.norm_eq_abs (h⁻¹),abs_inv]
    calc
      _ <= |h|⁻¹ * (C * |h|):=Jn (w1.trans hy) (by positivity)
      _ = C:=by rw [JU C,<- Kd,JA (abs_ne_zero.mpr h₀),one_mul]
  have Az:=tendsto_integral_filter_of_dominated_convergence (fun _:Y => C)
    (Filter.Eventually.of_forall fun h => (lE h).const_mul (h⁻¹))
    Es (integrable_const C) kT
  refine (hasDerivAt_iff_tendsto_slope_zero).2 ?_
  simpa [F,vL,integral_const_mul,Ju] using Az
end
end ag
namespace ag
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Pointwise ENNReal BigOperators InnerProductSpace Topology Interval
variable {n d:ℕ}
def dK (U:Fin n -> E d) (t:ℝ):Set (E d) :=
  {x | ‖x‖ < 1 ∧ ∀ j,⟪U j,x⟫_ℝ <= t * ‖x‖}
theorem lD (U:Fin n -> E d) (t:ℝ) :
    MeasurableSet (dK U t):=by
  have h :
      dK U t = {x:E d | ‖x‖ < 1} ∩
        ⋂ j,{x | ⟪U j,x⟫_ℝ <= t * ‖x‖}:=by
    ext x; simp [dK]
  rw [h]
  exact (J3 JM Jm).measurableSet.inter
    (MeasurableSet.iInter fun j =>
      (JG (Jm.inner JV)
        (Jm.mul JM)).measurableSet)
theorem j9 (U:Fin n -> E d) (t:ℝ) :
    bX (Metric.sphere 0 1 \ covered U t) = dK U t \ {0}:=by
  ext x
  rw [gU]
  constructor
  · rintro ⟨hx,j_,bm⟩
    have hm:=(d6.mp bm).2
    have Cf (j:Fin n):=hm j
    refine ⟨⟨j_,?_⟩,by simpa using (norm_pos_iff.mp hx)⟩
    intro j
    have hz:=Cf j
    rw [Jk] at hz
    exact (Km hx).mp (by simpa [JR] using hz)
  · rintro ⟨⟨hx,hh⟩,hn⟩
    have hp:0 < ‖x‖:=norm_pos_iff.mpr (by simpa using hn)
    refine ⟨hp,hx,d6.mpr ⟨?_,?_⟩⟩
    · simp [Jy,hp.ne']
    · intro j
      rw [Jk,<- JR]
      exact (Km hp).mpr (hh j)
theorem mN (hd:0 < d) (U:Fin n -> E d) (t:ℝ) :
    (aS d univ).toReal * (cdf U t).toReal =
      (d:ℝ) * (volume (dK U t)).toReal:=by
  have tN:0 < Module.finrank ℝ (E d):=by simpa using hd
  letI:Nontrivial (E d):=Module.finrank_pos_iff.mp tN
  let A:=Metric.sphere (0:E d) 1 \ covered U t
  have hm:MeasurableSet A:=cD.diff (dq U t)
  have Et:=j9 U t
  have heq:cdf U t = (aS d univ)⁻¹ * ((d:ℝ≥0∞) * volume (bX A)):=by
    unfold cdf
    exact cJ hm
  rw [heq,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_mul,
    ENNReal.toReal_natCast]
  change (aS d univ).toReal * ((aS d univ).toReal⁻¹ *
    ((d:ℝ) * (volume (bX (Metric.sphere 0 1 \ covered U t))).toReal)) = _
  rw [Et,measure_diff_null (measure_singleton (0:E d)),<- Kd,
    J_,one_mul]
  exact ENNReal.toReal_ne_zero.mpr ⟨fH hd,measure_ne_top _ _⟩
def aW (u:E d) (y:aq u) (s:ℝ):E d :=
  (y:E d) + s • u
theorem jZ (u:E d) :
    Continuous (fun p:aq u × ℝ => aW u p.1 p.2):=by
  exact (Kp.comp KW).add (Lm.smul Jm)
theorem gn {u:E d} (hu:‖u‖ = 1)
    (y:aq u) (s:ℝ) :
    ‖aW u y s‖ = Real.sqrt (s ^ 2 + ‖y‖ ^ 2):=by
  rw [<- Real.sqrt_sq (Jw (aW u y s))]
  congr 1
  simpa [aW,add_comm] using
    (show ‖s • u + (y:E d)‖ ^ 2 = s ^ 2 + ‖y‖ ^ 2 by
      rw [JI,Jy,Real.norm_eq_abs,hu,mul_one,sq_abs,
        Jo,cU.mp y.property]
      rw [show ‖(y:E d)‖ = ‖y‖ from rfl]
      ring)
theorem oP {u v:E d} (hu:‖u‖ = 1) (hv:⟪u,v⟫_ℝ = 0)
    (h:ℝ):‖u + h • v‖ = Real.sqrt (1 + ‖v‖ ^ 2 * h ^ 2):=by
  rw [<- Real.sqrt_sq (Jw (u + h • v))]
  congr 1
  rw [JI,hu,Jy,Real.norm_eq_abs,Jk,hv,mul_zero,
    mul_pow,sq_abs]
  ring
theorem mO {u v:E d}
    (hu:‖u‖ = 1) (hv:⟪u,v⟫_ℝ = 0) {t h:ℝ}
    (hT : |aF t (‖v‖ ^ 2) h| < 1)
    (y:aq u) (s:ℝ) :
    ⟪tilted u v h,aW u y s⟫_ℝ <= t * ‖aW u y s‖ ↔
      s <= cu t (‖v‖ ^ 2) ⟪v,(y:E d)⟫_ℝ ‖y‖ h:=by
  have hp:0 < ‖u + h • v‖:=by
    rw [oP hu hv]
    positivity
  have pT:⟪v,u⟫_ℝ = 0:=by rw [Jq u v,hv]
  have hi:⟪u + h • v,aW u y s⟫_ℝ =
      s + h * ⟪v,(y:E d)⟫_ℝ:=by
    simp [aW,J4,Jp,
      Jo,Jk,cU.mp y.property,pT,
      Jl,hu,add_comm]
  rw [tilted,Jo,<- JR,Km hp,hi,
    gn hu,oP hu hv]
  have heq:t * Real.sqrt (s ^ 2 + ‖y‖ ^ 2) * Real.sqrt (1 + ‖v‖ ^ 2 * h ^ 2) =
      aF t (‖v‖ ^ 2) h * Real.sqrt (s ^ 2 + ‖y‖ ^ 2):=by
    unfold aF
    ring
  rw [heq]
  exact qN hT _ _ _
def a7 (U:Fin n -> E d) (i:Fin n) (t:ℝ) :
    Set (aq (U i) × ℝ) :=
  {p | ‖aW (U i) p.1 p.2‖ < 1 ∧
    ∀ j,j ≠ i -> ⟪U j,aW (U i) p.1 p.2⟫_ℝ <=
      t * ‖aW (U i) p.1 p.2‖}
def ch (U:Fin n -> E d) (i:Fin n) (t s:ℝ)
    (y:aq (U i)):ℝ :=
  (a7 U i t).indicator (fun _ => (1:ℝ)) (y,s)
def aG (U:Fin n -> E d) (i:Fin n) (t:ℝ)
    (v:E d) (h:ℝ) (y:aq (U i)):ℝ :=
  cu t (‖v‖ ^ 2) ⟪v,(y:E d)⟫_ℝ ‖y‖ h
theorem gK (U:Fin n -> E d) (i:Fin n) (t:ℝ) :
    MeasurableSet (a7 U i t):=by
  let S (j:Fin n):Set (aq (U i) × ℝ):=if j = i then univ else
    {p | ⟪U j,aW (U i) p.1 p.2⟫_ℝ <= t * ‖aW (U i) p.1 p.2‖}
  have heq:a7 U i t =
      {p | ‖aW (U i) p.1 p.2‖ < 1} ∩ ⋂ j,S j:=by
    ext p
    have h:∀ j,p ∈ S j ↔ j ≠ i -> ⟪U j,aW (U i) p.1 p.2⟫_ℝ <=
        t * ‖aW (U i) p.1 p.2‖:=by
      intro j
      by_cases hj:j = i <;> simp [S,hj]
    simp [a7,h]
  rw [heq]
  have hc:=jZ (U i)
  refine (J3 hc.norm Jm).measurableSet.inter
    (MeasurableSet.iInter fun j => ?_)
  by_cases hj:j = i
  · simp [S,hj]
  · simpa [S,hj] using
      (JG (Jm.inner hc) (Jm.mul hc.norm)).measurableSet
theorem nn (U:Fin n -> E d) (i:Fin n) (t:ℝ)
    (v:E d) (h:ℝ):Continuous (aG U i t v h):=by
  unfold aG cu df
  let T:=aF t (‖v‖ ^ 2) h
  change Continuous (fun y:aq (U i) =>
    (- (h * ⟪v,(y:E d)⟫_ℝ) +
      T * Real.sqrt ((h * ⟪v,(y:E d)⟫_ℝ) ^ 2 + (1 - T ^ 2) * ‖y‖ ^ 2)) / (1 - T ^ 2))
  have hc:Continuous (fun y:aq (U i) => h * ⟪v,(y:E d)⟫_ℝ) :=
    Jm.mul (Jm.inner Kp)
  exact (hc.neg.add (Jm.mul ((hc.pow 2).add
    (Jm.mul (JM.pow 2))).sqrt)).div_const _
theorem kM
    {U:Fin n -> E d} (hU:ai U) (i:Fin n)
    {v:E d} (hv:⟪U i,v⟫_ℝ = 0) {t h:ℝ}
    (hT : |aF t (‖v‖ ^ 2) h| < 1) :
    bA (U i) ⁻¹' dK (cn U i v h) t =
      a7 U i t ∩ {p | p.2 <= aG U i t v h p.1}:=by
  ext p
  change ((‖aW (U i) p.1 p.2‖ < 1) ∧ ∀ j,
    ⟪cn U i v h j,aW (U i) p.1 p.2⟫_ℝ <= t * ‖aW (U i) p.1 p.2‖)
    ↔ p ∈ a7 U i t ∧ p.2 <= aG U i t v h p.1
  have AA:=mO (hU i) hv hT p.1 p.2
  constructor
  · rintro ⟨hb,hh⟩
    refine ⟨⟨hb,fun j hj => ?_⟩,?_⟩
    · simpa [cn,Function.update_of_ne hj] using hh j
    · exact AA.mp (by simpa [cn] using hh i)
  · rintro ⟨⟨hb,hh⟩,eh⟩
    refine ⟨hb,fun j => ?_⟩
    by_cases hj:j = i
    · subst j
      simpa [cn] using AA.mpr eh
    · simpa [cn,Function.update_of_ne hj] using hh j hj
theorem dS {U:Fin n -> E d} (hU:ai U)
    (i:Fin n) (t:ℝ):a7 U i t ⊆
      (ball (0:aq (U i)) 1) ×ˢ Icc (-1:ℝ) 1:=by
  intro p hp
  have hn:‖aW (U i) p.1 p.2‖ < 1:=hp.1
  have hs:‖aW (U i) p.1 p.2‖ ^ 2 < 1:=by
    nlinarith [mul_pos (sub_pos.mpr hn)
      (show 0 < 1 + ‖aW (U i) p.1 p.2‖ by positivity)]
  rw [gn (hU i),Real.sq_sqrt (by positivity)] at hs
  have hb:‖p.1‖ < 1:=by
    by_contra! h
    have h':1 <= ‖p.1‖ ^ 2:=by nlinarith
    linarith [Ko p.2]
  have hc : -1 <= p.2 ∧ p.2 <= 1:=by
    constructor <;> by_contra! h <;> nlinarith [Ko ‖p.1‖]
  exact ⟨by simpa [Metric.mem_ball] using hb,hc⟩
theorem q8 (U:Fin n -> E d) (i:Fin n) (t s:ℝ)
    (y:aq (U i)):‖ch U i t s y‖ <= 1:=by
  by_cases h:(y,s) ∈ a7 U i t <;> simp [ch,h]
theorem f9 {U:Fin n -> E d} (hU:ai U)
    (i:Fin n) (t:ℝ) (y:aq (U i)) :
    Integrable (fun s => ch U i t s y):=by
  let A:=(fun s:ℝ => (y,s)) ⁻¹' a7 U i t
  have hA:MeasurableSet A :=
    (JE.prodMk Lc) (gK U i t)
  have cB:A ⊆ Icc (-1:ℝ) 1 :=
    fun _ h => (dS hU i t h).2
  have he:(fun s => ch U i t s y) = A.indicator (fun _:ℝ => (1:ℝ)):=by
    funext s
    by_cases h:(y,s) ∈ a7 U i t <;> simp [A,ch,h]
  rw [he,integrable_indicator_iff hA]
  exact integrableOn_const ((measure_mono cB).trans_lt Ln).ne
def b9 (U:Fin n -> E d) (i:Fin n) (t:ℝ)
    (v:E d) (h:ℝ) (y:aq (U i)):ℝ :=
  ∫ s in Iic (aG U i t v h y),ch U i t s y
private def e8 (U:Fin n -> E d) (i:Fin n) (t:ℝ)
    (v:E d) (h:ℝ):Set (aq (U i) × ℝ) :=
  a7 U i t ∩ {p | p.2 <= aG U i t v h p.1}
private theorem eY (U:Fin n -> E d) (i:Fin n) (t:ℝ)
    (v:E d) (h:ℝ):MeasurableSet (e8 U i t v h) :=
  (gK U i t).inter
    (JG Lm
      ((nn U i t v h).comp KW)).measurableSet
private theorem dn (U:Fin n -> E d) (i:Fin n) (t:ℝ)
    (v:E d) (h:ℝ) (y:aq (U i)) :
    b9 U i t v h y =
      ∫ s:ℝ,(e8 U i t v h).indicator (fun _ => (1:ℝ)) (y,s):=by
  rw [b9,<- integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => by
    by_cases hm:(y,s) ∈ a7 U i t <;>
      by_cases eh:s <= aG U i t v h y <;>
      simp [ch,e8,hm,eh]
theorem fP (U:Fin n -> E d) (i:Fin n) (t:ℝ)
    (v:E d) (h:ℝ) :
    StronglyMeasurable (b9 U i t v h):=by
  rw [show b9 U i t v h = (fun y => ∫ s:ℝ,
      (e8 U i t v h).indicator (fun _ => (1:ℝ)) (y,s)) from
    funext (dn U i t v h)]
  have pb:Measurable ((e8 U i t v h).indicator (fun _ => (1:ℝ))) :=
    JE.indicator (eY U i t v h)
  exact pb.stronglyMeasurable.integral_prod_right'
theorem eO {U:Fin n -> E d} (hU:ai U)
    (i:Fin n) (t:ℝ) (v:E d) (h:ℝ) (y:aq (U i)) :
    b9 U i t v h y - b9 U i t v 0 y =
      ∫ s in (aG U i t v 0 y)..(aG U i t v h y),
        ch U i t s y :=
  intervalIntegral.integral_Iic_sub_Iic
    (f9 hU i t y).integrableOn
    (f9 hU i t y).integrableOn
theorem j0 {U:Fin n -> E d}
    (hU:ai U) (i:Fin n) (t:ℝ) (v:E d) (h:ℝ) :
    Integrable (b9 U i t v h) (volume:Measure (aq (U i))):=by
  let X:=aq (U i)
  let S:=e8 U i t v h
  let μ:Measure (X × ℝ):=(volume:Measure X).prod (volume:Measure ℝ)
  have vf:S ⊆ (ball (0:X) 1) ×ˢ Icc (-1:ℝ) 1 :=
    fun _ hz => dS hU i t hz.1
  have sQ:μ S < ⊤:=by
    refine (measure_mono vf).trans_lt ?_
    change (volume:Measure X).prod (volume:Measure ℝ)
      (ball (0:X) 1 ×ˢ Icc (-1:ℝ) 1) < ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_ball_lt_top (μ:=(volume:Measure X)))
      (Ln (μ:=(volume:Measure ℝ)))
  have pE:Integrable (S.indicator (fun _:X × ℝ => (1:ℝ))) μ :=
    (integrableOn_const sQ.ne).integrable_indicator
      (eY U i t v h)
  have hF:=pE.integral_prod_left
  rw [show b9 U i t v h = (fun y => ∫ s:ℝ,
      S.indicator (fun _ => (1:ℝ)) (y,s)) from
    funext (dn U i t v h)]
  exact hF
theorem mc {U:Fin n -> E d}
    (hd:0 < d) (hU:ai U) (i:Fin n) {v:E d}
    (hv:⟪U i,v⟫_ℝ = 0) {t h:ℝ}
    (hT : |aF t (‖v‖ ^ 2) h| < 1) :
    (aS d univ).toReal * (cdf (cn U i v h) t).toReal =
      (d:ℝ) * ∫ y in ball (0:aq (U i)) 1,b9 U i t v h y:=by
  let X:=aq (U i)
  let S:=e8 U i t v h
  let μ:Measure (X × ℝ):=(volume:Measure X).prod (volume:Measure ℝ)
  have Cg:MeasurePreserving (bA (U i)) μ (volume:Measure (E d)) :=
    eK (hU i)
  have Dn:=Cg.measure_preimage (lD (cn U i v h) t).nullMeasurableSet
  have i6:bA (U i) ⁻¹' dK (cn U i v h) t = S :=
    kM hU i hv hT
  rw [i6] at Dn
  have pb:MeasurableSet S:=eY U i t v h
  have vf:S ⊆ (ball (0:X) 1) ×ˢ Icc (-1:ℝ) 1 :=
    fun _ hz => dS hU i t hz.1
  have sQ:μ S < ⊤:=by
    refine (measure_mono vf).trans_lt ?_
    change (volume:Measure X).prod (volume:Measure ℝ)
      (ball (0:X) 1 ×ˢ Icc (-1:ℝ) 1) < ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_ball_lt_top (μ:=(volume:Measure X)))
      (Ln (μ:=(volume:Measure ℝ)))
  have pE:Integrable (S.indicator (fun _:X × ℝ => (1:ℝ))) μ :=
    (integrableOn_const sQ.ne).integrable_indicator pb
  have hS:(μ S).toReal = ∫ y:X,b9 U i t v h y:=by
    change μ.real S = _
    rw [<- integral_indicator_one pb]
    change (∫ z:X × ℝ,S.indicator (fun _ => (1:ℝ)) z
      ∂((volume:Measure X).prod (volume:Measure ℝ))) = _
    rw [integral_prod _ pE]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => (dn U i t v h y).symm
  have vY:(∫ y:X,b9 U i t v h y) =
      ∫ y in ball (0:X) 1,b9 U i t v h y:=by
    rw [<- integral_indicator K1]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      by_cases hy:y ∈ ball (0:X) 1
      · simp [hy]
      · simp only [indicator_of_notMem hy]
        rw [dn]
        have hn:∀ s:ℝ,(y,s) ∉ S:=fun s hs => hy (vf hs).1
        simp [hn,S]
  rw [mN hd,<- Dn]
  exact congrArg (fun z:ℝ => (d:ℝ) * z) (hS.trans vY)
end
end ag
namespace ag
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology Pointwise InnerProductSpace ENNReal Interval
section Null
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
theorem qa (hd:2 <= Module.finrank ℝ V) {w:V}
    (hw:w ≠ 0) (b:ℝ) :
    ((volume:Measure V).restrict (ball 0 1)) {y | ⟪w,y⟫_ℝ = b * ‖y‖} = 0:=by
  let A:Set (sphere (0:V) 1):={z | ⟪w,(z:V)⟫_ℝ = b}
  let C:=Ioo (0:ℝ) 1 • (Subtype.val '' A)
  let S:Set V:={y | ⟪w,y⟫_ℝ = b * ‖y‖}
  have hA:MeasurableSet A :=
    (JX (Jm.inner Kp) Jm).measurableSet
  have hS:MeasurableSet S :=
    (JX (Jm.inner JV)
      (Jm.mul JM)).measurableSet
  have AF:=eM hd hw b
  change (volume:Measure V).toSphere A = 0 at AF
  rw [Measure.toSphere_apply' _ hA] at AF
  have hC:(volume:Measure V) C = 0 :=
    (mul_eq_zero.mp AF).resolve_left (by exact_mod_cast (show Module.finrank ℝ V ≠ 0 by omega))
  have cB:S ∩ ball 0 1 ⊆ {0} ∪ C:=by
    intro y hy
    by_cases uN:y = 0
    · exact Or.inl (by simp [uN])
    have ra:0 < ‖y‖:=norm_pos_iff.mpr uN
    let z:sphere (0:V) 1 :=
      ⟨‖y‖⁻¹ • y,by simp [Jy,ra.ne']⟩
    have sP:z ∈ A:=by
      have Ic:⟪w,y⟫_ℝ = b * ‖y‖:=hy.1
      change ⟪w,‖y‖⁻¹ • y⟫_ℝ = b
      rw [Jk,Ic,JU b,<- Kd,
        JA ra.ne',one_mul]
    refine Or.inr ⟨‖y‖,⟨ra,by simpa [Metric.mem_ball] using hy.2⟩,
      (z:V),⟨z,sP,rfl⟩,?_⟩
    change ‖y‖ • (‖y‖⁻¹ • y) = y
    rw [JH,J_ ra.ne',Kt]
  change ((volume:Measure V).restrict (ball 0 1)) S = 0
  rw [Measure.restrict_apply hS]
  letI:Nontrivial V:=Module.finrank_pos_iff.mp (by omega:0 < Module.finrank ℝ V)
  exact measure_mono_null cB (measure_union_null (measure_singleton _) hC)
end Null
section wR
variable {n d:ℕ} {U:Fin n -> E d} {t:ℝ} {i:Fin n} {v:E d}
theorem qb (ht : |t| < 1) (y:aq (U i)) :
    aG U i t v 0 y = t * ‖y‖ / a3 t:=by
  rw [aG,cu,aF,zero_pow (by decide:(2:ℕ) ≠ 0),
    mul_zero,add_zero,Real.sqrt_one,mul_one,zero_mul,kY ht (Jw _)]
  rfl
theorem fQ (hU:ai U) (ht : |t| < 1)
    (y:aq (U i)) :
    ‖aW (U i) y (aG U i t v 0 y)‖ = ‖y‖ / a3 t:=by
  have eh:aG U i t v 0 y = df t 0 ‖y‖:=by
    simp [aG,cu,aF]
  rw [gn (hU i),eh,hZ ht (Jw _)]
  rfl
theorem kZ (hU:ai U) (ht : |t| < 1)
    (y:aq (U i)) (j:Fin n) :
    let p:=aW (U i) y (aG U i t v 0 y)
    ⟪U j,p⟫_ℝ - t * ‖p‖ =
      ⟪bO U hU i j,y⟫_ℝ -
      (aV U t i j / a3 t) * ‖y‖:=by
  dsimp only
  rw [fQ hU ht,dY,aW,
    Jp,Jk,qb ht,
    Jq (U i) (U j),aV]
  ring
theorem o3 (hd:3 <= d) (hU:ai U)
    (hinj:Function.Injective U) (ht:0 < t) (gf : |t| < 1) (i:Fin n) :
    ∀ᵐ y ∂((volume:Measure (aq (U i))).restrict (ball 0 1)),
      0 < ‖y‖ ∧ ‖y‖ ≠ a3 t ∧
      ∀ j,j ≠ i ->
        ⟪bO U hU i j,y⟫_ℝ ≠
          (aV U t i j / a3 t) * ‖y‖:=by
  let X:=aq (U i)
  let μ:Measure X:=volume.restrict (ball 0 1)
  have tN:2 <= Module.finrank ℝ X:=by
    dsimp only [X]
    rw [iJ (hU i)]
    omega
  letI:Nontrivial X:=Module.finrank_pos_iff.mp (by omega:0 < Module.finrank ℝ X)
  have dg:∀ᵐ y:X ∂μ,y ≠ 0 :=
    (ae_iff.mpr (by simpa using (measure_singleton (0:X) :
      (volume:Measure X) {0} = 0))).filter_mono (ae_mono Measure.restrict_le_self)
  have hR:=ej gf
  have Eu:∀ᵐ y:X ∂(volume:Measure X),‖y‖ ≠ a3 t:=by
    apply ae_iff.mpr
    have he:{y:X | ¬ ‖y‖ ≠ a3 t} = sphere (0:X) (a3 t):=by
      ext y
      simp [Metric.mem_sphere]
    rw [he]
    exact (volume:Measure X).addHaar_sphere (0:X) (a3 t)
  have Ie:∀ᵐ y:X ∂μ,‖y‖ ≠ a3 t :=
    Eu.filter_mono (ae_mono Measure.restrict_le_self)
  have Ih (j:Fin n):∀ᵐ y:X ∂μ,0 < ‖y‖ -> j ≠ i ->
      ⟪bO U hU i j,y⟫_ℝ ≠
        (aV U t i j / a3 t) * ‖y‖:=by
    by_cases hz:bO U hU i j = 0
    · exact Filter.Eventually.of_forall fun y hy jg => by
        rw [hz,Ki]
        exact (mul_pos (div_pos (fS hU hinj ht jg.symm) hR) hy).ne
    · exact (ae_iff.mpr (by simpa only [not_not] using
        qa                    tN  hz (aV              U t i j / a3          t))).mono
          (fun _ h _ _ => h)
  filter_upwards [dg,Ie,Filter.eventually_all.mpr Ih] with y hy hs hh
  exact ⟨norm_pos_iff.mpr hy,hs,fun j hj => hh j (norm_pos_iff.mpr hy) hj⟩
private theorem fy {f g:ℝ -> ℝ} {a:ℝ}
    (hf:ContinuousAt f a) (hg:ContinuousAt g a) (dg:f a ≠ g a) :
    ∀ᶠ x in 𝓝 a,(f x <= g x ↔ f a <= g a):=by
  rcases Ky dg with h | h
  · exact (hf.eventually_lt hg h).mono (fun _ hx => Ld hx.le h.le)
  · exact (hg.eventually_lt hf h).mono (fun _ hx => K2 hx.not_ge h.not_ge)
private theorem o4 {f g:ℝ -> ℝ} {a:ℝ}
    (hf:ContinuousAt f a) (hg:ContinuousAt g a) (dg:f a ≠ g a) :
    ∀ᶠ x in 𝓝 a,(f x < g x ↔ f a < g a):=by
  rcases Ky dg with h | h
  · exact (hf.eventually_lt hg h).mono (fun _ hx => Ld hx h)
  · exact (hg.eventually_lt hf h).mono (fun _ hx => K2 hx.not_gt h.not_gt)
theorem i0 (hU:ai U) (ht : |t| < 1)
    (y:aq (U i)) (hn:‖y‖ ≠ a3 t)
    (hw:∀ j,j ≠ i ->
      ⟪bO U hU i j,y⟫_ℝ ≠
        (aV U t i j / a3 t) * ‖y‖) :
    ContinuousAt (fun s => ch U i t s y) (aG U i t v 0 y):=by
  let a:=aG U i t v 0 y
  let p:=aW (U i) y
  have hp:Continuous p:=(jZ (U i)).comp
    (Jm.prodMk JV)
  have Ar:‖p a‖ ≠ 1:=by
    change ‖aW (U i) y (aG U i t v 0 y)‖ ≠ 1
    rw [fQ hU ht]
    intro he
    exact hn (by simpa using (Li (ej ht).ne').mp he)
  have cK:∀ᶠ s in 𝓝 a,(‖p s‖ < 1 ↔ ‖p a‖ < 1) :=
    o4 hp.norm.continuousAt Jv Ar
  have Ch (j:Fin n):∀ᶠ s in 𝓝 a,j ≠ i ->
      (⟪U j,p s⟫_ℝ <= t * ‖p s‖ ↔ ⟪U j,p a⟫_ℝ <= t * ‖p a‖):=by
    by_cases hj:j = i
    · exact Filter.Eventually.of_forall fun _ h => (h hj).elim
    have mX:⟪U j,p a⟫_ℝ ≠ t * ‖p a‖:=by
      intro he
      have hz:⟪U j,p a⟫_ℝ - t * ‖p a‖ = 0:=K8.mpr he
      exact hw j hj (K8.mp ((kZ hU ht y j).symm.trans hz))
    exact (fy (Jm.inner hp).continuousAt
      (Jm.mul hp.norm).continuousAt mX).mono (fun _ he _ => he)
  have he:∀ᶠ s in 𝓝 a,(y,s) ∈ a7 U i t ↔ (y,a) ∈ a7 U i t:=by
    filter_upwards [cK,Filter.eventually_all.mpr Ch] with s hb hQ
    exact and_congr hb (KR fun j => KE (hQ j))
  have hc:ContinuousAt (fun _:ℝ => ch U i t a y) a:=Jv
  apply hc.congr
  exact he.mono (fun s hs => by
    by_cases ha:(y,a) ∈ a7 U i t
    · simp [ch,ha,hs.mpr ha]
    · have hb:(y,s) ∉ a7 U i t:=fun h => ha (hs.mp h)
      simp [ch,ha,hb])
theorem jx (hd:3 <= d)
    (hU:ai U) (hinj:Function.Injective U) (ht:0 < t) (gf : |t| < 1)
    (i:Fin n) (v:E d) (hv:⟪U i,v⟫_ℝ = 0) :
    HasDerivAt
      (fun h => (aS d univ).toReal * (cdf (cn U i v h) t).toReal)
      ((d:ℝ) * ∫ y in ball (0:aq (U i)) 1,
        ch U i t (aG U i t v 0 y) y *
          (-⟪v,(y:E d)⟫_ℝ / (1 - t ^ 2))) 0:=by
  let X:=aq (U i)
  let μ:Measure X:=(volume:Measure X).restrict (ball 0 1)
  let a:=aG U i t v
  let a' (y:X):=-⟪v,(y:E d)⟫_ℝ / (1 - t ^ 2)
  let f:=fun s y => ch U i t s y
  let c:=‖v‖ ^ 2
  let k:=(|t| + 1) / 2
  let C:=(‖v‖ + |t| * c / a3 t) / (1 - k)
  letI:IsFiniteMeasure μ:=⟨by
    change ((volume:Measure X).restrict (ball 0 1)) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have r_:=o3 (U:=U) hd hU hinj ht gf i
  have kp:∀ᵐ y:X ∂μ,HasDerivAt (fun h => a h y) (a' y) 0 :=
    r_.mono fun _ h => od gf h.1
  have e3:∀ᵐ y:X ∂μ,ContinuousAt (fun s => f s y) (a 0 y) :=
    r_.mono fun y h => i0 hU gf y h.2.1 h.2.2
  have hk:k < 1:=by dsimp [k]; linarith
  have Ii : |t| < k:=by dsimp [k]; linarith
  have i6 : |aF t c 0| < k:=by
    simpa [aF] using Ii
  have xQ:∀ᶠ h:ℝ in 𝓝 0,|aF t c h| < k :=
    (f1 t c).continuousAt.abs.eventually_lt
      Jv i6
  have AG:∀ᶠ h:ℝ in 𝓝 0,|h| <= 1 :=
    ((continuous_abs.continuousAt (x:=(0:ℝ))).eventually_lt Jv
      (by norm_num : |(0:ℝ)| < 1)).mono (fun _ h => h.le)
  have wQ:∀ᶠ h:ℝ in 𝓝 0,∀ᵐ y:X ∂μ,|a h y - a 0 y| <= C * |h|:=by
    filter_upwards [xQ,AG] with h xQ AG
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure X)) K1] with y hy
    have hr:‖y‖ < 1:=by simpa [Metric.mem_ball] using hy
    have hB:=(JK v (y:E d)).trans
      (KS (Jw v) hr.le)
    exact q7 gf (Ko _) hk xQ.le (Jw _) hr.le hB AG
  have lE (h:ℝ) :
      AEStronglyMeasurable (fun y:X => ∫ s in (a 0 y)..(a h y),f s y) μ:=by
    have hh:(fun y:X => b9 U i t v h y - b9 U i t v 0 y) =
        (fun y:X => ∫ s in (a 0 y)..(a h y),f s y) :=
      funext (eO hU i t v h)
    rw [<- hh]
    exact ((fP U i t v h).sub
      (fP U i t v 0)).aestronglyMeasurable
  have hD:=j8 kp e3
    (Filter.Eventually.of_forall (f9 hU i t))
    (Filter.Eventually.of_forall (fun y s => q8 U i t s y))
    wQ lE
  let F (h:ℝ):=∫ y:X,b9 U i t v h y ∂μ
  have Ij:HasDerivAt (fun h => (d:ℝ) *
      (∫ y:X,(∫ s in (a 0 y)..(a h y),f s y) ∂μ) + (d:ℝ) * F 0)
      ((d:ℝ) * ∫ y:X,f (a 0 y) y * a' y ∂μ) 0 :=
    (hD.const_mul (d:ℝ)).add_const _
  refine Ij.congr_of_eventuallyEq ?_
  filter_upwards [xQ] with h hT
  rw [mc (by omega) hU i hv (hT.trans hk)]
  change (d:ℝ) * F h = (d:ℝ) *
    (∫ y:X,(∫ s in (a 0 y)..(a h y),f s y) ∂μ) + (d:ℝ) * F 0
  have iU:(fun y:X => ∫ s in (a 0 y)..(a h y),f s y) =
      (fun y:X => b9 U i t v h y - b9 U i t v 0 y) :=
    (funext (eO hU i t v h)).symm
  rw [iU,integral_sub (j0 hU i t v h).integrableOn
    (j0 hU i t v 0).integrableOn]
  change (d:ℝ) * F h = (d:ℝ) * (F h - F 0) + (d:ℝ) * F 0
  ring
end wR
end
end ag
namespace ag
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology Pointwise InnerProductSpace ENNReal Interval
theorem mP (m:ℕ) {R:ℝ} (hR:0 < R) :
    (∫ x in Iio (⟨R,hR⟩:Ioi (0:ℝ)),(x:ℝ) ∂Measure.volumeIoiPow m) =
      R ^ (m+2) / (m+2:ℝ):=by
  let S:=Iio (⟨R,hR⟩:Ioi (0:ℝ))
  let f:Ioi (0:ℝ) -> ℝ≥0∞:=fun x => ENNReal.ofReal ((x:ℝ)^m)
  have hf:Measurable f :=
    ENNReal.measurable_ofReal.comp (JJ.pow_const m)
  have ky:∀ᵐ x ∂((Measure.comap (Subtype.val:Ioi (0:ℝ) -> ℝ) volume).restrict S),f x < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  change ∫ x in S,(x:ℝ) ∂Measure.volumeIoiPow m = _
  rw [Measure.volumeIoiPow,setIntegral_withDensity_eq_setIntegral_toReal_smul hf ky _ KF]
  have lQ:(∫ x in S,(f x).toReal • (x:ℝ) ∂(volume.comap Subtype.val)) =
      ∫ x in S,(x:ℝ)^(m+1) ∂(volume.comap Subtype.val):=by
    apply setIntegral_congr_fun KF
    intro x _
    simp [f,ENNReal.toReal_ofReal (Ke x.property.le _),Ju,K_]
  change (∫ x in S,(f x).toReal • (x:ℝ) ∂(volume.comap Subtype.val)) = _
  rw [lQ,<- integral_indicator KF]
  change (∫ x:Ioi (0:ℝ),(Iio R).indicator (fun s:ℝ => s ^ (m+1)) (x:ℝ)
      ∂(volume.comap Subtype.val)) = _
  rw [integral_subtype_comap Kf,setIntegral_indicator KF]
  rw [Ioi_inter_Iio]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,<- J0 hR.le,integral_pow]
  simp only [zero_pow (by omega:m + 1 + 1 ≠ 0),K7,
    Nat.cast_add,Nat.cast_one]
  ring
section Sphere
variable {n d:ℕ} {U:Fin n -> E d} {t:ℝ} {i:Fin n} {v:E d}
private theorem mA (z:sphere (0:aq (U i)) 1)
    {r:ℝ} (hr:0 <= r):‖r • (z:aq (U i))‖ = r:=by
  have hz:‖(z:aq (U i))‖ = 1:=by
    simpa [Metric.mem_sphere] using z.property
  rw [Jy,Real.norm_eq_abs,JW hr,hz,mul_one]
theorem kN (ht : |t| < 1)
    (z:sphere (0:aq (U i)) 1) {r:ℝ} (hr:0 <= r) :
    aW (U i) (r • (z:aq (U i)))
      (aG U i t v 0 (r • (z:aq (U i)))) =
        (r / a3 t) • c3 (U i) t z:=by
  have hR:=ej ht
  have ha :
      aG U i t v 0 (r • (z:aq (U i))) =
        t * r / a3 t:=by
    unfold aG cu
    rw [show aF t (‖v‖^2) 0 = t by simp [aF],
      zero_mul,kY ht (Jw _),mA z hr]
    rfl
  rw [ha,aW,c3,K9,JH,JH]
  change r • ((z:aq (U i)):E d) + (t * r / a3 t) • U i =
    ((r / a3 t) * t) • U i +
      ((r / a3 t) * a3 t) • ((z:aq (U i)):E d)
  rw [JF _ hR.ne',show (r / a3 t) * t = t * r / a3 t by ring]
  exact add_comm _ _
private theorem nM (hU:ai U)
    (z:sphere (0:aq (U i)) 1) :
    ⟪U i,c3 (U i) t z⟫_ℝ = t:=by
  unfold c3
  simp [Jp,Jk,Jl,hU i,
    cU.mp (z:aq (U i)).property]
theorem o5 (hU:ai U) (ht : |t| < 1)
    (z:sphere (0:aq (U i)) 1) {r:ℝ} (hr:0 < r) :
    let y:=r • (z:aq (U i))
    (y,aG U i t v 0 y) ∈ a7 U i t ↔
      r < a3 t ∧ c3 (U i) t z ∈ facet U t i:=by
  dsimp only
  let y:=r • (z:aq (U i))
  let p:=aW (U i) y (aG U i t v 0 y)
  let l:=c3 (U i) t z
  let R:=a3 t
  have hR:0 < R:=ej ht
  have bE:0 < r/R:=div_pos hr hR
  have hp:p = (r/R) • l:=kN ht z hr.le
  have Ik:‖p‖ = r/R:=by
    change ‖aW (U i) y (aG U i t v 0 y)‖ = _
    rw [gn (hU i)]
    unfold y aG cu
    rw [show aF t (‖v‖^2) 0 = t by simp [aF],
      zero_mul,hZ ht (Jw _),mA z hr.le]
    rfl
  change (‖p‖ < 1 ∧ ∀ j,j ≠ i -> ⟪U j,p⟫_ℝ <= t * ‖p‖) ↔ r < R ∧ l ∈ facet U t i
  have cb (j:Fin n):(⟪U j,p⟫_ℝ <= t * (r/R)) ↔ ⟪U j,l⟫_ℝ <= t:=by
    rw [hp,Jk,JU t,
      mul_le_mul_iff_right₀ bE]
  have lG:⟪U i,l⟫_ℝ = t:=nM hU z
  rw [dv,bb,Ik,div_lt_one hR]
  apply JZ
  intro _
  constructor
  · intro h
    exact ⟨fun j => by
      by_cases hj:j = i
      · simpa [hj,lG]
      · exact (cb j).mp (h j hj),lG⟩
  · intro h j hj
    exact (cb j).mpr (h.1 j)
theorem jy (hd:3 <= d)
    (hU:ai U) (ht : |t| < 1) (i:Fin n) (v:E d) :
    ((d:ℝ) * ∫ y in ball (0:aq (U i)) 1,
      ch U i t (aG U i t v 0 y) y *
        (-⟪v,(y:E d)⟫_ℝ / (1 - t ^ 2))) =
      dW U t i v:=by
  let X:=aq (U i)
  let R:=a3 t
  let A:Set (sphere (0:X) 1):=c3 (U i) t ⁻¹' facet U t i
  let W (y:X):ℝ :=
    ch U i t (aG U i t v 0 y) y * (-⟪v,(y:E d)⟫_ℝ / (1 - t ^ 2))
  let m:=Module.finrank ℝ X - 1
  let σ:Measure (sphere (0:X) 1):=(volume:Measure X).toSphere
  let Q:sphere (0:X) 1 -> ℝ:=A.indicator fun z => ⟪v,((z:X):E d)⟫_ℝ
  have hR:0 < R:=ej ht
  have Ev:R ^ 2 = 1 - t ^ 2:=p_ ht
  have Jd:Module.finrank ℝ X = d - 1:=iJ (hU i)
  have hm:m = d-2:=by dsimp [m]; omega
  have mr:m + 2 = d:=by omega
  have AH:0 < Module.finrank ℝ X:=by omega
  letI:Nontrivial X:=Module.finrank_pos_iff.mp AH
  let I:=Iio (⟨R,hR⟩:Ioi (0:ℝ))
  let g:Ioi (0:ℝ) -> ℝ:=I.indicator (fun r => (r:ℝ))
  have hA:MeasurableSet A:=by
    let L:=c3 (U i) t
    have hL:Continuous L:=by
      apply Jm.add
      fun_prop
    have iU:A = (⋂ j,{z | ⟪U j,L z⟫_ℝ <= t}) ∩ {z | ⟪U i,L z⟫_ℝ = t}:=by
      ext z
      simp [A,L,dv,bb]
    rw [iU]
    exact (MeasurableSet.iInter fun j =>
      (JG (Jm.inner hL) Jm).measurableSet).inter
      (JX (Jm.inner hL) Jm).measurableSet
  have Ci:(∫ y in ball (0:X) 1,W y) = ∫ y:X,W y:=by
    rw [<- integral_indicator K1]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      by_cases hy:y ∈ ball (0:X) 1
      · simp [hy]
      · have hn:(y,aG U i t v 0 y) ∉ a7 U i t :=
          fun hm => hy (dS hU i t hm).1
        simp [hy,W,ch,hn]
  have AI:(∫ y:X,W y) =
      ∫ p:sphere (0:X) 1 × Ioi (0:ℝ),W ((p.2:ℝ) • (p.1:X))
        ∂(σ.prod (Measure.volumeIoiPow m)):=by
    let e:=homeomorphUnitSphereProd X
    have he:=(volume:Measure X).measurePreserving_homeomorphUnitSphereProd
    let H:sphere (0:X) 1 × Ioi (0:ℝ) -> ℝ:=fun p => W ((e.symm p).1)
    have hh:=he.integral_comp (Homeomorph.measurableEmbedding e) H
    rw [<- restrict_compl_singleton (μ:=(volume:Measure X)) 0,
      <- integral_subtype_comap (measurableSet_singleton (0:X)).compl W]
    change (∫ y:({(0:X)}ᶜ:Set X),W y.1 ∂((volume:Measure X).comap Subtype.val)) =
      ∫ p,H p ∂(σ.prod (Measure.volumeIoiPow m))
    change (∫ y:({(0:X)}ᶜ:Set X),H (e y) ∂((volume:Measure X).comap Subtype.val)) = _ at hh
    simpa only [H,Homeomorph.symm_apply_apply] using hh
  have hMul :
      (fun p:sphere (0:X) 1 × Ioi (0:ℝ) => W ((p.2:ℝ) • (p.1:X))) =
        (fun p => (-1/R^2) * (Q p.1 * g p.2)):=by
    funext p
    let y:X:=(p.2:ℝ) • (p.1:X)
    have hp:=o5 (U:=U) (i:=i) (v:=v) hU ht p.1 p.2.property
    change (y,aG U i t v 0 y) ∈ a7 U i t ↔
      (p.2:ℝ) < R ∧ p.1 ∈ A at hp
    have hB:⟪v,(y:E d)⟫_ℝ = (p.2:ℝ) * ⟪v,((p.1:X):E d)⟫_ℝ:=by
      change ⟪v,(p.2:ℝ) • ((p.1:X):E d)⟫_ℝ = _
      rw [Jk]
    change W y = (-1/R^2) * (Q p.1 * g p.2)
    unfold W ch Q g
    rw [hB,<- Ev]
    change (a7 U i t).indicator (fun _ => (1:ℝ))
      (y,aG U i t v 0 y) *
      (-((p.2:ℝ) * ⟪v,((p.1:X):E d)⟫_ℝ) / R^2) =
        (-1/R^2) * (A.indicator (fun z => ⟪v,((z:X):E d)⟫_ℝ) p.1 *
          I.indicator (fun r => (r:ℝ)) p.2)
    by_cases u1:p.1 ∈ A <;> by_cases jf:(p.2:ℝ) < R
    · have dB:=hp.mpr ⟨jf,u1⟩
      have hI:p.2 ∈ I:=jf
      simp [dB,u1,hI]
      ring
    · have dB:(y,aG U i t v 0 y) ∉ a7 U i t:=fun h =>
        jf (hp.mp h).1
      have hI:p.2 ∉ I:=jf
      simp [dB,hI]
    · have dB:(y,aG U i t v 0 y) ∉ a7 U i t:=fun h =>
        u1 (hp.mp h).2
      simp [dB,u1]
    · have dB:(y,aG U i t v 0 y) ∉ a7 U i t:=fun h =>
        u1 (hp.mp h).2
      simp [dB,u1]
  have hg:(∫ r,g r ∂(Measure.volumeIoiPow m)) = R^(m+2) / (m+2:ℝ):=by
    dsimp only [g]
    rw [integral_indicator KF]
    exact mP m hR
  change (d:ℝ) * (∫ y in ball (0:X) 1,W y) = _
  rw [Ci,AI,hMul,integral_const_mul,integral_prod_mul,hg]
  unfold dW
  change (d:ℝ) * ((-1/R^2) *
      ((∫ z,Q z ∂σ) * (R^(m+2) / ((m:ℝ)+2)))) =
    -(R^(d-2) * ∫ z in A,⟪v,((z:X):E d)⟫_ℝ ∂σ)
  dsimp only [Q]
  have Az:(d:ℝ) = (m:ℝ) + 2:=by exact_mod_cast mr.symm
  rw [integral_indicator hA,<- hm,Az,pow_add]
  have Cj:0 < (m:ℝ) + 2:=by positivity
  field_simp [hR.ne',Cj.ne']
end Sphere
end
end ag
namespace ag
noncomputable section
open scoped InnerProductSpace
variable {n d:ℕ} {U:Fin n -> E d} {t:ℝ}
theorem qc (hd:3 <= d) (hU:ai U)
    (hinj:Function.Injective U) (ht:0 < t) (gf : |t| < 1) :
    ld U t:=by
  intro i v hv
  rw [<- jy hd hU gf i v]
  exact jx hd hU hinj ht gf i v hv
end
end ag
namespace ag
noncomputable section
open Set Metric MeasureTheory
open scoped InnerProductSpace BigOperators
variable {n d:ℕ} {U:Fin n -> E d} {t:ℝ}
theorem qO (hd:3 <= d) (hU:ai U)
    (hinj:Function.Injective U) (ht:0 < t) (gf : |t| < 1) :
    mw U t:=by
  classical
  intro i v hv
  let T:=aq (U i)
  let I:={j:Fin n // j ≠ i}
  let R:=a3 t
  let a (j:I):T:=bO U hU i j
  let b (j:I):=aV U t i j
  let w:T:=⟨v,cU.mpr hv⟩
  have cS:Module.finrank ℝ T = d - 1:=iJ (hU i)
  have hm:2 <= Module.finrank ℝ T:=by omega
  have Ck:Module.finrank ℝ T - 1 = d-2:=by omega
  have hR:0 < R:=ej gf
  have hb (j:I):0 < b j:=fS hU hinj ht j.property.symm
  have e7 (j k:I) (sw:j ≠ k):b k • a j ≠ b j • a k :=
    ob hU hinj ht j.property.symm k.property.symm
      (fun h => sw (Subtype.ext h))
  have Cl:cA R a b w none =
      c3 (U i) t ⁻¹' facet U t i:=by
    ext z
    rw [mb hR a b w hb]
    change (∀ j:I,⟪a j,R • (z:T)⟫_ℝ <= b j) ↔
      cm U t i (R • (z:T)) ∈ facet U t i
    rw [ek hU i]
    exact ⟨fun h j hj => h ⟨j,hj⟩,fun h j => h j j.property⟩
  have AJ (j:I):dy R a b j = g_ U hU t i j:=by
    ext y
    change (‖y‖ < R ∧ ⟪a j,y⟫_ℝ = b j ∧ ∀ k:I,⟪a k,y⟫_ℝ <= b k) ↔
      (‖y‖ < R ∧ ⟪a j,y⟫_ℝ = b j ∧
        ∀ k:Fin n,k ≠ i -> ⟪bO U hU i k,y⟫_ℝ <= aV U t i k)
    exact JZ fun _ => JZ fun _ =>
      ⟨fun h k hk => h ⟨k,hk⟩,fun h k => h k k.property⟩
  have kQ:=qA hm hR a b w hb e7
  rw [Cl,Ck] at kQ
  change dW U t i v = _ at kQ
  let g (j:Fin n):=ak d U t i j * ⟪v,U j⟫_ℝ
  change dW U t i v = ∑ j,g j
  rw [kQ]
  calc
    _ = ∑ j:I,g j:=by
      apply Finset.sum_congr rfl
      intro j _
      have hi:⟪a j,w⟫_ℝ = ⟪v,U j⟫_ℝ:=(dY hU i j w).trans
        (Jq v (U j))
      have hn:‖a j‖ = Real.sqrt (1 - ⟪U i,U j⟫_ℝ ^ 2):=qw hU i j
      rw [AJ,hi,hn,<- jc hU gf i j]
      dsimp [g]
      rw [ak,if_neg j.property.symm,ax]
      by_cases he:⟪U i,U j⟫_ℝ = -1
      · simp [he]
      · rw [if_neg he]
        ring
    _ = ∑ j ∈ Finset.univ.erase i,g j:=by
      symm
      apply Finset.sum_subtype
      intro j
      simp
    _ = ∑ j,g j:=by
      have hi:g i = 0:=by
        dsimp [g]
        rw [Jq (U i) v,hv,mul_zero]
      have h:=Finset.sum_erase_add Finset.univ g (Finset.mem_univ i)
      simpa [hi] using h
theorem pM (hd:3 <= d) (hU:ai U)
    (hinj:Function.Injective U) (ht:0 < t) (gf:t < 1) :
    du U t ((aS d univ).toReal) (ak d U t):=by
  have AK : |t| < 1:=by simpa [JL ht] using gf
  exact fx
    (qc hd hU hinj ht AK) (qO hd hU hinj ht AK)
end
end ag
namespace ag
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
variable {X ι:Type*} [MeasurableSpace X] [DecidableEq ι]
theorem i1 (μ:Measure X)
    (A:Finset ι -> ℝ -> Set X) (S:Finset ι) (c:ι -> ℝ)
    (gQ:∀ θ,A ∅ θ = A ∅ 0)
    (pb:∀ P θ,MeasurableSet (A P θ))
    (lQ:∀ P,P ⊆ S -> ∀ k ∈ S,k ∉ P ->
      (∀ᶠ θ in 𝓝 (0:ℝ),a9 μ (A P θ) (A (insert k P) θ)) ∧
      HasDerivAt (fun θ => ay μ (A P θ) (A (insert k P) θ)) (c k) 0) :
    HasDerivAt (fun θ => ay μ (A ∅ 0) (A S θ)) (∑ k ∈ S,c k) 0:=by
  have kR:∀ P ⊆ S,
      (∀ᶠ θ in 𝓝 (0:ℝ),a9 μ (A ∅ 0) (A P θ)) ∧
      HasDerivAt (fun θ => ay μ (A ∅ 0) (A P θ)) (∑ k ∈ P,c k) 0:=by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      intro _
      constructor
      · exact Eventually.of_forall fun θ => by
          simpa only [gQ θ] using a9.refl μ (A ∅ 0)
      · rw [Finset.sum_empty]
        apply (Lg (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
        exact Eventually.of_forall fun θ => by simp [ay,gQ]
    | @insert k P hk ih =>
      intro xp
      have hP:P ⊆ S:=(Finset.subset_insert _ _).trans xp
      have AL:k ∈ S:=xp (Finset.mem_insert_self _ _)
      obtain ⟨xR,Il⟩:=ih hP
      obtain ⟨xS,zL⟩:=lQ P hP k AL hk
      constructor
      · filter_upwards [xR,xS] with θ h₁ h₂
        exact h₁.trans h₂
      · rw [Finset.sum_insert hk,add_comm]
        apply (Il.add zL).congr_of_eventuallyEq
        filter_upwards [xR,xS] with θ h₁ h₂
        exact lV μ (pb ∅ 0) (pb P θ) (pb (insert k P) θ) h₁ h₂
  exact (kR S Finset.Subset.rfl).2
end
end ag
namespace ag
noncomputable section
open Set Metric MeasureTheory
open scoped InnerProductSpace ENNReal Topology
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
def cV (u v:V) (t:ℝ):V:=(t/(1+⟪u,v⟫_ℝ)) • (u+v)
def b_ (u v:V):V :=
  (Real.sqrt (1-⟪u,v⟫_ℝ^2))⁻¹ • (⟪u,v⟫_ℝ • u - v)
abbrev dz (u v:V):ℝ:=Real.sqrt (1-⟪u,v⟫_ℝ^2)
theorem i2 {u v:V} (bH : -1 < ⟪u,v⟫_ℝ) (bI:⟪u,v⟫_ℝ < 1) :
    0 < dz u v:=by
  apply Real.sqrt_pos.mpr
  nlinarith [mul_pos (by linarith:0 < 1+⟪u,v⟫_ℝ) (by linarith:0 < 1-⟪u,v⟫_ℝ)]
private theorem lg {u:V} (hu:‖u‖=1):⟪u,u⟫_ℝ=1:=by
  simp [Jl,hu]
theorem mQ {u v:V} (hu:‖u‖=1) (hv:‖v‖=1)
    (bH : -1 < ⟪u,v⟫_ℝ) (t:ℝ) :
    ⟪u,cV u v t⟫_ℝ=t ∧ ⟪v,cV u v t⟫_ℝ=t:=by
  have h:1+⟪u,v⟫_ℝ ≠ 0:=by linarith
  constructor
  · rw [cV,Jk,Jp,lg hu,JF _ h]
  · rw [cV,Jk,Jp,lg hv,Jq u v,
      add_comm ⟪u,v⟫_ℝ 1,JF _ h]
theorem qd {u v:V} (hu:‖u‖=1) (hv:‖v‖=1)
    (bH : -1 < ⟪u,v⟫_ℝ) (bI:⟪u,v⟫_ℝ < 1) :
    ⟪u,b_ u v⟫_ℝ=0 ∧ ⟪v,b_ u v⟫_ℝ= -(dz u v):=by
  have hp:=i2 bH bI
  have k2:dz u v ^ 2 = 1-⟪u,v⟫_ℝ^2:=Real.sq_sqrt (Real.sqrt_pos.mp hp).le
  constructor
  · simp [b_,Jk,Js,lg hu,hu]
  · rw [b_,Jk,Js,Jk,lg hv,
      Jq u v]
    change (dz u v)⁻¹ * (⟪u,v⟫_ℝ *⟪u,v⟫_ℝ-1) = _
    have he:(⟪u,v⟫_ℝ *⟪u,v⟫_ℝ-1) = -(dz u v)^2:=by linarith [k2,pow_two ⟪u,v⟫_ℝ]
    rw [he]
    calc
      _ = -((dz u v)⁻¹ * dz u v) * dz u v:=by ring
      _ = -(dz u v):=by simp [hp.ne']
theorem tg {u v:V} (hu:‖u‖=1) (hv:‖v‖=1)
    (bH : -1 < ⟪u,v⟫_ℝ) (bI:⟪u,v⟫_ℝ < 1):‖b_ u v‖ = 1:=by
  have hp:=i2 bH bI
  let c:=⟪u,v⟫_ℝ
  have bm:‖c • u - v‖ = dz u v:=by
    rw [La,JC,Js,Js]
    simp only [Jo,Jk,lg hu,lg hv,
      mul_one,Jq u v]
    congr 1
    dsimp [c]
    ring
  rw [b_,Jy,Real.norm_eq_abs,JL (inv_pos.mpr hp),bm,
    JA hp.ne']
theorem q9 {u v:V}
    (bH : -1 < ⟪u,v⟫_ℝ) (bI:⟪u,v⟫_ℝ < 1) (x:V) :
    x ∈ ah u v ↔ ⟪u,x⟫_ℝ=0 ∧ ⟪b_ u v,x⟫_ℝ=0:=by
  rw [aH]
  constructor
  · rintro ⟨hu,hv⟩
    exact ⟨hu,by simp [b_,Jo,JC,hu,hv]⟩
  · rintro ⟨hu,xT⟩
    refine ⟨hu,?_⟩
    simp only [b_,Jo,JC,hu,
      mul_zero,zero_sub,mul_eq_zero,inv_eq_zero,neg_eq_zero] at xT
    exact xT.resolve_left (i2 bH bI).ne'
section wS
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem kO {u v:V} {t:ℝ}
    (hu:‖u‖=1) (hv:‖v‖=1) (bH : -1 < ⟪u,v⟫_ℝ) (bI:⟪u,v⟫_ℝ < 1)
    (p:ah u v × ℝ) :
    ⟪u,aX (ah u v) (b_ u v) (cV u v t) p⟫_ℝ = t ∧
    t - ⟪v,aX (ah u v) (b_ u v) (cV u v t) p⟫_ℝ =
      dz u v * p.2:=by
  obtain ⟨Im,Io⟩:=aH.mp p.1.property
  obtain ⟨xm,uU⟩:=qd hu hv bH bI
  obtain ⟨Ip,Iq⟩:=mQ hu hv bH t
  simp only [aX,Jp,Jk,Im,Io,xm,uU,
    Ip,Iq,mul_zero,Kk,add_zero]
  constructor
  · trivial
  · ring
theorem mf {u v:V} {t:ℝ}
    (hu:‖u‖=1) (hv:‖v‖=1) (bH : -1 < ⟪u,v⟫_ℝ) (bI:⟪u,v⟫_ℝ < 1) :
    Measure.map (aX (ah u v) (b_ u v) (cV u v t))
      ((volume:Measure (ah u v)).prod (volume:Measure ℝ)) =
    (al (Module.finrank ℝ V - 1):Measure V).restrict {x | ⟪u,x⟫_ℝ=t}:=by
  rw [iX (u:=u) (by intro h; simp [h] at hu)
    (tg hu hv bH bI) (qd hu hv bH bI).1 _
    (ah u v) (q9 bH bI),(mQ hu hv bH t).1]
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem mg (u v:V) (t:ℝ) (p:ah u v × ℝ) :
    ‖p.1‖ <= ‖aX (ah u v) (b_ u v) (cV u v t) p‖:=by
  obtain ⟨hu,hv⟩:=aH.mp p.1.property
  let y:V:=p.1
  let z:V:=p.2 • b_ u v + cV u v t
  have mV:⟪z,y⟫_ℝ=0:=by
    simp [z,y,b_,cV,Jo,JC,J4,hu,hv]
  have heq:aX (ah u v) (b_ u v) (cV u v t) p = y + z:=by
    simp [aX,y,z,add_assoc]
  rw [heq]
  change ‖y‖ <= ‖y+z‖
  have bm:=JI y z
  rw [Jq z y,mV] at bm
  apply (sq_le_sq₀ (Jw y) (Jw (y+z))).mp
  nlinarith only [bm,Ko ‖z‖]
theorem h4 {u v w:V} {t:ℝ}
    (hu:‖u‖=1) (hv:‖v‖=1) (hw:‖w‖=1) (ht:0<t)
    (Ir:w≠u) (AN:w≠v) (bH : -1 < ⟪u,v⟫_ℝ) (bI:⟪u,v⟫_ℝ < 1) :
    (volume:Measure (ah u v))
      {y | ⟪w,aX (ah u v) (b_ u v) (cV u v t) (y,0)⟫_ℝ = t} = 0:=by
  let T:=ah u v
  let b:=cV u v t
  let A:Set T:={y | ⟪w,(y:V)+b⟫_ℝ = t}
  have h:{y:T | ⟪w,aX T (b_ u v) b (y,0)⟫_ℝ = t} = A:=by
    ext y
    simp [A,aX]
  change volume {y:T | ⟪w,aX T (b_ u v) b (y,0)⟫_ℝ = t} = 0
  rw [h]
  by_cases hA:A.Nonempty
  · obtain ⟨y,hy⟩:=hA
    obtain ⟨Iu,Iv⟩:=mQ hu hv bH t
    obtain ⟨AO,vo⟩:=aH.mp y.property
    have Iw:⟪u,(y:V)+b⟫_ℝ=t:=by rw [Jp,AO,Kk,Iu]
    have Ix:⟪v,(y:V)+b⟫_ℝ=t:=by rw [Jp,vo,Kk,Iv]
    obtain ⟨z,hz⟩:=dI ht hu hv hw Ir AN bI
      Iw Ix (show ⟪w,(y:V)+b⟫_ℝ=t from hy)
    let L:T →ₗ[ℝ] ℝ:=(innerSL ℝ w).toLinearMap.comp T.subtype
    have hL (p:T):L p = ⟪w,(p:V)⟫_ℝ:=rfl
    have hs:Function.Surjective L:=by
      intro a
      exact ⟨(a/L z) • z,by simp [JF _ (show L z ≠ 0 from hz)]⟩
    obtain ⟨c,_,hc⟩:=L.exists_map_addHaar_eq_smul_addHaar volume volume hs
    have i6:L ⁻¹' {t - ⟪w,b⟫_ℝ} = A:=by
      ext p
      simp only [A,mem_preimage,mem_singleton_iff,mem_setOf_eq,hL,Jp]
      exact eq_sub_iff_add_eq
    rw [<- i6,<- Measure.map_apply L.continuous_of_finiteDimensional.measurable
      (measurableSet_singleton _),hc,Measure.smul_apply,measure_singleton,Lz]
  · rw [Set.not_nonempty_iff_eq_empty.mp hA,measure_empty]
theorem je {u v:V} {t:ℝ}
    (hu:‖u‖=1) (hv:‖v‖=1) (bH : -1 < ⟪u,v⟫_ℝ) (bI:⟪u,v⟫_ℝ < 1)
    (hd:3 <= Module.finrank ℝ V) :
    (volume:Measure (ah u v))
      {y | ‖aX (ah u v) (b_ u v) (cV u v t) (y,0)‖ = 1} = 0:=by
  let T:=ah u v
  let b:=cV u v t
  haveI:Nontrivial T:=Module.nontrivial_of_finrank_pos (R:=ℝ) (by
    change 0 < Module.finrank ℝ (ah u v)
    rw [bn hu hv bH bI]
    omega)
  let r:=Real.sqrt (1 - ‖b‖ ^ 2)
  apply measure_mono_null (t:=sphere (0:T) r) _ (Measure.addHaar_sphere volume 0 r)
  intro y hy
  have iU:aX T (b_ u v) b (y,0) = (y:V)+b:=by simp [aX]
  have hb:‖(y:V)+b‖ = 1:=by
    rw [<- iU]
    exact hy
  obtain ⟨AO,vo⟩:=aH.mp y.property
  have mV:⟪(y:V),b⟫_ℝ=0:=by
    have h₁:⟪(y:V),u⟫_ℝ=0:=by simpa [Jq (y:V) u] using AO
    have h₂:⟪(y:V),v⟫_ℝ=0:=by simpa [Jq (y:V) v] using vo
    simp [b,cV,Jk,Jp,h₁,h₂]
  have hs:=JI (y:V) b
  rw [hb,mV] at hs
  have nQ:1 - ‖b‖ ^ 2 = ‖(y:V)‖^2:=by linarith
  apply Metric.mem_sphere.mpr
  change dist y 0 = r
  rw [Kj]
  change ‖(y:V)‖ = r
  rw [show r = Real.sqrt (1 - ‖b‖^2) from rfl,nQ,Real.sqrt_sq_eq_abs,JW (Jw _)]
end wS
section rU
variable {n d:ℕ}
theorem f_
    {U:Fin n -> E d} {t:ℝ} {i j k:Fin n}
    (a6:ai U) (bH : -1 < ⟪U i,U k⟫_ℝ) (bI:⟪U i,U k⟫_ℝ < 1) :
    let T:=ah (U i) (U k)
    let e:=b_ (U i) (U k)
    let p:=cV (U i) (U k) t
    let φ:=aX T e p
    let s:=fun x => aj U t j (φ (x,0))
    let b:=-⟪U j,e⟫_ℝ
    (a1 (volume:Measure T) s b).map φ = aE U t i j:=by
  dsimp only
  let T:=ah (U i) (U k)
  let e:=b_ (U i) (U k)
  let p:=cV (U i) (U k) t
  let φ:=aX T e p
  let s:=fun x => aj U t j (φ (x,0))
  let b:=-⟪U j,e⟫_ℝ
  let μ:=(volume:Measure T).prod (volume:Measure ℝ)
  let P:={x:E d | ⟪U i,x⟫_ℝ=t}
  let S:={x:E d | 0 < aj U t j x}
  let ν:=(al (d-1):Measure (E d)).restrict P
  let g:=fun x:E d => ENNReal.ofReal ((aj U t j x)⁻¹)
  let ρ:=S.indicator g
  have hP:μ.map φ = ν:=by
    dsimp only [μ,φ,ν,T,e,p,P]
    simpa only [KG] using
      (mf (t:=t) (a6 i) (a6 k) bH bI)
  have hS:MeasurableSet S:=by
    unfold S aj
    exact (J3 Jm ((Jm.sub
      ((innerSL ℝ (U j)).continuous)))).measurableSet
  have hg:Measurable g:=by unfold g aj; fun_prop
  have hρ:=hg.indicator hS
  have Iy:aE U t i j = ν.withDensity ρ:=by
    change (((al (d-1):Measure (E d)).restrict
      (aZ U t i j)).withDensity g) = ν.withDensity ρ
    rw [show aZ U t i j = S ∩ P from by
      ext x
      change (t-⟪U i,x⟫_ℝ=0 ∧ 0 < aj U t j x) ↔
        (0 < aj U t j x ∧ ⟪U i,x⟫_ℝ=t)
      rw [K8]
      exact and_comm.trans (JZ fun _ => eq_comm),
      <- Measure.restrict_restrict hS]
    exact (withDensity_indicator hS g).symm
  have dG (q:T × ℝ):aj U t j (φ q) = s q.1 + b*q.2:=by
    simp only [aj,s,b,φ,aX,Jp,
      Jk,zero_smul,add_zero]
    ring
  have Cm:(fun q:T × ℝ => ENNReal.ofReal
      (if 0 < s q.1 + b*q.2 then (s q.1 + b*q.2)⁻¹ else 0)) = ρ ∘ φ:=by
    funext q
    simp only [Function.comp_apply,ρ,S,g,indicator_apply,mem_setOf_eq,dG]
    split_ifs <;> simp
  have hφ:Measurable φ:=(cY T e p).measurable
  change (a1 (volume:Measure T) s b).map φ = _
  rw [a1,Cm,Iy,<- hP]
  ext D hD
  rw [Measure.map_apply hφ hD,withDensity_apply _ (hφ hD),withDensity_apply _ hD]
  exact (setLIntegral_map hD hρ hφ).symm
end rU
end
end ag
namespace ag
noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal
variable {n d:ℕ}
theorem l3
    {U:Fin n -> E d} {t:ℝ} {i j k:Fin n} (a:E d)
    (hd:3 <= d) (a6:ai U) (hinj:Function.Injective U)
    (ht:0 < t) (jg:j ≠ i) (sw:j ≠ k)
    (bH : -1 < ⟪U i,U k⟫_ℝ) (bI:⟪U i,U k⟫_ℝ < 1) :
    let T:=ah (U i) (U k)
    let φ:=aX T a (cw (U i) (U k) t)
    let s:=fun x => aj U t j (φ (x,0))
    let C₀:Set (T × ℝ):={p | ‖φ p‖ <= 1 ∧ ∀ l,l ≠ i -> l ≠ j -> l ≠ k ->
      0 <= aj U t l (φ p)}
    let μ₀:=(volume:Measure T).restrict (closedBall 0 1 ∩ {x | 0 < s x})
    (∫ x:T,C₀.indicator (fun _ => (1:ℝ)) (x,0) ∂μ₀) =
      (al (V:=E d) (d-2)).real (di U t i k ∩ ball 0 1):=by
  classical
  dsimp only
  let T:=ah (U i) (U k)
  let b:=cw (U i) (U k) t
  let φ:=aX T a b
  let e:T -> E d:=fun x => φ (x,0)
  let s:=fun x => aj U t j (e x)
  let C₀:Set (T × ℝ):={p | ‖φ p‖ <= 1 ∧ ∀ l,l ≠ i -> l ≠ j -> l ≠ k ->
      0 <= aj U t l (φ p)}
  let S:Set T:=closedBall 0 1 ∩ {x | 0 < s x}
  let μ:Measure T:=volume
  let μ₀:=μ.restrict S
  let D:Set T:={x | (x,(0:ℝ)) ∈ C₀}
  let A:=di U t i k ∩ ball 0 1
  change (∫ x:T,C₀.indicator (fun _ => (1:ℝ)) (x,0) ∂μ₀) =
    (al (V:=E d) (d-2)).real A
  have he (x:T):e x = (x:E d) + b:=by simp [e,φ,aX]
  have vg:Isometry e:=Isometry.of_dist_eq (by
    intro x y
    rw [he,he,KV]
    rfl)
  have Ew (x:T):⟪U i,e x⟫_ℝ = t ∧ ⟪U k,e x⟫_ℝ = t:=by
    obtain ⟨k4,Iz⟩:=aH.mp x.property
    obtain ⟨sX,vw⟩:=eE (t:=t) (a6 i) (a6 k) bH
    rw [he,Jp,Jp,k4,Iz,Kk,Kk,sX,vw]
    exact ⟨rfl,rfl⟩
  have ga:e '' (e ⁻¹' A) = A:=by
    refine Kh (image_preimage_subset _ _) ?_
    intro y hy
    obtain ⟨_,vR,IA⟩:=bD.mp hy.1
    obtain ⟨sX,vw⟩:=eE (t:=t) (a6 i) (a6 k) bH
    have IB:y - b ∈ T:=by
      change y - b ∈ ah (U i) (U k)
      have IE:⟪U i,b⟫_ℝ = t:=sX
      have IG:⟪U k,b⟫_ℝ = t:=vw
      simp only [aH,Js,vR,IA,IE,IG,Ks,and_self]
    let z:T:=⟨y-b,IB⟩
    have hz:e z = y:=by rw [he]; exact JO _ _
    exact ⟨z,by change e z ∈ A; rwa [hz],hz⟩
  have hD:MeasurableSet D:=by
    let I:={l:Fin n // l ≠ i ∧ l ≠ j ∧ l ≠ k}
    have iU:D = {x | ‖e x‖ <= 1} ∩ ⋂ l:I,{x | 0 <= aj U t l (e x)}:=by
      ext x
      simp only [D,C₀,mem_setOf_eq,mem_inter_iff,mem_iInter]
      exact JZ fun _ =>
        ⟨fun h l => h l l.2.1 l.2.2.1 l.2.2.2,fun h l qD rC v3 => h ⟨l,qD,rC,v3⟩⟩
    rw [iU]
    apply MeasurableSet.inter (JG vg.continuous.norm Jm).measurableSet
    apply MeasurableSet.iInter
    intro l
    exact (JG Jm
      (Jm.sub (Jm.inner vg.continuous))).measurableSet
  have Ex:(D ∩ S:Set T) =ᵐ[μ] (e ⁻¹' A):=by
    filter_upwards [fR a6 hinj hd ht bH bI μ] with x hx
    have bm:‖e x‖ ≠ 1:=by simpa [he,b] using hx.1
    have hnot:⟪U j,e x⟫_ℝ ≠ t:=by simpa [he,b] using hx.2 j jg sw
    obtain ⟨hi,hk⟩:=Ew x
    change (x ∈ D ∩ S) = (e x ∈ A)
    apply propext
    constructor
    · rintro ⟨IJ,yj⟩
      have AQ:‖e x‖ <= 1 ∧ ∀ l,l ≠ i -> l ≠ j -> l ≠ k ->
          0 <= aj U t l (e x):=IJ
      refine ⟨bD.mpr ⟨bb.mpr ?_,hi,hk⟩,
        Lr.mpr (JQ AQ.1 bm)⟩
      intro l
      by_cases qD:l=i
      · subst l; exact hi.le
      by_cases rC:l=j
      · subst l; exact Lo (sub_pos.mp yj.2)
      by_cases v3:l=k
      · subst l; exact hk.le
      exact sub_nonneg.mp (AQ.2 l qD rC v3)
    · intro h
      have hP:=bb.mp (bD.mp h.1).1
      have cK:=Lr.mp h.2
      have hJ:0 < s x:=sub_pos.mpr (JQ (hP j) hnot)
      refine ⟨⟨cK.le,fun l _ _ _ => sub_nonneg.mpr (hP l)⟩,⟨?_,hJ⟩⟩
      have mV:⟪(x:E d),b⟫_ℝ = 0:=jI x.property
      have k2:=JI (x:E d) b
      rw [<- he,mV] at k2
      apply mem_closedBall_zero_iff.mpr
      change ‖(x:E d)‖ <= 1
      have hle:‖(x:E d)‖ <= ‖e x‖:=by
        apply (sq_le_sq₀ (Jw _) (Jw _)).mp
        nlinarith only [k2,Ko ‖b‖]
      exact hle.trans cK.le
  have cS:Module.finrank ℝ T = d - 2:=by
    simpa [Jt] using bn (a6 i) (a6 k) bH bI
  have IL:(fun x:T => C₀.indicator (fun _ => (1:ℝ)) (x,0)) =
      D.indicator (fun _ => (1:ℝ)):=by
    funext x
    rfl
  rw [IL,integral_indicator hD,setIntegral_const,Ju,mul_one,
    measureReal_def,show μ₀ D = μ (D ∩ S) from Measure.restrict_apply hD,
    measure_congr Ex]
  conv_rhs => rw [measureReal_def,<- ga,bT vg cS]
theorem pN
    {U:Fin n -> E d} {t:ℝ} {i j k:Fin n}
    (hd:3 <= d) (a6:ai U) (hinj:Function.Injective U)
    (ht:0 < t) (jg:j ≠ i) (sw:j ≠ k)
    (bH : -1 < ⟪U i,U k⟫_ℝ) (bI:⟪U i,U k⟫_ℝ < 1) :
    let T:=ah (U i) (U k)
    let φ:=aX T (b_ (U i) (U k)) (cV (U i) (U k) t)
    let s:=fun x => aj U t j (φ (x,0))
    let C₀:Set (T × ℝ):={p | ‖φ p‖ <= 1 ∧ ∀ l,l ≠ i -> l ≠ j -> l ≠ k ->
      0 <= aj U t l (φ p)}
    let μ₀:=(volume:Measure T).restrict (closedBall 0 1 ∩ {x | 0 < s x})
    (∫ x:T,C₀.indicator (fun _ => (1:ℝ)) (x,0) ∂μ₀) =
      (al (V:=E d) (d-2)).real (di U t i k ∩ ball 0 1) :=
  l3 (b_ (U i) (U k)) hd a6 hinj ht jg sw bH bI
theorem k0
    {U:Fin n -> E d} {t:ℝ} {i j k:Fin n}
    (hd:3 <= d) (a6:ai U) (hinj:Function.Injective U)
    (ht:0 < t) (jg:j ≠ i) (sw:j ≠ k)
    (bH : -1 < ⟪U i,U k⟫_ℝ) (bI:⟪U i,U k⟫_ℝ < 1) :
    let T:=ah (U i) (U k)
    let φ:=aX T (b_ (U i) (U k)) (cV (U i) (U k) t)
    let s:=fun x => aj U t j (φ (x,0))
    let C₀:Set (T × ℝ):={p | ‖φ p‖ <= 1 ∧ ∀ l,l ≠ i -> l ≠ j -> l ≠ k ->
      0 <= aj U t l (φ p)}
    let μ₀:=(volume:Measure T).restrict (closedBall 0 1 ∩ {x | 0 < s x})
    (∫ x:T,C₀.indicator (fun _ => (1:ℝ)) (x,0) ∂μ₀) /
      dz (U i) (U k) = ax d U t i k:=by
  dsimp only
  rw [pN hd a6 hinj ht jg sw bH bI,
    ax,if_neg hI,measureReal_def]
  where hI:⟪U i,U k⟫_ℝ ≠ -1:=bH.ne'
end
end ag
namespace ag
noncomputable section
open Filter Set MeasureTheory Metric
open scoped ENNReal Topology InnerProductSpace BigOperators
variable {n d:ℕ}
def aR (U:Fin n -> E d) (t:ℝ) (i j:Fin n)
    (P:Finset (Fin n)) (θ:ℝ) (l:Fin n) (x:E d):ℝ :=
  aj U t l x +
    (if l ∈ P then θ * bt U i j l else 0) * aj U t j x
theorem iq (U:Fin n -> E d) (t:ℝ) (i j:Fin n)
    (P:Finset (Fin n)) (θ:ℝ) (l:Fin n) :
    Continuous (aR U t i j P θ l):=by
  unfold aR aj
  fun_prop
def aO (U:Fin n -> E d) (t:ℝ) (i j:Fin n)
    (P:Finset (Fin n)) (θ:ℝ):Set (E d) :=
  {x | x ∈ aZ U t i j ∧ ‖x‖ <= 1 ∧
    ∀ l,l ≠ i -> l ≠ j -> 0 <= aR U t i j P θ l x}
theorem eG
    (U:Fin n -> E d) (t:ℝ) (i j:Fin n) (P:Finset (Fin n)) (θ:ℝ) :
    MeasurableSet (aO U t i j P θ):=by
  let J:={l:Fin n // l ≠ i ∧ l ≠ j}
  have h:aO U t i j P θ =
      aZ U t i j ∩ ({x:E d | ‖x‖ <= 1} ∩
        ⋂ l:J,{x | 0 <= aR U t i j P θ l x}):=by
    ext x
    simp only [aO,mem_setOf_eq,mem_inter_iff,mem_iInter]
    exact JZ fun _ => JZ fun _ =>
      ⟨fun h l => h l l.2.1 l.2.2,fun h l hi hj => h ⟨l,hi,hj⟩⟩
  rw [h]
  exact (fD U t i j).inter
    ((JG JM Jm).measurableSet.inter
      (MeasurableSet.iInter fun l =>
        (JG Jm (iq U t i j P θ l)).measurableSet))
def e9 (U:Fin n -> E d) (t:ℝ) (i j k:Fin n)
    (P:Finset (Fin n)) (θ:ℝ):Set (E d) :=
  {x | ‖x‖ <= 1 ∧
    ∀ l,l ≠ i -> l ≠ j -> l ≠ k -> 0 <= aR U t i j P θ l x}
theorem rt (U:Fin n -> E d) (t:ℝ) (i j k:Fin n)
    (P:Finset (Fin n)) (θ:ℝ):IsClosed (e9 U t i j k P θ):=by
  let J:={l:Fin n // l ≠ i ∧ l ≠ j ∧ l ≠ k}
  have h:e9 U t i j k P θ =
      {x:E d | ‖x‖ <= 1} ∩ ⋂ l:J,{x | 0 <= aR U t i j P θ l x}:=by
    ext x
    simp only [e9,mem_setOf_eq,mem_inter_iff,mem_iInter]
    exact JZ fun _ =>
      ⟨fun h l => h l l.2.1 l.2.2.1 l.2.2.2,fun h l hi hj hk => h ⟨l,hi,hj,hk⟩⟩
  rw [h]
  exact (JG JM Jm).inter
    (KZ fun l => JG Jm
      (iq U t i j P θ l))
abbrev d7 (U:Fin n -> E d) (i k:Fin n):=ah (U i) (U k)
def fE (U:Fin n -> E d) (t:ℝ) (i k:Fin n) :
    d7 U i k × ℝ -> E d :=
  aX (d7 U i k) (b_ (U i) (U k)) (cV (U i) (U k) t)
theorem fA (U:Fin n -> E d) (t:ℝ) (i k:Fin n) :
    Continuous (fE U t i k):=cY _ _ _
def ez (U:Fin n -> E d) (t:ℝ) (i j k:Fin n) (x:d7 U i k):ℝ :=
  aj U t j (fE U t i k (x,0))
theorem j1 (U:Fin n -> E d) (t:ℝ) (i j k:Fin n) :
    Continuous (ez U t i j k):=by
  change Continuous (fun x => t-⟪U j,fE U t i k (x,0)⟫_ℝ)
  have h:Continuous (fun x:d7 U i k => fE U t i k (x,0)) :=
    (fA U t i k).comp (JV.prodMk Jm)
  exact Jm.sub (Jm.inner h)
def gp (U:Fin n -> E d) (i j k:Fin n):ℝ :=
  -⟪U j,b_ (U i) (U k)⟫_ℝ
theorem iu (U:Fin n -> E d) (t:ℝ) (i j k:Fin n)
    (p:d7 U i k × ℝ) :
    aj U t j (fE U t i k p) =
      ez U t i j k p.1 + gp U i j k * p.2:=by
  unfold aj ez gp fE aX
  simp only [aj,Jp,Jk,zero_smul,add_zero]
  ring
def uy (U:Fin n -> E d) (t:ℝ) (i j k:Fin n):Set (d7 U i k) :=
  closedBall 0 1 ∩ {x | 0 < ez U t i j k x}
def e5 (U:Fin n -> E d) (t:ℝ) (i j k:Fin n):Measure (d7 U i k) :=
  volume.restrict (uy U t i j k)
theorem pO (U:Fin n -> E d) (t:ℝ) (i j k:Fin n) :
    MeasurableSet (uy U t i j k) :=
  isClosed_closedBall.measurableSet.inter
    (J3 Jm (j1 U t i j k)).measurableSet
instance (U:Fin n -> E d) (t:ℝ) (i j k:Fin n) :
    IsFiniteMeasure (e5 U t i j k):=by
  refine ⟨?_⟩
  rw [e5,Measure.restrict_apply_univ]
  exact (measure_mono inter_subset_left).trans_lt (isCompact_closedBall _ _).measure_lt_top
theorem l4 (U:Fin n -> E d) (t:ℝ) (i j k:Fin n) :
    ∀ᵐ x ∂e5 U t i j k,0 < ez U t i j k x :=
  (ae_restrict_mem (pO U t i j k)).mono fun _ h => h.2
theorem nN
    {U:Fin n -> E d} {t:ℝ} {i j k:Fin n}
    (hd:3 <= d) (hu:ai U) (hinj:Function.Injective U) (ht:0 < t)
    (bH : -1 < ⟪U i,U k⟫_ℝ) (bI:⟪U i,U k⟫_ℝ < 1)
    (P:Finset (Fin n)) :
    let T:=d7 U i k
    let φ:=fE U t i k
    let s:=ez U t i j k
    let b:=gp U i j k
    let a:=dz (U i) (U k)
    let δ:=bt U i j k
    let α:=b0 a δ b
    let C:=fun θ => φ ⁻¹' e9 U t i j k P θ
    ∀ᵐ p ∂((e5 U t i j k).prod ((volume:Measure ℝ).restrict (Ioc 0 1))),
      Tendsto (fun θ => (C θ).indicator (fun _ => (1:ℝ)) (p.1,(-α θ*s p.1)*p.2))
        (𝓝[≠] (0:ℝ)) (𝓝 ((C 0).indicator (fun _ => (1:ℝ)) (p.1,0))):=by
  classical
  dsimp only
  let T:=d7 U i k
  let φ:=fE U t i k
  let s:=ez U t i j k
  let b:=gp U i j k
  let a:=dz (U i) (U k)
  let δ:=bt U i j k
  let α:=b0 a δ b
  let μ:=e5 U t i j k
  let ν:Measure ℝ:=volume.restrict (Ioc 0 1)
  let C:=fun θ => φ ⁻¹' e9 U t i j k P θ
  let J:={l:Fin n // l ≠ i ∧ l ≠ j ∧ l ≠ k}
  have bm:∀ᵐ x ∂(volume:Measure T),‖φ (x,0)‖ ≠ 1:=by
    apply ae_iff.mpr
    simpa only [not_not,φ,fE] using
      (je (t:=t) (hu i) (hu k) bH bI
        (by simpa only [KG] using hd))
  have cb (l:J):∀ᵐ x ∂(volume:Measure T),aj U t l (φ (x,0)) ≠ 0:=by
    apply ae_iff.mpr
    have he:{x:T | ¬ aj U t l (φ (x,0)) ≠ 0} =
        {x:T | ⟪U l,φ (x,0)⟫_ℝ = t}:=by
      ext x
      change ¬ (t-⟪U l,φ (x,0)⟫_ℝ ≠ 0) ↔ _
      rw [not_not,K8]
      exact eq_comm
    rw [he]
    exact h4 (t:=t) (hu i) (hu k) (hu l) ht
      (hinj.ne l.2.1) (hinj.ne l.2.2.2) bH bI
  let R:Set T:={x:T | ‖φ (x,0)‖ ≠ 1 ∧
    ∀ l:J,aj U t l (φ (x,0)) ≠ 0}
  have IP:∀ᵐ x ∂(volume:Measure T),x ∈ R:=by
    exact bm.and (ae_all_iff.mpr cb)
  have hE:∀ᵐ x ∂μ,x ∈ R :=
    IP.filter_mono (ae_restrict_le (μ:=(volume:Measure T)))
  have Dp:Continuous (fun x:T => φ (x,0)) :=
    (fA U t i k).comp (JV.prodMk Jm)
  have hR:MeasurableSet R:=by
    have heq:R = {x:T | ‖φ (x,0)‖ ≠ 1} ∩
        ⋂ l:J,{x:T | aj U t l (φ (x,0)) ≠ 0}:=by
      ext x
      simp only [R,mem_setOf_eq,mem_inter_iff,mem_iInter]
    rw [heq]
    refine (isOpen_ne_fun Dp.norm Jm).measurableSet.inter (MeasurableSet.iInter fun l => ?_)
    refine (isOpen_ne_fun ?_ Jm).measurableSet
    change Continuous (fun x:T => t-⟪U l,φ (x,0)⟫_ℝ)
    exact Jm.sub (Jm.inner Dp)
  have IQ:MeasurableSet (Prod.fst ⁻¹' R:Set (T × ℝ)) :=
    J7 hR
  have lH:∀ᵐ p ∂μ.prod ν,p.1 ∈ R :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (μ:=μ) (ν:=ν) IQ).mpr
      (hE.mono fun _ h => Eventually.of_forall fun _ => h)
  filter_upwards [lH] with p hp
  have uR:‖φ (p.1,0)‖ ≠ 1 ∧
      ∀ l:J,aj U t l (φ (p.1,0)) ≠ 0:=hp
  have ha:0 < a:=i2 bH bI
  have hα:ContinuousAt α 0:=by
    change ContinuousAt (fun θ:ℝ => θ*δ/(a+θ*δ*b)) 0
    fun_prop (disch:=simp [ha.ne'])
  let ψ:=fun θ:ℝ => φ (p.1,(-α θ*s p.1)*p.2)
  have AS:ContinuousAt (fun θ:ℝ => (p.1,(-α θ*s p.1)*p.2)) 0 :=
    Jv.prodMk ((hα.neg.mul_const _).mul_const _)
  have hψ:ContinuousAt ψ 0 :=
    (fA U t i k).continuousAt.comp AS
  have AT:ψ 0 = φ (p.1,0):=by simp [ψ,α,b0]
  let g:Option J -> ℝ -> ℝ:=fun k θ => match k with
    | none => 1 - ‖ψ θ‖
    | some l => aR U t i j P θ l (ψ θ)
  have hg (k:Option J):ContinuousAt (g k) 0:=by
    cases k with
    | none => exact Jv.sub hψ.norm
    | some l =>
        have hsl (a:Fin n):ContinuousAt (fun θ => aj U t a (ψ θ)) 0 :=
          Jv.sub (Jv.inner hψ)
        unfold g aR
        by_cases hl:(l:Fin n) ∈ P
        · simp only [if_pos hl]
          exact (hsl l).add ((continuousAt_id.mul_const _).mul (hsl j))
        · simp only [if_neg hl,zero_mul,add_zero]
          exact hsl l
  have eH (k:Option J):g k 0 ≠ 0:=by
    cases k with
    | none => simp only [g,AT,sub_ne_zero]; exact uR.1.symm
    | some l => simpa [g,aR,AT] using uR.2 l
  have Cn:∀ᶠ θ in 𝓝 (0:ℝ),ψ θ ∈ e9 U t i j k P θ ↔
      ψ 0 ∈ e9 U t i j k P 0:=by
    have hp (θ:ℝ):ψ θ ∈ e9 U t i j k P θ ↔ ∀ l,0 <= g l θ:=by
      constructor
      · rintro ⟨hn,hw⟩ (l | l)
        · exact sub_nonneg.mpr hn
        · exact hw l l.2.1 l.2.2.1 l.2.2.2
      · intro h
        refine ⟨sub_nonneg.mp (h none),fun l qD rC v3 => ?_⟩
        exact h (some ⟨l,qD,rC,v3⟩)
    filter_upwards [jb hg eH] with θ hθ
    exact (hp θ).trans (hθ.trans (hp 0).symm)
  refine KC.congr' ?_
  filter_upwards [Cn.filter_mono Jz] with θ hθ
  have hm:(p.1,(-α θ*s p.1)*p.2) ∈ C θ ↔ (p.1,0) ∈ C 0:=by
    change ψ θ ∈ e9 U t i j k P θ ↔ φ (p.1,0) ∈ e9 U t i j k P 0
    rw [<- AT]
    exact hθ
  change (C 0).indicator (fun _ => (1:ℝ)) (p.1,0) =
    (C θ).indicator (fun _ => (1:ℝ)) (p.1,(-α θ*s p.1)*p.2)
  by_cases h:(p.1,0) ∈ C 0
  · rw [indicator_of_mem h,indicator_of_mem (hm.mpr h)]
  · rw [indicator_of_notMem h,indicator_of_notMem (fun hp => h (hm.mp hp))]
theorem c4
    {U:Fin n -> E d} (hU:ai U) {t:ℝ} (ht:0 < t)
    {i j k:Fin n} {P:Finset (Fin n)}
    (hc:⟪U i,U k⟫_ℝ = -1) :
    (fun θ => aO U t i j (insert k P) θ) =ᶠ[𝓝 (0:ℝ)]
      (fun θ => aO U t i j P θ):=by
  have hsum:U i + U k = 0:=by
    apply norm_eq_zero.mp
    have h:=JI (U i) (U k)
    rw [hU i,hU k,hc] at h
    nlinarith [Jw (U i + U k)]
  let δ:=bt U i j k
  have e3:ContinuousAt (fun θ:ℝ => |θ * δ| * (t + 1)) 0 :=
    ((continuousAt_id.mul Jv).abs).mul Jv
  have sg:∀ᶠ θ:ℝ in 𝓝 0,|θ * δ| * (t + 1) < t :=
    e3.eventually_lt Jv (by simpa)
  filter_upwards [sg] with θ hθ
  have cb (x:E d) (hx:x ∈ aZ U t i j) (hb:‖x‖ <= 1)
      (Q:Finset (Fin n)):0 <= aR U t i j Q θ k x:=by
    have hi:⟪U i,x⟫_ℝ = t:=(K8.mp hx.1).symm
    have fb:⟪U k,x⟫_ℝ = -t:=by
      have hh:=congrArg (fun u:E d => ⟪u,x⟫_ℝ) hsum
      change ⟪U i + U k,x⟫_ℝ = ⟪(0:E d),x⟫_ℝ at hh
      rw [J4,hi,Ki] at hh
      linarith
    have hk:aj U t k x = 2*t:=by
      rw [aj,fb]
      ring
    have hs:0 < aj U t j x:=hx.2
    have dG:aj U t j x <= t + 1:=by
      have h:=JK (U j) x
      rw [hU j,one_mul] at h
      dsimp [aj]
      linarith [(abs_le.mp (h.trans hb)).1]
    unfold aR
    rw [hk]
    split
    · change 0 <= 2*t + (θ*δ) * aj U t j x
      have h1:=Jr (neg_abs_le (θ * δ)) hs.le
      have h2:=Jn dG (J6 (θ * δ))
      linarith
    · positivity
  ext x
  change (_ ∧ _ ∧ ∀ l,l ≠ i -> l ≠ j ->
    0 <= aR U t i j (insert k P) θ l x) ↔
    (_ ∧ _ ∧ ∀ l,l ≠ i -> l ≠ j -> 0 <= aR U t i j P θ l x)
  constructor <;> rintro ⟨hx,hb,hw⟩ <;> refine ⟨hx,hb,?_⟩ <;> intro l qD rC
  · by_cases hl:l = k
    · subst l
      exact cb x hx hb P
    · simpa only [aR,Finset.mem_insert,hl,false_or] using hw l qD rC
  · by_cases hl:l = k
    · subst l
      exact cb x hx hb (insert k P)
    · simpa only [aR,Finset.mem_insert,hl,false_or] using hw l qD rC
theorem fa
    {U:Fin n -> E d} (hU:ai U) {t:ℝ} (ht:0 < t)
    {i j k:Fin n} {P:Finset (Fin n)}
    (hc:⟪U i,U k⟫_ℝ = -1) :
    HasDerivAt (fun θ => ay (aE U t i j)
      (aO U t i j P θ) (aO U t i j (insert k P) θ))
      (bt U i j k * ax d U t i k) 0:=by
  have hzero:ax d U t i k = 0:=by simp [ax,hc]
  rw [hzero,mul_zero]
  apply (Lg (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [c4 hU ht
    (j:=j) (P:=P) hc] with θ hθ
  rw [hθ]
  simp [ay]
theorem mh
    {U:Fin n -> E d} {t:ℝ} {i j k:Fin n} {P:Finset (Fin n)}
    (hd:3 <= d) (hu:ai U) (hinj:Function.Injective U) (ht:0 < t)
    (hij:i ≠ j) (bk:k ≠ i) (bC:k ≠ j) (hk:k ∉ P)
    (bH : -1 < ⟪U i,U k⟫_ℝ) (bI:⟪U i,U k⟫_ℝ < 1) :
    let μ:=aE U t i j
    let A:=aO U t i j P
    let D:=aO U t i j (insert k P)
    (∀ᶠ θ in 𝓝 (0:ℝ),a9 μ (A θ) (D θ)) ∧
      HasDerivAt (fun θ => ay μ (A θ) (D θ))
        (bt U i j k * ax d U t i k) 0:=by
  classical
  dsimp only
  let T:=d7 U i k
  let φ:=fE U t i k
  let s:=ez U t i j k
  let b:=gp U i j k
  let a:=dz (U i) (U k)
  let δ:=bt U i j k
  let α:=b0 a δ b
  let μ0:=e5 U t i j k
  let μ:=aE U t i j
  let M:=a1 (volume:Measure T) s b
  let M0:=a1 μ0 s b
  let A:=aO U t i j P
  let D:=aO U t i j (insert k P)
  let C:=fun θ => φ ⁻¹' e9 U t i j k P θ
  let L:=fun θ => cv (C θ) s 0
  let R:=fun θ => cv (C θ) s (α θ)
  have ha:0 < a:=i2 bH bI
  have hφ:=(fA U t i k).measurable
  have hs:=(j1 U t i j k).measurable
  have hC (θ:ℝ):MeasurableSet (C θ) :=
    hφ (rt U t i j k P θ).measurableSet
  have Aj (θ:ℝ) (p:T × ℝ) (hp:p ∈ C θ):p.1 ∈ closedBall (0:T) 1:=by
    exact mem_closedBall_zero_iff.mpr ((mg (U i) (U k) t p).trans hp.1)
  have hμ:M.map φ = μ:=f_ (t:=t) hu bH bI
  have dG (p:T×ℝ):0 < aj U t j (φ p) ↔ 0 < s p.1+b*p.2:=by
    rw [iu]
  have bE:∀ᵐ p ∂M,0 < aj U t j (φ p):=by
    have Dq:MeasurableSet {p:T × ℝ | ¬ 0 < s p.1+b*p.2} :=
      (KJ JE ((hs.comp J7).add
        (JE.mul J2))).compl
    have hzero:M {p:T × ℝ | ¬ 0 < s p.1+b*p.2} = 0:=by
      rw [show M = a1 (volume:Measure T) s b from rfl,
        a1,withDensity_apply _ Dq]
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ae_restrict_mem Dq] with p hp
      have hn:¬ 0 < s p.1+b*p.2:=hp
      simp [hn]
    exact (ae_iff.mpr hzero).mono fun p hp => (dG p).mpr hp
  have vl:∀ᶠ θ in 𝓝 (0:ℝ),0 < a+θ*δ*b ∧ |α θ*b| < 1/2:=by
    have hc:ContinuousAt (fun θ:ℝ => a+θ*δ*b) 0:=by fun_prop
    have IT:Tendsto (fun θ:ℝ => a+θ*δ*b) (𝓝 (0:ℝ)) (𝓝 a):=by
      simpa using hc.tendsto
    have IU:ContinuousAt α 0:=by
      change ContinuousAt (fun θ:ℝ => θ*δ/(a+θ*δ*b)) 0
      fun_prop (disch:=simp [ha.ne'])
    have Ey:Tendsto (fun θ:ℝ => |α θ*b|) (𝓝 (0:ℝ)) (𝓝 0):=by
      simpa [α,b0] using (IU.tendsto.mul_const b).abs
    exact (KC.eventually_lt IT ha).and
      (Ey.eventually_lt KC (by norm_num))
  have AV (θ:ℝ) (h1:0 < a+θ*δ*b) (h2 : |α θ*b| < 1/2) :
      μ (D θ \ A θ) = M0 (R θ \ L θ) ∧ μ (A θ \ D θ) = M0 (L θ \ R θ):=by
    have gQ (p:T × ℝ) (hp:0 < aj U t j (φ p)) :
        φ p ∈ aZ U t i j:=by
      refine ⟨?_,hp⟩
      exact K8.mpr ((kO (t:=t) (hu i) (hu k) bH bI p).1).symm
    have cb (p:T×ℝ):aj U t k (φ p) = a*p.2 :=
      (kO (t:=t) (hu i) (hu k) bH bI p).2
    have old (p:T×ℝ) (hp:0 < aj U t j (φ p)):φ p ∈ A θ ↔ p ∈ L θ:=by
      have vh:aR U t i j P θ k (φ p) = a*p.2:=by
        simp [aR,hk,cb p]
      have h0 : -((0:ℝ))*s p.1 = 0:=by simp
      constructor
      · rintro ⟨_,hn,hw⟩
        have hh:=hw k bk bC
        rw [vh] at hh
        exact ⟨⟨hn,fun l hi hj _ => hw l hi hj⟩,by
          change -(0:ℝ)*s p.1 <= p.2
          rw [h0]
          exact nonneg_of_mul_nonneg_right hh ha⟩
      · rintro ⟨⟨hn,hw⟩,hq⟩
        change -(0:ℝ)*s p.1 <= p.2 at hq
        rw [h0] at hq
        refine ⟨gQ p hp,hn,fun l hi hj => ?_⟩
        by_cases hl:l=k
        · subst l; rw [vh]; exact Jx ha.le hq
        · exact hw l hi hj hl
    have new (p:T×ℝ) (hp:0 < aj U t j (φ p)):φ p ∈ D θ ↔ p ∈ R θ:=by
      have vh:aR U t i j (insert k P) θ k (φ p) =
          a*p.2+θ*δ*(s p.1+b*p.2):=by
        have yh:aj U t j (φ p) = s p.1+b*p.2 :=
          iu U t i j k p
        simp only [aR,Finset.mem_insert_self,if_true,cb p,yh,δ]
      have iU (l:Fin n) (hl:l ≠ k) :
          aR U t i j (insert k P) θ l (φ p) =
            aR U t i j P θ l (φ p):=by
        simp [aR,hl]
      have eh:0 <= aR U t i j (insert k P) θ k (φ p) ↔ -α θ*s p.1 <= p.2:=by
        rw [vh]; exact oU h1
      constructor
      · rintro ⟨_,hn,hw⟩
        refine ⟨⟨hn,fun l hi hj hk => ?_⟩,eh.mp (hw k bk bC)⟩
        rw [<- iU l hk]; exact hw l hi hj
      · rintro ⟨⟨hn,hw⟩,hq⟩
        refine ⟨gQ p hp,hn,fun l hi hj => ?_⟩
        by_cases hl:l=k
        · subst l; exact eh.mpr hq
        · rw [iU l hl]; exact hw l hi hj hl
    have ng (P:Finset (Fin n)):=eG U t i j P θ
    have lQ:=kH (volume:Measure T)
      isClosed_closedBall.measurableSet hs (hC θ) (Aj θ) (h2.trans (by norm_num))
    change M (R θ \ L θ) = M0 (R θ \ L θ) ∧ M (L θ \ R θ) = M0 (L θ \ R θ) at lQ
    constructor
    · rw [<- hμ,Measure.map_apply hφ ((ng (insert k P)).diff (ng P)),<- lQ.1]
      apply measure_congr
      filter_upwards [bE] with p hp
      change (φ p ∈ D θ ∧ φ p ∉ A θ) = (p ∈ R θ ∧ p ∉ L θ)
      simp only [old p hp,new p hp]
    · rw [<- hμ,Measure.map_apply hφ ((ng P).diff (ng (insert k P))),<- lQ.2]
      apply measure_congr
      filter_upwards [bE] with p hp
      change (φ p ∈ A θ ∧ φ p ∉ D θ) = (p ∈ L θ ∧ p ∉ R θ)
      simp only [old p hp,new p hp]
  constructor
  · filter_upwards [vl] with θ hθ
    have h:=AV θ hθ.1 hθ.2
    have hf:=(fO μ0 hθ.2 hs
      (l4 U t i j k) (hC θ)).1
    change a9 μ (A θ) (D θ)
    exact ⟨by rw [h.2]; exact hf.1,by rw [h.1]; exact hf.2⟩
  · have tN:=pK μ0 (a:=a) (δ:=δ) (b:=b) ha hs
      (l4 U t i j k) hC
      (nN hd hu hinj ht bH bI P)
    have AW:((∫ x,(C 0).indicator (fun _ => (1:ℝ)) (x,0) ∂μ0) / a) =
        ax d U t i k:=by
      have IV:C 0 =
          {p:T×ℝ | ‖φ p‖≤1 ∧ ∀ l,l ≠ i -> l ≠ j -> l ≠ k ->
            0 <= aj U t l (φ p)}:=by
        ext p; simp [C,e9,aR] <;> rfl
      rw [IV]
      exact k0 hd hu hinj ht hij.symm bC.symm bH bI
    have hm:δ/a*(∫ x,(C 0).indicator (fun _ => (1:ℝ)) (x,0) ∂μ0) =
        δ*ax d U t i k:=by rw [<- AW]; ring
    rw [hm] at tN
    apply tN.congr_of_eventuallyEq
    filter_upwards [vl] with θ hθ
    have h:=AV θ hθ.1 hθ.2
    change (μ (D θ \ A θ)).toReal - (μ (A θ \ D θ)).toReal =
      (M0 (R θ \ L θ)).toReal - (M0 (L θ \ R θ)).toReal
    rw [h.1,h.2]
end
end ag
namespace ag
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators InnerProductSpace
variable {n d:ℕ} {U:Fin n -> E d} {t:ℝ} {i j:Fin n}
theorem gq (U:Fin n -> E d) (t:ℝ)
    (i j:Fin n) (θ:ℝ) :
    aO U t i j ∅ θ = cC U t i j 0:=by
  ext x
  simp [aO,cC,aR]
theorem mR (U:Fin n -> E d) (t:ℝ)
    (i j:Fin n) (θ:ℝ) :
    aO U t i j ((Finset.univ.erase i).erase j) θ =
      cC U t i j θ:=by
  ext x
  simp only [aO,cC,Set.mem_setOf_eq]
  apply JZ
  intro _
  apply JZ
  intro _
  exact KR fun k =>
    KE fun bk => KE fun bC => by
      have hm:k ∈ (Finset.univ.erase i).erase j:=by simp [bk,bC]
      simp [aR,hm]
theorem kP
    {k:Fin n} {P:Finset (Fin n)} (hd:3 <= d)
    (hU:ai U) (hinj:Function.Injective U) (ht:0 < t)
    (hij:i ≠ j) (bk:k ≠ i) (bC:k ≠ j) (hk:k ∉ P) :
    let μ:=aE U t i j
    let A:=aO U t i j P
    let D:=aO U t i j (insert k P)
    (∀ᶠ θ in 𝓝 (0:ℝ),a9 μ (A θ) (D θ)) ∧
    HasDerivAt (fun θ => ay μ (A θ) (D θ))
      (bt U i j k * ax d U t i k) 0:=by
  dsimp only
  by_cases hc:⟪U i,U k⟫_ℝ = -1
  · refine ⟨?_,fa hU ht hc⟩
    filter_upwards [c4 hU ht
      (j:=j) (P:=P) hc] with θ hθ
    simpa only [hθ] using
      a9.refl (aE U t i j) (aO U t i j P θ)
  · have pc:=JK (U i) (U k)
    rw [hU i,hU k,one_mul] at pc
    have bH : -1 < ⟪U i,U k⟫_ℝ:=JQ (abs_le.mp pc).1 (fun he => hc he.symm)
    have bI:⟪U i,U k⟫_ℝ < 1:=dh U hU hinj bk.symm
    exact mh hd hU hinj ht hij bk bC hk bH bI
theorem mS (hd:3 <= d) (hU:ai U)
    (hinj:Function.Injective U) (ht:0 < t)
    (heq:∀ l,∑ k,ak d U t l k • U k = 0)
    (vi:a8 (ak d U t) i j) :
    HasDerivAt (aJ U t i j)
      (ak d U t i j - ak d U t i i) 0:=by
  classical
  let μ:=aE U t i j
  let A:=aO U t i j
  let S:Finset (Fin n):=(Finset.univ.erase i).erase j
  let C:=a_ U
  let W:Fin n -> Fin n -> ℝ:=ak d U t
  let c (k:Fin n):=bt U i j k * ax d U t i k
  have hij:i ≠ j:=vi.1
  obtain ⟨bH,bI⟩:=jJ hU hinj vi
  have gQ (θ:ℝ):A ∅ θ = A ∅ 0:=by
    simp only [A,gq]
  have hA (P:Finset (Fin n)) (θ:ℝ):MeasurableSet (A P θ) :=
    eG U t i j P θ
  have lQ (P:Finset (Fin n)) (_:P ⊆ S) (k:Fin n) (AL:k ∈ S) (hk:k ∉ P) :
      (∀ᶠ θ in 𝓝 (0:ℝ),a9 μ (A P θ) (A (insert k P) θ)) ∧
      HasDerivAt (fun θ => ay μ (A P θ) (A (insert k P) θ)) (c k) 0:=by
    have vX:k ≠ j ∧ k ≠ i:=by simpa [S] using AL
    exact kP hd hU hinj ht hij vX.2 vX.1 hk
  have yi (l:Fin n):∑ k,C l k * W i k = 0:=by
    have h:=congrArg (fun y:E d => ⟪U l,y⟫_ℝ) (heq i)
    simpa [C,W,a_,K6,Jk,JU] using h
  have fk (l k:Fin n):C l k = C k l:=o7 U l k
  have ix (l:Fin n):C l l = 1:=kx U hU l
  have IW:C i j ≠ 1:=ne_of_lt bI
  have hc:(∑ k ∈ S,c k) = W i j - W i i:=by
    calc
      _ = ∑ k ∈ S,(C i k - C j k) / (1 - C i j) * W i k:=by
        apply Finset.sum_congr rfl
        intro k hk
        have bk:k ≠ i:=(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [c,W,C,bt,ak,bk.symm]
      _ = _:=nc C W hij fk ix IW yi
  have nY:=i1 μ A S c gQ hA lQ
  rw [hc] at nY
  have sO:dw U t i j:=mn hU ht (by omega) bH bI
  apply nY.congr_of_eventuallyEq
  exact Eventually.of_forall fun θ => by
    rw [gE ht sO]
    simp [A,S,μ,gq,mR]
end
end ag
namespace ag
open MeasureTheory
theorem nO:dF:=by
  intro n d U t hd ht gf hu hinj
  exact pM hd hu hinj ht gf
theorem l5:lX:=by
  intro n d U t hn hd ht gf hu hinj iU i j vi
  exact (mS hd hu hinj ht iU vi).hasDerivWithinAt
theorem u2:cL :=
  gP nO l5
end ag
open MeasureTheory Set Metric
open scoped RealInnerProductSpace ENNReal
namespace uz
noncomputable section
abbrev E (d:ℕ):=EuclideanSpace ℝ (Fin d)
abbrev Sphere (d:ℕ):=Metric.sphere (0:E d) 1
def aS (d:ℕ):Measure (Sphere d):=(volume:Measure (E d)).toSphere
def av (d:ℕ):Measure (E d) :=
  (aS d univ)⁻¹ • Measure.map Subtype.val (aS d)
def gS {n:ℕ} (μ:Measure (E n)):Prop :=
  ∀ U:E n ≃ₗᵢ[ℝ] E n,LinearMap.det U.toLinearEquiv.toLinearMap = 1 ->
    Measure.map U μ = μ
lemma np {d:ℕ} {w:E d} (hw:w ≠ 0) :
    LinearMap.det (ℝ ∙ w)ᗮ.reflection.toLinearEquiv.toLinearMap = -1:=by
  have:=Submodule.det_reflection (ℝ ∙ w)ᗮ
  rw [Submodule.orthogonal_orthogonal,JY hw] at this
  simpa using this
lemma uA {d:ℕ} (hd:2 <= d) (v:E d):∃ w:E d,w ≠ 0 ∧ ⟪v,w⟫ = 0:=by
  have h1:=Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
  have h2:Module.finrank ℝ (ℝ ∙ v) <= 1:=by simpa using finrank_span_le_card ({v}:Set (E d))
  rw [KG] at h1
  have h3:0 < Module.finrank ℝ (ℝ ∙ v)ᗮ:=by omega
  obtain ⟨w,hw⟩:=Module.finrank_pos_iff_exists_ne_zero.mp h3
  exact ⟨w,by simpa using hw,Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2⟩
lemma vj {d:ℕ} (hd:2 <= d) {u v:E d} (h:‖u‖ = ‖v‖) :
    ∃ U:E d ≃ₗᵢ[ℝ] E d,LinearMap.det U.toLinearEquiv.toLinearMap = 1 ∧ U u = v:=by
  obtain ⟨w,hw,AN⟩:=uA hd v
  by_cases uT:u = v
  · exact ⟨LinearIsometryEquiv.refl ℝ _,by simp,uT⟩
  refine ⟨(ℝ ∙ (u - v))ᗮ.reflection.trans (ℝ ∙ w)ᗮ.reflection,?_,?_⟩
  · have:((ℝ ∙ (u - v))ᗮ.reflection.trans (ℝ ∙ w)ᗮ.reflection).toLinearEquiv.toLinearMap =
        (ℝ ∙ w)ᗮ.reflection.toLinearEquiv.toLinearMap ∘ₗ
          (ℝ ∙ (u - v))ᗮ.reflection.toLinearEquiv.toLinearMap:=rfl
    rw [this,LinearMap.det_comp,np hw,np (sub_ne_zero.2 uT)]
    norm_num
  · simp only [LinearIsometryEquiv.trans_apply,Submodule.reflection_sub h]
    exact Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by rw [Jq]; exact AN))
lemma nq {d:ℕ} (hd:2 <= d) {ν:Measure (E d)} (hν:gS ν)
    {ξ η:E d} (h:‖ξ‖ = ‖η‖):charFun ν ξ = charFun ν η:=by
  obtain ⟨U,hU,rfl⟩:=vj hd h
  conv_rhs => rw [<- hν U hU]
  rw [charFun_apply,charFun_apply,integral_map U.continuous.measurable.aemeasurable (by fun_prop)]
  simp [LinearIsometryEquiv.inner_map_map]
lemma uI {d:ℕ} (hd:1 <= d):IsProbabilityMeasure (av d):=by
  have:Nontrivial (E d) :=
    Module.nontrivial_of_finrank_pos (by rw [KG]; omega)
  have h0:aS d univ ≠ 0 :=
    Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  constructor
  rw [av,Measure.smul_apply,Measure.map_apply JJ .univ,
    preimage_univ,Ju,
    ENNReal.inv_mul_cancel h0 (measure_ne_top (volume:Measure (E d)).toSphere univ)]
lemma v5 (d:ℕ):∀ᵐ y ∂av d,‖y‖ = 1:=by
  rw [ae_iff,av,Measure.smul_apply,
    Measure.map_apply JJ (s:={a:E d | ¬‖a‖ = 1})
      (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl]
  have:(Subtype.val ⁻¹' {a:E d | ¬‖a‖ = 1}:Set (Sphere d)) = ∅:=by
    ext; simp
  rw [this,measure_empty,Lz]
lemma vk (d:ℕ):gS (av d):=by
  intro U _
  have hU:Measurable U:=U.continuous.measurable
  rw [av,Measure.map_smul,Measure.map_map hU JJ]
  congr 1
  ext s hs
  rw [Measure.map_apply (hU.comp JJ) hs,
    Measure.map_apply JJ hs,aS,
    Measure.toSphere_apply' _ (JJ hs),
    Measure.toSphere_apply' _ ((hU.comp JJ) hs)]
  conv_rhs => rw [<- U.measurePreserving.measure_preimage_emb U.toHomeomorph.measurableEmbedding]
  congr 2
  ext z
  simp only [mem_preimage,Set.mem_smul,mem_image,Function.comp_apply]
  constructor
  · rintro ⟨r,hr,_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨r,hr,_,⟨⟨U p,by simp⟩,hp,rfl⟩,by simp⟩
  · rintro ⟨r,hr,_,⟨p,hp,rfl⟩,hz⟩
    refine ⟨r,hr,_,⟨⟨U.symm p,by simp⟩,by simpa using hp,rfl⟩,?_⟩
    simpa using congrArg U.symm hz
lemma s9 {d:ℕ} (μ ν:Measure (E d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f:E d × E d -> ℝ) (hf:Continuous f) :
    Integrable (fun p => Complex.exp (f p * Complex.I)) (μ.prod ν) :=
  .of_bound (by fun_prop) 1 (ae_of_all _ fun p => by simp [Complex.norm_exp_ofReal_mul_I])
theorem sR {d:ℕ} (hd:2 <= d) (μ:Measure (E d)) [IsFiniteMeasure μ]
    (hμ:gS μ) (A B:Set (E d)) (hA:MeasurableSet A) (hB:MeasurableSet B)
    (h:∀ x:E d,av d {y | ‖x‖ • y ∈ A} <= av d {y | ‖x‖ • y ∈ B}) :
    μ A <= μ B:=by
  have:=uI (d:=d) (by omega)
  set σ:=av d
  have hf:Measurable fun p:E d × E d => ‖p.1‖ • p.2:=by fun_prop
  have key:μ = Measure.map (fun p:E d × E d => ‖p.1‖ • p.2) (μ.prod σ):=by
    refine Measure.ext_of_charFun (funext fun ξ => ?_)
    rw [charFun_apply,charFun_apply,integral_map hf.aemeasurable (by fun_prop),
      integral_prod _ (s9 μ σ (fun p => ⟪‖p.1‖ • p.2,ξ⟫) (by fun_prop))]
    calc ∫ x,Complex.exp (⟪x,ξ⟫ * Complex.I) ∂μ = ∫ y,charFun μ (‖ξ‖ • y) ∂σ:=by
          symm
          rw [integral_congr_ae (g:=fun _ => charFun μ ξ),integral_const]
          · simp [charFun_apply]
          filter_upwards [v5 d] with y hy
          exact nq hd hμ (by simp [Jy,hy])
      _ = ∫ x,∫ y,Complex.exp (⟪y,‖ξ‖ • x⟫ * Complex.I) ∂σ ∂μ:=by
          simp_rw [charFun_apply]
          rw [integral_integral_swap (s9 σ μ (fun p => ⟪p.2,‖ξ‖ • p.1⟫) (by fun_prop))]
          simp_rw [inner_smul_right,Jq]
      _ = _:=by
          congr 1; funext x
          have:=nq hd (vk d) (ξ:=‖ξ‖ • x) (η:=‖x‖ • ξ)
            (by simp [Jy,JU])
          simp only [charFun_apply] at this
          rw [this]
          simp_rw [inner_smul_left,inner_smul_right,Jq]
          simp [σ]
  rw [key,Measure.map_apply hf hA,Measure.map_apply hf hB,Measure.prod_apply (hf hA),
    Measure.prod_apply (hf hB)]
  exact lintegral_mono fun x => h x
end
end uz
open MeasureTheory
open scoped RealInnerProductSpace
def H1:Prop:=∀ (d:ℕ) [NeZero d] (μ:Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ],
  uz.gS μ -> ∀ (a b:Fin (d+1) -> EuclideanSpace ℝ (Fin d)) (r:ℝ),0 < r ->
  (∀ i,‖a i‖ = 1) -> (∀ i j,i ≠ j -> inner ℝ (a i) (a j) = -(1 / (d:ℝ))) ->
  (∀ i,‖b i‖ = 1) -> μ {x | ∃ i,r < inner ℝ (b i) x} <= μ {x | ∃ i,r < inner ℝ (a i) x}
theorem Je (P:ag.cL):H1:=by
  intro d _ μ _ hμ a b r hr ha d2 hb
  rcases (show d = 1 ∨ 2 <= d by have:=NeZero.ne d; omega) with rfl | hd
  · apply measure_mono
    rintro x ⟨i,hi⟩
    have hn:∀ u:EuclideanSpace ℝ (Fin 1),‖u‖ = |u 0|:=by
      intro u
      rw [EuclideanSpace.norm_eq,Fin.sum_univ_one,Real.norm_eq_abs,sq_abs,Real.sqrt_sq_eq_abs]
    have su:∀ u v:EuclideanSpace ℝ (Fin 1),inner ℝ u v = u 0 * v 0:=by
      intro u v
      simp [PiLp.inner_apply,JU]
    have AY:=d2 0 1 (by simp)
    rw [su] at AY hi
    have ux:=ha 0
    have sX:=hb i
    rw [hn] at ux sX
    simp only [Nat.cast_one,div_one] at AY
    show ∃ j,r < inner ℝ (a j) x
    simp only [su]
    rcases abs_eq (zero_le_one' ℝ) |>.mp ux with h0 | h0 <;>
      rcases abs_eq (zero_le_one' ℝ) |>.mp sX with h1 | h1 <;> rw [h0] at AY <;> rw [h1] at hi
    · exact ⟨0,by rw [h0]; exact hi⟩
    · exact ⟨1,by rw [show a 1 0 = -1 by linarith]; exact hi⟩
    · exact ⟨1,by rw [show a 1 0 = 1 by linarith]; exact hi⟩
    · exact ⟨0,by rw [h0]; exact hi⟩
  · have hm:∀ U:Fin (d+1) -> EuclideanSpace ℝ (Fin d),
        MeasurableSet {x:EuclideanSpace ℝ (Fin d) | ∃ i,r < inner ℝ (U i) x}:=by
      intro U
      have:{x:EuclideanSpace ℝ (Fin d) | ∃ i,r < inner ℝ (U i) x} =
          ⋃ i,{x | r < inner ℝ (U i) x}:=by ext; simp
      rw [this]
      exact MeasurableSet.iUnion fun i => (J3 Jm (by fun_prop)).measurableSet
    exact uz.sR hd μ hμ _ _ (hm b) (hm a)
      (ag.sB P hd a b r hr ha d2 hb)
theorem OMA.solution:OMA.R_mo_211376_R1.H1:=by
  intro d _ μ _ hμ a b r hr ha hreg hb
  exact Je ag.u2 d μ hμ a b r hr ha hreg hb
