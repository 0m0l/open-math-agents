import OMAStatements.S_mo_429676

open scoped ContDiff

namespace OMA.EulerValleyPreparation

noncomputable def cutoff (v : ℝ) : ℝ :=
  1 - Real.smoothTransition ((v ^ 2 - 1) / 3)

lemma cutoff_smooth : ContDiff ℝ ∞ cutoff := by
  unfold cutoff
  fun_prop

lemma cutoff_nonneg (v : ℝ) : 0 ≤ cutoff v :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

lemma cutoff_le_one (v : ℝ) : cutoff v ≤ 1 := by
  unfold cutoff
  linarith [Real.smoothTransition.nonneg ((v ^ 2 - 1) / 3)]

lemma cutoff_eq_one (v : ℝ) (hv : |v| ≤ 1) : cutoff v = 1 := by
  have hs : v ^ 2 ≤ 1 := by nlinarith [(abs_le.mp hv).1, (abs_le.mp hv).2]
  simp [cutoff, Real.smoothTransition.zero_of_nonpos (show (v ^ 2 - 1) / 3 ≤ 0 by linarith)]

lemma cutoff_eq_zero (v : ℝ) (hv : 2 ≤ |v|) : cutoff v = 0 := by
  have hs : 4 ≤ v ^ 2 := by nlinarith [sq_abs v]
  simp [cutoff, Real.smoothTransition.one_of_one_le (show 1 ≤ (v ^ 2 - 1) / 3 by linarith)]

lemma cutoff_hasDerivAt (v : ℝ) :
    HasDerivAt cutoff
      (-(deriv Real.smoothTransition ((v ^ 2 - 1) / 3)) * (2 * v / 3)) v := by
  have h : HasDerivAt (fun z : ℝ => (z ^ 2 - 1) / 3) (2 * v / 3) v := by
    convert (((hasDerivAt_id v).pow 2).sub_const 1).div_const 3 using 1 <;> try rfl
    norm_num [id]
  have ht : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((v ^ 2 - 1) / 3)) ((v ^ 2 - 1) / 3) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)).differentiableAt.hasDerivAt
  convert (ht.comp v h).const_sub 1 using 1 <;> try rfl
  ring

lemma cutoff_deriv_nonpos (v : ℝ) (hv : 0 ≤ v) : deriv cutoff v ≤ 0 := by
  rw [(cutoff_hasDerivAt v).deriv]
  have ht : 0 ≤ deriv Real.smoothTransition ((v ^ 2 - 1) / 3) :=
    Real.smoothTransition.monotone.deriv_nonneg
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (by positivity)

lemma cutoff_deriv_nonneg (v : ℝ) (hv : v ≤ 0) : 0 ≤ deriv cutoff v := by
  rw [(cutoff_hasDerivAt v).deriv]
  have ht : 0 ≤ deriv Real.smoothTransition ((v ^ 2 - 1) / 3) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have : 2 * v / 3 ≤ 0 := by linarith
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht) this

lemma cutoff_deriv_zero_outside (v : ℝ) (hv : 2 ≤ |v|) : deriv cutoff v = 0 := by
  have hmin : IsLocalMin cutoff v := Filter.Eventually.of_forall (fun w => by
    rw [cutoff_eq_zero v hv]
    exact cutoff_nonneg w)
  exact hmin.deriv_eq_zero

noncomputable def graph (x : ℝ) : ℝ := Real.sqrt (1 + x ^ 2)
noncomputable def graphSlope (x : ℝ) : ℝ := x / graph x
noncomputable def speed (x : ℝ) : ℝ := 1 / (1 + x ^ 2)
noncomputable def coupling (x : ℝ) : ℝ := graphSlope x * speed x
noncomputable def longitudinal (x : ℝ) : ℝ :=
  (3 / 2 : ℝ) * Real.arctan x - x / (2 * (1 + x ^ 2))

lemma graph_pos (x : ℝ) : 0 < graph x := by
  apply Real.sqrt_pos.mpr
  positivity

lemma graph_sq (x : ℝ) : graph x ^ 2 = 1 + x ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma graph_hasDerivAt (x : ℝ) : HasDerivAt graph (graphSlope x) x := by
  have h := ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).pow 2)).sqrt
    (by positivity : 1 + x ^ 2 ≠ 0)
  convert h using 1 <;> try rfl
  simp [graph, graphSlope]
  ring

lemma graphSlope_bound (x : ℝ) : |graphSlope x| ≤ 1 := by
  rw [graphSlope, abs_div, abs_of_pos (graph_pos x), div_le_one (graph_pos x)]
  have hs := graph_sq x
  nlinarith [sq_abs x, graph_pos x, abs_nonneg x]

lemma speed_pos (x : ℝ) : 0 < speed x := by unfold speed; positivity
lemma speed_le_one (x : ℝ) : speed x ≤ 1 := by
  unfold speed
  exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg x])

lemma longitudinal_hasDerivAt (x : ℝ) :
    HasDerivAt longitudinal (speed x * (1 + graphSlope x ^ 2)) x := by
  have hd : 2 * (1 + x ^ 2) ≠ 0 := by positivity
  have h := ((Real.hasDerivAt_arctan x).const_mul (3 / 2 : ℝ)).sub
    ((hasDerivAt_id x).div (((hasDerivAt_id x).pow 2).const_add 1 |>.const_mul 2) hd)
  convert h using 1 <;> try rfl
  · dsimp [speed, graphSlope]
    have hg : graph x ≠ 0 := ne_of_gt (graph_pos x)
    have hx : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp
    nlinarith [graph_sq x]

lemma graph_ge_one (x : ℝ) : 1 ≤ graph x := by
  nlinarith [graph_sq x, graph_pos x, sq_nonneg x]

lemma graph_remainder_bounds (x d : ℝ) :
    0 ≤ graph (x + d) - graph x - graphSlope x * d ∧
    graph (x + d) - graph x - graphSlope x * d ≤ d ^ 2 / 2 := by
  let s := graph x
  let r := graph (x + d)
  have hs : s ^ 2 = 1 + x ^ 2 := graph_sq x
  have hr : r ^ 2 = 1 + (x + d) ^ 2 := graph_sq (x + d)
  have hsp : 0 < s := graph_pos x
  have hrp : 0 < r := graph_pos (x + d)
  have hsg : 1 ≤ s := graph_ge_one x
  have hi : (s * r) ^ 2 - (1 + x * (x + d)) ^ 2 = d ^ 2 := by
    rw [mul_pow, hs, hr]
    ring
  have hcs : 1 + x * (x + d) ≤ s * r := by
    by_cases hp : 0 ≤ 1 + x * (x + d)
    · nlinarith [mul_pos hsp hrp, sq_nonneg d]
    · nlinarith [mul_pos hsp hrp]
  have hd : s * graphSlope x = x := by
    dsimp [s, graphSlope]
    field_simp [ne_of_gt (graph_pos x)]
  have hm : s * (r - s - graphSlope x * d) = s * r - (1 + x * (x + d)) := by
    have hdd := congrArg (fun z : ℝ => z * d) hd
    nlinarith [hs, hdd]
  have hnonneg : 0 ≤ r - s - graphSlope x * d := by
    have hh : 0 ≤ s * (r - s - graphSlope x * d) := by rw [hm]; linarith
    exact nonneg_of_mul_nonneg_right hh hsp
  refine ⟨hnonneg, ?_⟩
  have hh : s * (r - s - graphSlope x * d) ≤ d ^ 2 / 2 := by
    rw [hm]
    nlinarith [sq_nonneg (s - r)]
  have hl : r - s - graphSlope x * d ≤ s * (r - s - graphSlope x * d) := by
    nlinarith
  exact hl.trans hh

lemma graph_remainder_pos (x d : ℝ) (hd : d ≠ 0) :
    0 < graph (x + d) - graph x - graphSlope x * d := by
  have hn := (graph_remainder_bounds x d).1
  have hsp := graph_pos x
  have hrp := graph_pos (x + d)
  have hs := graph_sq x
  have hr := graph_sq (x + d)
  have hm : graph x * graphSlope x = x := by
    unfold graphSlope
    field_simp [ne_of_gt hsp]
  by_contra hh
  have he : graph (x + d) - graph x - graphSlope x * d = 0 := by linarith
  have he' : graph x * graph (x + d) = 1 + x * (x + d) := by
    have hhprod := congrArg (fun z : ℝ => graph x * z) he
    have hmd := congrArg (fun z : ℝ => z * d) hm
    nlinarith [hhprod, hmd]
  have hi : (graph x * graph (x + d)) ^ 2 - (1 + x * (x + d)) ^ 2 = d ^ 2 := by
    rw [mul_pow, hs, hr]
    ring
  rw [he'] at hi
  nlinarith [sq_pos_of_ne_zero hd]

noncomputable def graphCurvature (x : ℝ) : ℝ := 1 / graph x ^ 3
noncomputable def speedDerivative (x : ℝ) : ℝ := -2 * x / (1 + x ^ 2) ^ 2
noncomputable def couplingDerivative (x : ℝ) : ℝ :=
  graphCurvature x * speed x + graphSlope x * speedDerivative x

lemma graphSlope_hasDerivAt (x : ℝ) : HasDerivAt graphSlope (graphCurvature x) x := by
  have h := (hasDerivAt_id x).div (graph_hasDerivAt x) (ne_of_gt (graph_pos x))
  convert h using 1 <;> try rfl
  dsimp [graphCurvature, graphSlope]
  have hp := ne_of_gt (graph_pos x)
  field_simp
  nlinarith [graph_sq x]

lemma graphCurvature_bound (x : ℝ) : |graphCurvature x| ≤ 1 := by
  have hp := graph_pos x
  unfold graphCurvature
  rw [abs_of_pos (by positivity : 0 < 1 / graph x ^ 3)]
  apply (div_le_one (by positivity)).mpr
  nlinarith [graph_ge_one x, sq_nonneg (graph x - 1)]

lemma speed_hasDerivAt (x : ℝ) : HasDerivAt speed (speedDerivative x) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).div
    ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).pow 2))
      (by change 1 + x ^ 2 ≠ 0; positivity)
  convert h using 1 <;> try rfl
  simp [speedDerivative]

lemma speedDerivative_bound (x : ℝ) : |speedDerivative x| ≤ 2 := by
  unfold speedDerivative
  rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ 2)]
  apply (div_le_iff₀ (by positivity)).mpr
  have hx : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  nlinarith [sq_nonneg (x ^ 2), sq_nonneg x]

lemma coupling_hasDerivAt (x : ℝ) : HasDerivAt coupling (couplingDerivative x) x :=
  (graphSlope_hasDerivAt x).mul (speed_hasDerivAt x)

lemma coupling_bound (x : ℝ) : |coupling x| ≤ 1 := by
  unfold coupling
  rw [abs_mul, abs_of_pos (speed_pos x)]
  exact (mul_le_mul_of_nonneg_right (graphSlope_bound x) (le_of_lt (speed_pos x))).trans
    (by simpa using speed_le_one x)

lemma couplingDerivative_bound (x : ℝ) : |couplingDerivative x| ≤ 3 := by
  unfold couplingDerivative
  calc
    |graphCurvature x * speed x + graphSlope x * speedDerivative x| ≤
        |graphCurvature x| * |speed x| + |graphSlope x| * |speedDerivative x| := by
      simpa only [abs_mul] using abs_add_le (graphCurvature x * speed x)
        (graphSlope x * speedDerivative x)
    _ ≤ 1 * 1 + 1 * 2 := by
      gcongr
      · exact graphCurvature_bound x
      · rw [abs_of_pos (speed_pos x)]; exact speed_le_one x
      · exact graphSlope_bound x
      · exact speedDerivative_bound x
    _ = 3 := by norm_num

lemma normal_repulsion_bound (x : ℝ) :
    1 ≤ 4 * (1 + graphSlope x ^ 2) - graphSlope x * couplingDerivative x := by
  have hm : graphSlope x * couplingDerivative x ≤ 3 := by
    calc
      graphSlope x * couplingDerivative x ≤ |graphSlope x * couplingDerivative x| := le_abs_self _
      _ = |graphSlope x| * |couplingDerivative x| := abs_mul _ _
      _ ≤ 1 * 3 := by gcongr; exact graphSlope_bound x; exact couplingDerivative_bound x
      _ = 3 := by norm_num
  nlinarith [sq_nonneg (graphSlope x)]

/-- The horizontal component of the flattened valley gradient is controlled by the
normal component away from the centerline. These hypotheses are scalar coefficient bounds. -/
lemma horizontal_normal_ratio (chi v w p bp u N eps : ℝ)
    (heps : 0 < eps) (hv : eps ≤ |v|) (hv2 : |v| ≤ 2)
    (hchi : 0 ≤ chi) (hp : |p| ≤ 1) (hbp : |bp| ≤ 3) (hu : |u| ≤ 1)
    (hN : chi * |v| + |w| ≤ |N|) :
    |chi * (u + (bp - 4 * p) * v) - p * w| ≤ (15 / eps + 1) * |N| := by
  have hb : |bp - 4 * p| ≤ 7 := by
    calc
      |bp - 4 * p| ≤ |bp| + |4 * p| := abs_sub _ _
      _ ≤ 3 + 4 * 1 := by rw [abs_mul]; norm_num; nlinarith
      _ = 7 := by norm_num
  have hinner : |u + (bp - 4 * p) * v| ≤ 15 := by
    calc
      |u + (bp - 4 * p) * v| ≤ |u| + |bp - 4 * p| * |v| := by
        simpa only [abs_mul] using abs_add_le u ((bp - 4 * p) * v)
      _ ≤ 1 + 7 * 2 := by gcongr
      _ = 15 := by norm_num
  have hx : |chi * (u + (bp - 4 * p) * v) - p * w| ≤ 15 * chi + |w| := by
    calc
      _ ≤ |chi| * |u + (bp - 4 * p) * v| + |p| * |w| := by
        simpa only [abs_mul] using abs_sub (chi * (u + (bp - 4 * p) * v)) (p * w)
      _ ≤ chi * 15 + 1 * |w| := by rw [abs_of_nonneg hchi]; gcongr
      _ = 15 * chi + |w| := by ring
  have hc : chi * eps ≤ |N| := by nlinarith [abs_nonneg w]
  have hw : |w| ≤ |N| := by nlinarith [abs_nonneg v]
  have hc' : chi ≤ |N| / eps := (le_div_iff₀ heps).mpr (by nlinarith)
  calc
    _ ≤ 15 * chi + |w| := hx
    _ ≤ 15 * (|N| / eps) + |N| := by gcongr
    _ = (15 / eps + 1) * |N| := by ring

lemma normal_component_control (chi a v w p : ℝ)
    (hchi : 0 ≤ chi) (ha : 1 ≤ a) (hv : v ≠ 0) (hw : 0 ≤ v * w) :
    chi * |v| + |w| ≤ |chi * a * v + (1 + p ^ 2) * w| := by
  rcases lt_or_gt_of_ne hv with hv | hv
  · have hwp : w ≤ 0 := by nlinarith
    have hn : chi * a * v + (1 + p ^ 2) * w ≤ 0 := by
      have hca : 0 ≤ chi * a := mul_nonneg hchi (by linarith)
      have ht : 0 ≤ 1 + p ^ 2 := by positivity
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hca (le_of_lt hv),
        mul_nonpos_of_nonneg_of_nonpos ht hwp]
    rw [abs_of_neg hv, abs_of_nonpos hwp, abs_of_nonpos hn]
    have hcv : 0 ≤ chi * (-v) := mul_nonneg hchi (by linarith)
    nlinarith [mul_nonneg (by linarith : 0 ≤ a - 1) hcv,
      mul_nonneg (sq_nonneg p) (by linarith : 0 ≤ -w)]
  · have hwp : 0 ≤ w := by nlinarith
    have hn : 0 ≤ chi * a * v + (1 + p ^ 2) * w := by positivity
    rw [abs_of_pos hv, abs_of_nonneg hwp, abs_of_nonneg hn]
    have hcv : 0 ≤ chi * v := mul_nonneg hchi (le_of_lt hv)
    nlinarith [mul_nonneg (by linarith : 0 ≤ a - 1) hcv,
      mul_nonneg (sq_nonneg p) hwp]

lemma abs_arctan_bound (x : ℝ) : |Real.arctan x| ≤ 2 := by
  apply abs_le.mpr
  constructor
  · linarith [Real.neg_pi_div_two_lt_arctan x, Real.pi_lt_four]
  · linarith [Real.arctan_lt_pi_div_two x, Real.pi_lt_four]

lemma abs_x_le_square (x : ℝ) : |x| ≤ 1 + x ^ 2 := by
  nlinarith [sq_abs x, sq_nonneg (|x| - 1)]

lemma longitudinal_bound (x : ℝ) : |longitudinal x| ≤ 4 := by
  have hden : 0 < 2 * (1 + x ^ 2) := by positivity
  have hrat : |x / (2 * (1 + x ^ 2))| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hden]
    apply (div_le_iff₀ hden).mpr
    nlinarith [abs_x_le_square x]
  calc
    _ ≤ |(3 / 2 : ℝ) * Real.arctan x| + |x / (2 * (1 + x ^ 2))| := abs_sub _ _
    _ ≤ (3 / 2 : ℝ) * 2 + 1 / 2 := by rw [abs_mul]; norm_num; nlinarith [abs_arctan_bound x]
    _ ≤ 4 := by norm_num

abbrev E2 := EuclideanSpace ℝ (Fin 2)
noncomputable def vec2 (x y : ℝ) : E2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]
@[simp] lemma vec2_zero (x y : ℝ) : vec2 x y 0 = x := rfl
@[simp] lemma vec2_one (x y : ℝ) : vec2 x y 1 = y := rfl

noncomputable def normal (x y : ℝ) : ℝ := y - graph x
noncomputable def innerPotential (x v : ℝ) : ℝ :=
  longitudinal x + coupling x * v + 2 * v ^ 2
noncomputable def potential (p : E2) : ℝ :=
  20 + cutoff (normal (p 0) (p 1)) * (innerPotential (p 0) (normal (p 0) (p 1)) - 20)
noncomputable def outwardTerm (x v : ℝ) : ℝ := deriv cutoff v * (innerPotential x v - 20)
noncomputable def horizontal (x y : ℝ) : ℝ :=
  let v := normal x y
  cutoff v * (speed x + (couplingDerivative x - 4 * graphSlope x) * v) -
    graphSlope x * outwardTerm x v
noncomputable def vertical (x y : ℝ) : ℝ :=
  let v := normal x y
  cutoff v * (coupling x + 4 * v) + outwardTerm x v
noncomputable def field (p : E2) : E2 := vec2 (horizontal (p 0) (p 1)) (vertical (p 0) (p 1))

lemma potential_hasGradient (p : E2) : HasGradientAt potential (field p) p := by
  let P (i : Fin 2) : E2 →L[ℝ] ℝ := EuclideanSpace.proj i
  have hP (i : Fin 2) : HasFDerivAt (fun q : E2 => q i) (P i) p := (P i).hasFDerivAt
  have hg := (graph_hasDerivAt (p 0)).comp_hasFDerivAt p (hP 0)
  have hv := (hP 1).sub hg
  have hF := (longitudinal_hasDerivAt (p 0)).comp_hasFDerivAt p (hP 0)
  have hb := (coupling_hasDerivAt (p 0)).comp_hasFDerivAt p (hP 0)
  have hQ := (hF.add (hb.mul hv)).add ((hv.pow 2).const_mul 2)
  have hcut : HasDerivAt cutoff (deriv cutoff (normal (p 0) (p 1))) (normal (p 0) (p 1)) :=
    (cutoff_hasDerivAt (normal (p 0) (p 1))).differentiableAt.hasDerivAt
  have hc := hcut.comp_hasFDerivAt p hv
  have h := (hc.mul (hQ.sub_const 20)).const_add 20
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1 <;> try rfl
  ext q
  simp [field, vec2, horizontal, vertical, outwardTerm, innerPotential, normal, P,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_succ,
    coupling]
  ring

lemma potential_gradient (p : E2) : gradient potential p = field p :=
  (potential_hasGradient p).gradient

lemma potential_differentiable : Differentiable ℝ potential :=
  fun p => (potential_hasGradient p).differentiableAt

lemma innerPotential_bound (x v : ℝ) (hv : |v| ≤ 2) : |innerPotential x v| ≤ 14 := by
  have hc : |coupling x * v| ≤ 2 := by rw [abs_mul]; nlinarith [coupling_bound x, abs_nonneg v]
  have hvs : v ^ 2 ≤ 4 := by
    have := mul_self_le_mul_self (abs_nonneg v) hv
    nlinarith [sq_abs v]
  unfold innerPotential
  calc
    |longitudinal x + coupling x * v + 2 * v ^ 2| ≤
      |longitudinal x| + |coupling x * v| + |2 * v ^ 2| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 14 := by rw [abs_of_nonneg (by positivity : 0 ≤ 2 * v ^ 2)]; nlinarith [longitudinal_bound x]

lemma innerPotential_gap (x v : ℝ) (hv : |v| ≤ 2) : innerPotential x v - 20 ≤ -6 := by
  linarith [(abs_le.mp (innerPotential_bound x v hv)).2]

lemma outwardTerm_sign (x v : ℝ) : 0 ≤ v * outwardTerm x v := by
  by_cases hv : |v| ≤ 2
  · have hgap := innerPotential_gap x v hv
    rcases le_total v 0 with h | h
    · have hd := cutoff_deriv_nonneg v h
      have hw : outwardTerm x v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd (by linarith)
      exact mul_nonneg_of_nonpos_of_nonpos h hw
    · have hd := cutoff_deriv_nonpos v h
      have hw : 0 ≤ outwardTerm x v := mul_nonneg_of_nonpos_of_nonpos hd (by linarith)
      exact mul_nonneg h hw
  · simp [outwardTerm, cutoff_deriv_zero_outside v (by linarith)]

lemma field_normal_identity (x y : ℝ) :
    vertical x y - graphSlope x * horizontal x y =
      cutoff (normal x y) *
        (4 * (1 + graphSlope x ^ 2) - graphSlope x * couplingDerivative x) * normal x y +
      (1 + graphSlope x ^ 2) * outwardTerm x (normal x y) := by
  simp only [horizontal, vertical, coupling]
  ring

lemma cutoff_deriv_zero_inside (v : ℝ) (hv : |v| ≤ 1) : deriv cutoff v = 0 := by
  have hmax : IsLocalMax cutoff v := Filter.Eventually.of_forall (fun w => by
    rw [cutoff_eq_one v hv]
    exact cutoff_le_one w)
  exact hmax.deriv_eq_zero

lemma cutoff_deriv_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ v : ℝ, |deriv cutoff v| ≤ D := by
  have hc : Continuous (deriv cutoff) := cutoff_smooth.continuous_deriv (by simp)
  obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Set.Icc (-2 : ℝ) 2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max D 0, le_max_right _ _, ?_⟩
  intro v
  by_cases hv : |v| ≤ 2
  · have h := hD v (abs_le.mp hv)
    have hb : |deriv cutoff v| ≤ D := by simpa only [Real.norm_eq_abs] using h
    exact hb.trans (le_max_left _ _)
  · rw [cutoff_deriv_zero_outside v (by linarith), abs_zero]
    exact le_max_right _ _

lemma outwardTerm_bound (D : ℝ) (hD : 0 ≤ D) (hderiv : ∀ v, |deriv cutoff v| ≤ D)
    (x v : ℝ) : |outwardTerm x v| ≤ 34 * D := by
  by_cases hv : |v| ≤ 2
  · have hgap : |innerPotential x v - 20| ≤ 34 :=
      (abs_sub _ _).trans (by norm_num; linarith [innerPotential_bound x v hv])
    unfold outwardTerm
    rw [abs_mul]
    nlinarith [hderiv v, abs_nonneg (deriv cutoff v), abs_nonneg (innerPotential x v - 20)]
  · simp [outwardTerm, cutoff_deriv_zero_outside v (by linarith), hD]

lemma field_flat (x y : ℝ) (hv : 2 ≤ |normal x y|) : horizontal x y = 0 ∧ vertical x y = 0 := by
  simp [horizontal, vertical, cutoff_eq_zero _ hv, outwardTerm, cutoff_deriv_zero_outside _ hv]

lemma field_on_graph (x : ℝ) :
    horizontal x (graph x) = speed x ∧ vertical x (graph x) = graphSlope x * speed x := by
  have hc : cutoff 0 = 1 := cutoff_eq_one 0 (by norm_num)
  have hd : deriv cutoff 0 = 0 := cutoff_deriv_zero_inside 0 (by norm_num)
  simp [horizontal, vertical, normal, outwardTerm, hc, hd, coupling]

lemma field_normal_sign (x y : ℝ) :
    0 ≤ normal x y * (vertical x y - graphSlope x * horizontal x y) := by
  rw [field_normal_identity]
  have hn := normal_repulsion_bound x
  have hw := outwardTerm_sign x (normal x y)
  have hchi := cutoff_nonneg (normal x y)
  have hs := sq_nonneg (normal x y)
  have hA : 0 ≤ cutoff (normal x y) *
      (4 * (1 + graphSlope x ^ 2) - graphSlope x * couplingDerivative x) :=
    mul_nonneg hchi (by linarith)
  have h1 := mul_nonneg hA hs
  have h2 := mul_nonneg (show 0 ≤ 1 + graphSlope x ^ 2 by positivity) hw
  nlinarith only [h1, h2]

lemma field_ratio (eps : ℝ) (heps : 0 < eps) (x y : ℝ) (hv : eps ≤ |normal x y|) :
    |horizontal x y| ≤ (15 / eps + 1) * |vertical x y - graphSlope x * horizontal x y| := by
  by_cases hv2 : |normal x y| ≤ 2
  · have hN := normal_component_control (cutoff (normal x y))
      (4 * (1 + graphSlope x ^ 2) - graphSlope x * couplingDerivative x)
      (normal x y) (outwardTerm x (normal x y)) (graphSlope x)
      (cutoff_nonneg _) (normal_repulsion_bound x)
      (by intro hz; rw [hz, abs_zero] at hv; linarith) (outwardTerm_sign _ _)
    rw [← field_normal_identity x y] at hN
    exact horizontal_normal_ratio (cutoff (normal x y)) (normal x y)
      (outwardTerm x (normal x y)) (graphSlope x) (couplingDerivative x) (speed x)
      (vertical x y - graphSlope x * horizontal x y) eps heps hv hv2
      (cutoff_nonneg _) (graphSlope_bound x) (couplingDerivative_bound x)
      (by rw [abs_of_pos (speed_pos x)]; exact speed_le_one x) hN
  · obtain ⟨hX, hY⟩ := field_flat x y (by linarith)
    simp [hX, hY]

lemma field_bounded : ∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ, |horizontal x y| ≤ K ∧ |vertical x y| ≤ K := by
  obtain ⟨D, hD, hd⟩ := cutoff_deriv_bound
  refine ⟨15 + 34 * D, by positivity, ?_⟩
  intro x y
  by_cases hv : |normal x y| ≤ 2
  · have hw := outwardTerm_bound D hD hd x (normal x y)
    have hchi := cutoff_nonneg (normal x y)
    have hchile := cutoff_le_one (normal x y)
    have hb : |couplingDerivative x - 4 * graphSlope x| ≤ 7 := by
      calc
        _ ≤ |couplingDerivative x| + |4 * graphSlope x| := abs_sub _ _
        _ ≤ 7 := by rw [abs_mul]; norm_num; nlinarith [couplingDerivative_bound x, graphSlope_bound x]
    have hinner : |speed x + (couplingDerivative x - 4 * graphSlope x) * normal x y| ≤ 15 := by
      calc
        _ ≤ |speed x| + |couplingDerivative x - 4 * graphSlope x| * |normal x y| := by
          simpa only [abs_mul] using abs_add_le (speed x) ((couplingDerivative x - 4 * graphSlope x) * normal x y)
        _ ≤ 15 := by rw [abs_of_pos (speed_pos x)]; nlinarith [speed_le_one x, abs_nonneg (normal x y)]
    constructor
    · unfold horizontal
      calc
        _ ≤ |cutoff (normal x y)| * |speed x + (couplingDerivative x - 4 * graphSlope x) * normal x y| +
            |graphSlope x| * |outwardTerm x (normal x y)| := by
          simpa only [abs_mul] using abs_sub
            (cutoff (normal x y) * (speed x + (couplingDerivative x - 4 * graphSlope x) * normal x y))
            (graphSlope x * outwardTerm x (normal x y))
        _ ≤ 15 + 34 * D := by
          rw [abs_of_nonneg hchi]
          nlinarith [graphSlope_bound x, abs_nonneg (outwardTerm x (normal x y)), abs_nonneg (graphSlope x)]
    · unfold vertical
      have ht : |coupling x + 4 * normal x y| ≤ 9 := by
        calc
          _ ≤ |coupling x| + |4 * normal x y| := abs_add_le _ _
          _ ≤ 9 := by rw [abs_mul]; norm_num; nlinarith [coupling_bound x]
      calc
        _ ≤ |cutoff (normal x y)| * |coupling x + 4 * normal x y| + |outwardTerm x (normal x y)| := by
          simpa only [abs_mul] using abs_add_le (cutoff (normal x y) * (coupling x + 4 * normal x y))
            (outwardTerm x (normal x y))
        _ ≤ 15 + 34 * D := by rw [abs_of_nonneg hchi]; nlinarith
  · obtain ⟨hX, hY⟩ := field_flat x y (by linarith)
    simp [hX, hY]
    positivity

lemma graph_norm (x : ℝ) : ‖vec2 x 1‖ = graph x := by
  simp [EuclideanSpace.norm_eq, vec2, graph, Fin.sum_univ_succ, sq_abs, add_comm]

lemma graph_lipschitz (x y : ℝ) : |graph x - graph y| ≤ |x - y| := by
  have h := abs_norm_sub_norm_le (vec2 x 1) (vec2 y 1)
  rw [graph_norm x, graph_norm y] at h
  have he : vec2 x 1 - vec2 y 1 = vec2 (x - y) 0 := by ext i; fin_cases i <;> simp
  rw [he] at h
  have hn : ‖vec2 (x - y) 0‖ = |x - y| := by
    simp [EuclideanSpace.norm_eq, vec2, Fin.sum_univ_succ, Real.sqrt_sq_eq_abs]
  rwa [hn] at h

lemma graph_growth_bound (x : ℝ) : |graph x| ≤ 1 + |x| := by
  have h := graph_lipschitz x 0
  have hg : graph 0 = 1 := by norm_num [graph]
  rw [hg, sub_zero] at h
  rw [abs_of_pos (graph_pos x)]
  linarith [(abs_le.mp h).2]

end OMA.EulerValleyPreparation

open Set Metric
open scoped Manifold NNReal

namespace OMA.ODEPreparation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma bounded_lipschitz_uniform_local {v : E → E} {K M : ℝ≥0}
    (hv : LipschitzWith K v) (hb : ∀ x, ‖v x‖ ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : E, ∃ γ : ℝ → E,
      γ 0 = x ∧ ∀ t ∈ Ioo (-ε) ε, HasDerivAt γ (v (γ t)) t := by
  let ε : ℝ := 1 / ((M : ℝ) + 1)
  have hε : 0 < ε := one_div_pos.mpr (by positivity)
  refine ⟨ε, hε, fun x => ?_⟩
  let t₀ : Icc (-ε) ε := ⟨0, by constructor <;> linarith⟩
  have hp : IsPicardLindelof (fun (_ : ℝ) => v) t₀ x 1 0 M K := by
    constructor
    · intro t ht
      exact hv.lipschitzOnWith
    · intro y hy
      exact continuousOn_const
    · intro t ht y hy
      exact hb y
    · dsimp [t₀]
      simp only [sub_zero, zero_sub, neg_neg, max_self, sub_zero]
      dsimp [ε]
      rw [mul_one_div]
      exact (div_le_one (by positivity : 0 < (M : ℝ) + 1)).mpr (by linarith)
  obtain ⟨γ, hγ0, hγ⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨γ, hγ0, fun t ht => ?_⟩
  exact (hγ t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
lemma bounded_lipschitz_complete {v : E → E} {K M : ℝ≥0}
    (hv : ContDiff ℝ 1 v) (hK : LipschitzWith K v) (hM : ∀ x, ‖v x‖ ≤ M)
    (x : E) : ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t, HasDerivAt γ (v (γ t)) t := by
  have hsection : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent 1
      (fun y : E => (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) := by
    exact contMDiff_vectorSpace_iff_contDiff.mpr hv
  obtain ⟨ε, hε, hlocal⟩ := bounded_lipschitz_uniform_local hK hM
  have hlocal' : ∀ y : E, ∃ γ : ℝ → E, γ 0 = y ∧
      IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ v (Ioo (-ε) ε) := by
    intro y
    obtain ⟨γ, hγ0, hγ⟩ := hlocal y
    refine ⟨γ, hγ0, fun t ht => ?_⟩
    exact (hasMFDerivAt_iff_hasFDerivAt.mpr (hγ t ht).hasFDerivAt).hasMFDerivWithinAt
  obtain ⟨γ, hγ0, hγ⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn hsection hε hlocal' x
  refine ⟨γ, hγ0, fun t => ?_⟩
  exact hasDerivAt_iff_hasFDerivAt.mpr (hasMFDerivAt_iff_hasFDerivAt.mp (hγ t))
lemma compact_support_complete {v : E → E}
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v)
    (x : E) : ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t, HasDerivAt γ (v (γ t)) t := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hv (by norm_num)
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hv.continuous
  let M : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  exact bounded_lipschitz_complete (M := M) hv hK
    (fun y => (hB y).trans (le_max_left B 0)) x
end OMA.ODEPreparation

open scoped ContDiff
namespace OMA.ScalarEscapePreparation
noncomputable def speed (x : ℝ) : ℝ := 1/(1+x^2)
lemma speed_hasDerivAt (x : ℝ) : HasDerivAt speed (-(2*x)/(1+x^2)^2) x := by
  convert! (((hasDerivAt_const x (1:ℝ)).add ((hasDerivAt_id x).pow 2)).inv (by positivity : (1:ℝ)+x^2≠0)) using 1
  · funext y
    simp [speed]
  · simp
lemma speed_contDiff : ContDiff ℝ 1 speed := by
  apply ContDiff.div contDiff_const
  · fun_prop
  · intro x; positivity
lemma norm_speed_deriv (x : ℝ) : ‖-(2*x)/(1+x^2)^2‖ ≤ 2 := by
  have hden : 0 < 1+x^2 := by positivity
  rw [norm_div, norm_neg, norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<2),
    Real.norm_eq_abs, norm_pow, Real.norm_eq_abs, abs_of_pos hden]
  apply (div_le_iff₀ (sq_pos_of_pos hden)).mpr
  have hx : |x| ≤ 1+x^2 := by nlinarith [sq_nonneg (|x|-1),sq_abs x]
  nlinarith [sq_nonneg x, sq_nonneg (x^2)]
lemma speed_lipschitz : LipschitzWith 2 speed := by
  apply lipschitzWith_of_nnnorm_deriv_le
  · exact fun x => (speed_hasDerivAt x).differentiableAt
  · intro x
    change ‖deriv speed x‖ ≤ (2:ℝ)
    rw [(speed_hasDerivAt x).deriv]
    exact norm_speed_deriv x
lemma exists_global_speed_solution : ∃ x : ℝ → ℝ, x 0=0 ∧
    ∀ t, HasDerivAt x (1/(1+(x t)^2)) t := by
  apply OMA.ODEPreparation.bounded_lipschitz_complete speed_contDiff speed_lipschitz (M := 1)
  intro x
  simp only [speed, norm_div, norm_one, Real.norm_eq_abs, abs_of_pos (by positivity : 0<1+x^2)]
  exact (div_le_one (by positivity : (0:ℝ)<1+x^2)).mpr (by nlinarith [sq_nonneg x])
lemma solution_clock (x : ℝ → ℝ) (hx0 : x 0=0)
    (hx : ∀ t, HasDerivAt x (1/(1+(x t)^2)) t) :
    ∀ t, x t+(x t)^3/3=t := by
  let H : ℝ → ℝ := fun t => x t+(x t)^3/3-t
  have hH : ∀ t, HasDerivAt H 0 t := by
    intro t
    convert! ((hx t).add (((hx t).pow 3).div_const 3)).sub (hasDerivAt_id t) using 1
    have hden : 1+(x t)^2≠0 := by positivity
    field_simp
    ring
  intro t
  have hh := is_const_of_deriv_eq_zero (fun t => (hH t).differentiableAt)
    (fun t => (hH t).deriv) t 0
  dsimp [H] at hh
  rw [hx0] at hh
  linarith

lemma clock_strictMono : StrictMono (fun x : ℝ => x+x^3/3) := by
  apply strictMono_of_deriv_pos
  intro x
  have hd : HasDerivAt (fun x : ℝ => x+x^3/3) (1+x^2) x := by
    convert! (hasDerivAt_id x).add (((hasDerivAt_id x).pow 3).div_const 3) using 1 <;> simp <;> ring
  rw [hd.deriv]
  positivity

lemma solution_unbounded (x : ℝ → ℝ) (hx0 : x 0=0)
    (hx : ∀ t, HasDerivAt x (1/(1+(x t)^2)) t) :
    ∀ R : ℝ, ∃ t : ℝ, 0 ≤ t ∧ R < x t := by
  intro R
  let t : ℝ := max 0 (R+R^3/3)+1
  refine ⟨t, by dsimp [t]; positivity, ?_⟩
  apply clock_strictMono.lt_iff_lt.mp
  rw [solution_clock x hx0 hx t]
  dsimp [t]
  exact lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)

lemma exists_unbounded_solution : ∃ x : ℝ → ℝ, x 0=0 ∧
    (∀ t, HasDerivAt x (1/(1+(x t)^2)) t) ∧
    ∀ R : ℝ, ∃ t : ℝ, 0 ≤ t ∧ R<x t := by
  obtain ⟨x,hx0,hx⟩ := exists_global_speed_solution
  exact ⟨x,hx0,hx,solution_unbounded x hx0 hx⟩
end OMA.ScalarEscapePreparation

namespace OMA.EulerValleyPreparation

lemma exists_unbounded_gradient_solution :
    ∃ gamma : ℝ → E2,
      (∀ t : ℝ, HasDerivAt gamma (gradient potential (gamma t)) t) ∧
      ∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ M < ‖gamma t‖ := by
  obtain ⟨x, hx0, hx, hxu⟩ := OMA.ScalarEscapePreparation.exists_unbounded_solution
  let gamma : ℝ → E2 := fun t => vec2 (x t) (graph (x t))
  have hd : ∀ t, HasDerivAt gamma (gradient potential (gamma t)) t := by
    intro t
    have hp : HasDerivAt (fun s : ℝ => ![x s, graph (x s)])
        ![speed (x t), graphSlope (x t) * speed (x t)] t := by
      apply hasDerivAt_pi.mpr
      intro i
      fin_cases i
      · simpa [speed] using hx t
      · convert (graph_hasDerivAt (x t)).comp t (hx t) using 1 <;> try rfl
    have hgamma := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hp
    rw [potential_gradient]
    have he : field (gamma t) = vec2 (speed (x t)) (graphSlope (x t) * speed (x t)) := by
      simp only [field, gamma, vec2_zero, vec2_one]
      rw [(field_on_graph (x t)).1, (field_on_graph (x t)).2]
    rw [he]
    exact hgamma
  refine ⟨gamma, hd, ?_⟩
  intro M
  obtain ⟨t, ht, hMt⟩ := hxu M
  refine ⟨t, ht, ?_⟩
  have hn := PiLp.norm_apply_le (gamma t) 0
  change |x t| ≤ ‖gamma t‖ at hn
  linarith [le_abs_self (x t)]

end OMA.EulerValleyPreparation

open Set
namespace OMA.EulerTrapPreparation

lemma bounded_of_flat_outside (v : ℕ → ℝ) (B : ℝ) (hB : 0≤B)
    (hflat : ∀ n, 2≤|v n| → v (n+1)=v n)
    (hstep : ∀ n, |v (n+1)-v n|≤B) :
    ∀ n, |v n| ≤ max (|v 0|) (2+B) := by
  intro n
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    by_cases hn : 2≤|v n|
    · rw [hflat n hn]; exact ih
    · have ht := abs_add_le (v (n+1)-v n) (v n)
      have hs := hstep n
      rw [sub_add_cancel] at ht
      exact (by linarith : |v (n+1)|≤2+B).trans (le_max_right _ _)

lemma horizontal_bound_decreasing (x v : ℕ → ℝ) (C M : ℝ) (hC : 0≤C)
    (hM : ∀ n, |v n|≤M) (hv : ∀ n, v (n+1)≤v n)
    (hx : ∀ n, |x (n+1)-x n|≤C*(v n-v (n+1))) :
    ∀ n, |x n|≤|x 0|+C*(v 0+M) := by
  have ht : ∀ n, |x n-x 0|≤C*(v 0-v n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := abs_add_le (x (n+1)-x n) (x n-x 0)
      rw [sub_add_sub_cancel] at hh
      have hs := hx n
      nlinarith
  intro n
  have hh := abs_add_le (x n-x 0) (x 0)
  rw [sub_add_cancel] at hh
  have hlow := (abs_le.mp (hM n)).1
  have htel := ht n
  nlinarith

lemma horizontal_bound_increasing (x v : ℕ → ℝ) (C M : ℝ) (hC : 0≤C)
    (hM : ∀ n, |v n|≤M) (hv : ∀ n, v n≤v (n+1))
    (hx : ∀ n, |x (n+1)-x n|≤C*(v (n+1)-v n)) :
    ∀ n, |x n|≤|x 0|+C*(M-v 0) := by
  have ht : ∀ n, |x n-x 0|≤C*(v n-v 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := abs_add_le (x (n+1)-x n) (x n-x 0)
      rw [sub_add_sub_cancel] at hh
      have hs := hx n
      nlinarith
  intro n
  have hh := abs_add_le (x n-x 0) (x 0)
  rw [sub_add_cancel] at hh
  have hupp := (abs_le.mp (hM n)).2
  have htel := ht n
  nlinarith

lemma positive_step (h K C X N R : ℝ) (hh : 0≤h) (hK : 0≤K) (hC : 0≤C)
    (hsmall : h*K*C≤1) (hN : 0≤N) (hX : |X|≤K) (hratio : |X|≤C*N)
    (hR : R≤h^2*X^2/2) :
    h*N/2≤h*N-R ∧ |h*X|≤2*C*(h*N-R) := by
  have hsq : X^2≤K*C*N := by
    have hh := mul_le_mul hX hratio (abs_nonneg X) hK
    nlinarith [sq_abs X]
  have hr : R≤h*N/2 := by
    have ha := mul_le_mul_of_nonneg_left hsq (sq_nonneg h)
    have hb := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hh hN)
    nlinarith
  constructor
  · linarith
  · rw [abs_mul, abs_of_nonneg hh]
    have hx := mul_le_mul_of_nonneg_left hratio hh
    nlinarith

lemma negative_orbit_bound (x v X N R : ℕ → ℝ) (h C M : ℝ)
    (hh : 0≤h) (hC : 0≤C) (hv0 : v 0<0) (hM : ∀ n, |v n|≤M)
    (hrecx : ∀ n, x (n+1)=x n+h*X n)
    (hrecv : ∀ n, v (n+1)=v n+h*N n-R n)
    (hR : ∀ n, 0≤R n) (hN : ∀ n, v n<0 → N n≤0)
    (hratio : ∀ n, v n≤v 0 → |X n|≤C*|N n|) :
    ∀ n, |x n|≤|x 0|+C*(v 0+M) := by
  have hv : ∀ n, v n≤v 0 ∧ v (n+1)≤v n := by
    intro n
    induction n with
    | zero =>
      refine ⟨le_rfl,?_⟩
      rw [hrecv]
      have hn := hN 0 hv0
      have hr := hR 0
      have hhN := mul_nonpos_of_nonneg_of_nonpos hh hn
      linarith
    | succ n ih =>
      have hnle := ih.2.trans ih.1
      refine ⟨hnle,?_⟩
      rw [hrecv]
      have hn := hN (n+1) (hnle.trans_lt hv0)
      have hr := hR (n+1)
      have hhN := mul_nonpos_of_nonneg_of_nonpos hh hn
      linarith
  apply horizontal_bound_decreasing x v C M hC hM (fun n => (hv n).2)
  intro n
  have hn := hN n ((hv n).1.trans_lt hv0)
  have hr := hratio n (hv n).1
  rw [hrecx, add_sub_cancel_left, abs_mul, abs_of_nonneg hh]
  rw [abs_of_nonpos hn] at hr
  rw [hrecv]
  have hprod := mul_le_mul_of_nonneg_left hr hh
  have hnonneg := mul_nonneg hC (hR n)
  nlinarith

lemma positive_orbit_bound (x v X N R : ℕ → ℝ) (h K C M : ℝ)
    (hh : 0≤h) (hK : 0≤K) (hC : 0≤C) (hsmall : h*K*C≤1)
    (hv0 : 0<v 0) (hM : ∀ n, |v n|≤M)
    (hrecx : ∀ n, x (n+1)=x n+h*X n)
    (hrecv : ∀ n, v (n+1)=v n+h*N n-R n)
    (hX : ∀ n, |X n|≤K) (hR : ∀ n, R n≤h^2*(X n)^2/2)
    (hN : ∀ n, 0<v n → 0≤N n)
    (hratio : ∀ n, v 0≤v n → |X n|≤C*|N n|) :
    ∀ n, |x n|≤|x 0|+2*C*(M-v 0) := by
  have hstep : ∀ n, v 0≤v n →
      v n≤v (n+1) ∧ |x (n+1)-x n|≤2*C*(v (n+1)-v n) := by
    intro n hn
    have hnonneg := hN n (hv0.trans_le hn)
    have hrat := hratio n hn
    rw [abs_of_nonneg hnonneg] at hrat
    have hp := positive_step h K C (X n) (N n) (R n) hh hK hC hsmall hnonneg (hX n) hrat (hR n)
    rw [hrecv,hrecx,add_sub_cancel_left]
    constructor
    · nlinarith [mul_nonneg hh hnonneg]
    · convert hp.2 using 1 <;> ring
  have hv : ∀ n, v 0≤v n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (hstep n ih).1
  apply horizontal_bound_increasing x v (2*C) M (by positivity) hM (fun n => (hstep n (hv n)).1)
  exact fun n => (hstep n (hv n)).2

lemma recurrence_bounded (x v X N R : ℕ → ℝ) (h K : ℝ)
    (hh : 0<h) (hK : 0≤K)
    (hrecx : ∀ n, x (n+1)=x n+h*X n)
    (hrecv : ∀ n, v (n+1)=v n+h*N n-R n)
    (hX : ∀ n, |X n|≤K) (hNbound : ∀ n, |N n|≤2*K)
    (hR : ∀ n, 0≤R n ∧ R n≤h^2*(X n)^2/2)
    (hflat : ∀ n, 2≤|v n| → v (n+1)=v n)
    (hsign : ∀ n, 0≤v n*N n)
    (hzero : ∀ n, v n=0 → N n=0 ∧ 0<R n)
    (hratio : ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧
      ∀ n, ε≤|v n| → |X n|≤C*|N n|)
    (hpositive : 0<v 0 → ∃ C : ℝ, 0<C ∧ h*K*C≤1 ∧
      ∀ n, v 0≤|v n| → |X n|≤C*|N n|) :
    ∃ Bx Bv : ℝ, ∀ n, |x n|≤Bx ∧ |v n|≤Bv := by
  let M : ℝ := max |v 0| (2+(2*h*K+h^2*K^2/2))
  have hM : ∀ n, |v n|≤M := by
    apply bounded_of_flat_outside v (2*h*K+h^2*K^2/2) (by positivity) hflat
    intro n
    rw [hrecv]
    have ha := abs_sub (h*N n) (R n)
    rw [abs_mul,abs_of_pos hh,abs_of_nonneg (hR n).1] at ha
    have hx2 : (X n)^2≤K^2 := by nlinarith [sq_abs (X n), hX n, abs_nonneg (X n)]
    have hb := hNbound n
    have hr := (hR n).2
    have hm := mul_le_mul_of_nonneg_left hx2 (sq_nonneg h)
    have hn := mul_le_mul_of_nonneg_left hb hh.le
    have heq : v n+h*N n-R n-v n=h*N n-R n := by ring
    rw [heq]
    nlinarith
  have hneg : ∀ n, v n<0 → N n≤0 := by
    intro n hn
    have hs := hsign n
    nlinarith
  have hpos : ∀ n, 0<v n → 0≤N n := by
    intro n hn
    have hs := hsign n
    nlinarith
  have hxb : ∃ Bx : ℝ, ∀ n, |x n|≤Bx := by
    rcases lt_trichotomy (v 0) 0 with hv0|hv0|hv0
    · obtain ⟨C,hC,hbound⟩ := hratio (-v 0) (by linarith)
      refine ⟨|x 0|+C*(v 0+M),?_⟩
      apply negative_orbit_bound x v X N R h C M hh.le hC.le hv0 hM hrecx hrecv
        (fun n => (hR n).1) hneg
      intro n hn
      apply hbound n
      rw [abs_of_neg (hn.trans_lt hv0)]
      linarith
    · have h0 := hzero 0 hv0
      have hv1 : v 1<0 := by
        have hh0 := hrecv 0
        rw [hv0,h0.1] at hh0
        simpa only [Nat.zero_add,zero_add,mul_zero,sub_zero] using (show v (0+1)<0 by linarith)
      obtain ⟨C,hC,hbound⟩ := hratio (-v 1) (by linarith)
      let B : ℝ := |x 1|+C*(v 1+M)
      have htail : ∀ n, |x (n+1)|≤B := by
        apply negative_orbit_bound (fun n => x (n+1)) (fun n => v (n+1))
          (fun n => X (n+1)) (fun n => N (n+1)) (fun n => R (n+1))
          h C M hh.le hC.le hv1 (fun n => hM (n+1))
          (fun n => hrecx (n+1)) (fun n => hrecv (n+1))
          (fun n => (hR (n+1)).1) (fun n => hneg (n+1))
        intro n hn
        apply hbound (n+1)
        rw [abs_of_neg (hn.trans_lt hv1)]
        linarith
      refine ⟨max (|x 0|) B,?_⟩
      intro n
      cases n with
      | zero => exact le_max_left _ _
      | succ n => exact (htail n).trans (le_max_right _ _)
    · obtain ⟨C,hC,hsmall,hbound⟩ := hpositive hv0
      refine ⟨|x 0|+2*C*(M-v 0),?_⟩
      apply positive_orbit_bound x v X N R h K C M hh.le hK hC.le hsmall hv0 hM
        hrecx hrecv hX (fun n => (hR n).2) hpos
      intro n hn
      apply hbound n
      rw [abs_of_pos (hv0.trans_le hn)]
      exact hn
  obtain ⟨Bx,hBx⟩ := hxb
  exact ⟨Bx,M,fun n => ⟨hBx n,hM n⟩⟩

end OMA.EulerTrapPreparation

namespace OMA.EulerValleyPreparation

noncomputable def step (h : ℝ) (p : E2) : E2 := p + h • gradient potential p

lemma euler_bounded (p0 : E2) :
    ∃ h0 : ℝ, 0 < h0 ∧ ∀ h : ℝ, 0 < h → h ≤ h0 →
      ∃ M : ℝ, ∀ n : ℕ, ‖(step h)^[n] p0‖ ≤ M := by
  obtain ⟨K, hK, hb⟩ := field_bounded
  let v0 := normal (p0 0) (p0 1)
  let C0 := 15 / |v0| + 1
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  have hden : 0 < K * C0 + 1 := by positivity
  refine ⟨1 / (K * C0 + 1), by positivity, ?_⟩
  intro h hh hsmall
  let w : ℕ → E2 := fun n => (step h)^[n] p0
  let x : ℕ → ℝ := fun n => w n 0
  let y : ℕ → ℝ := fun n => w n 1
  let v : ℕ → ℝ := fun n => normal (x n) (y n)
  let X : ℕ → ℝ := fun n => horizontal (x n) (y n)
  let Y : ℕ → ℝ := fun n => vertical (x n) (y n)
  let N : ℕ → ℝ := fun n => Y n - graphSlope (x n) * X n
  let R : ℕ → ℝ := fun n => graph (x n + h * X n) - graph (x n) - graphSlope (x n) * (h * X n)
  have hrecx (n : ℕ) : x (n + 1) = x n + h * X n := by
    simp [x, X, y, w, Function.iterate_succ_apply', step, potential_gradient, field]
  have hrecy (n : ℕ) : y (n + 1) = y n + h * Y n := by
    simp [x, Y, y, w, Function.iterate_succ_apply', step, potential_gradient, field]
  have hrecv (n : ℕ) : v (n + 1) = v n + h * N n - R n := by
    dsimp [v, normal, N, R]
    rw [hrecx, hrecy]
    ring
  have hX (n : ℕ) : |X n| ≤ K := (hb (x n) (y n)).1
  have hNb (n : ℕ) : |N n| ≤ 2 * K := by
    dsimp [N]
    calc
      _ ≤ |Y n| + |graphSlope (x n)| * |X n| := by simpa only [abs_mul] using abs_sub (Y n) (graphSlope (x n) * X n)
      _ ≤ 2 * K := by nlinarith [graphSlope_bound (x n), hX n, (hb (x n) (y n)).2, abs_nonneg (X n)]
  have hR (n : ℕ) : 0 ≤ R n ∧ R n ≤ h ^ 2 * (X n) ^ 2 / 2 := by
    have hr := graph_remainder_bounds (x n) (h * X n)
    simpa only [R, mul_pow] using hr
  have hflat (n : ℕ) (hn : 2 ≤ |v n|) : v (n + 1) = v n := by
    obtain ⟨hxx, hyy⟩ := field_flat (x n) (y n) hn
    dsimp [v]
    rw [hrecx, hrecy]
    change normal (x n + h * horizontal (x n) (y n)) (y n + h * vertical (x n) (y n)) = _
    simp [hxx, hyy]
  have hsign (n : ℕ) : 0 ≤ v n * N n := field_normal_sign (x n) (y n)
  have hzero (n : ℕ) (hn : v n = 0) : N n = 0 ∧ 0 < R n := by
    have hy : y n = graph (x n) := by change y n - graph (x n) = 0 at hn; linarith
    have hfield := field_on_graph (x n)
    have hxn : X n = speed (x n) := by dsimp [X]; rw [hy]; exact hfield.1
    constructor
    · dsimp [N, Y, X]
      rw [hy, hfield.1, hfield.2]
      ring
    · exact graph_remainder_pos (x n) (h * X n) (ne_of_gt (mul_pos hh (by rw [hxn]; exact speed_pos _)))
  have hratio (eps : ℝ) (heps : 0 < eps) : ∃ C : ℝ, 0 < C ∧
      ∀ n, eps ≤ |v n| → |X n| ≤ C * |N n| := by
    refine ⟨15 / eps + 1, by positivity, ?_⟩
    intro n hn
    exact field_ratio eps heps (x n) (y n) hn
  have hpositive (hvpos : 0 < v 0) : ∃ C : ℝ, 0 < C ∧ h * K * C ≤ 1 ∧
      ∀ n, v 0 ≤ |v n| → |X n| ≤ C * |N n| := by
    refine ⟨C0, hC0, ?_, ?_⟩
    · have hs := (le_div_iff₀ hden).mp hsmall
      nlinarith
    · intro n hn
      have he : |v0| = v 0 := by
        change |v 0| = v 0
        exact abs_of_pos hvpos
      dsimp [C0]
      rw [he]
      exact field_ratio (v 0) hvpos (x n) (y n) hn
  obtain ⟨Bx, Bv, hbounds⟩ := OMA.EulerTrapPreparation.recurrence_bounded x v X N R h K
    hh hK.le hrecx hrecv hX hNb hR hflat hsign hzero hratio hpositive
  have hYbound (n : ℕ) : |y n| ≤ Bv + 1 + Bx := by
    have he : y n = v n + graph (x n) := by dsimp [v, normal]; ring
    rw [he]
    exact (abs_add_le _ _).trans (by nlinarith [(hbounds n).1, (hbounds n).2, graph_growth_bound (x n)])
  refine ⟨Bx + (Bv + 1 + Bx), ?_⟩
  intro n
  have he : w n = vec2 (x n) (y n) := by ext i; fin_cases i <;> rfl
  have hn : ‖vec2 (x n) (y n)‖ ≤ |x n| + |y n| := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_succ, vec2_zero, vec2_one, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, Real.norm_eq_abs]
    change Real.sqrt (|x n| ^ 2 + |y n| ^ 2) ≤ |x n| + |y n|
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [sq_abs (x n), sq_abs (y n), mul_nonneg (abs_nonneg (x n)) (abs_nonneg (y n))]
  change ‖w n‖ ≤ _
  rw [he]
  exact hn.trans (add_le_add (hbounds n).1 (hYbound n))

end OMA.EulerValleyPreparation


theorem OMA.solution : type_of% @OMA.S_mo_429676.main := by
  refine ⟨2, by decide, OMA.EulerValleyPreparation.potential,
    OMA.EulerValleyPreparation.potential_differentiable, ?_, ?_⟩
  · obtain ⟨gamma, hd, hu⟩ := OMA.EulerValleyPreparation.exists_unbounded_gradient_solution
    exact ⟨gamma, fun t _ => (hd t).hasDerivWithinAt, hu⟩
  · intro p0
    have he (h : ℝ) : OMA.EulerValleyPreparation.step h =
        OMA.S_mo_429676.eulerStep OMA.EulerValleyPreparation.potential h := by
      funext p
      rfl
    simpa only [he] using OMA.EulerValleyPreparation.euler_bounded p0

