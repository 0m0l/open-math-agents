import OMAStatements.S_mo_422730

-- Adapted from the Apache-2.0 open batch PR #197985 by xor2k.

namespace OMA.P_mo_422730

open Filter Topology MvPolynomial OMA.S_mo_422730
open scoped NNReal

noncomputable section

private abbrev E := Fin 3 → ℂ
private abbrev A₃ := analyticGerms 3

private def germ (f : E → ℂ) (hf : AnalyticAt ℂ f 0) : A₃ :=
  ⟨(f : Germ (𝓝 (0 : E)) ℂ), Subring.mem_map.mpr ⟨f, hf, rfl⟩⟩

private theorem exists_rep (a : A₃) : ∃ f hf, germ f hf = a := by
  obtain ⟨f, hf, heq⟩ := Subring.mem_map.mp a.property
  exact ⟨f, hf, Subtype.ext heq⟩

private def coord (i : Fin 3) : A₃ := polynomialGerm 3 (X i)

private theorem coord_val (i : Fin 3) :
    (coord i).val = ((fun w : E => w i) : Germ (𝓝 (0 : E)) ℂ) := by
  simp [coord, polynomialGerm, eval₂Hom_X']

private def axis (i : Fin 3) : ℂ →L[ℂ] E := ContinuousLinearMap.single ℂ (fun _ => ℂ) i

private theorem axis_apply (i : Fin 3) (t : ℂ) : axis i t = Pi.single i t := rfl

private def coordMap (i : Fin 3) : E →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i

private def erase (i : Fin 3) : E →L[ℂ] E :=
  ContinuousLinearMap.id ℂ E - (axis i).comp (coordMap i)

private theorem erase_apply (i : Fin 3) (w : E) :
    erase i w = Function.update w i 0 := by
  ext j
  by_cases h : j = i
  · subst j
    simp [erase, axis_apply, coordMap]
  · simp [erase, axis_apply, coordMap, Pi.single_eq_of_ne h, Function.update_of_ne h]

private theorem erase_norm (i : Fin 3) : ‖erase i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  simp only [one_mul, erase_apply]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
    by_cases h : j = i
    · simp [h]
    · simpa [Function.update_of_ne h] using norm_le_pi_norm w j

private theorem erase_sub (i : Fin 3) (w : E) :
    w - erase i w = w i • axis i 1 := by
  ext j
  by_cases h : j = i
  · subst j
    simp [erase_apply, axis_apply]
  · simp [erase_apply, axis_apply, Pi.single_eq_of_ne h, Function.update_of_ne h]

private def dividedSeries (i : Fin 3) (p : FormalMultilinearSeries ℂ E ℂ) :
    FormalMultilinearSeries ℂ E ℂ := fun n =>
  ∑ j : Fin (n + 1), ((p (n + 1)).curryMid j (axis i 1)).compContinuousLinearMap
    (fun l => if (j.succAbove l).val < j.val then ContinuousLinearMap.id ℂ E else erase i)

private theorem norm_dividedSeries (i : Fin 3) (p : FormalMultilinearSeries ℂ E ℂ) (n : ℕ) :
    ‖dividedSeries i p n‖ ≤ (n + 1 : ℝ) * ‖p (n + 1)‖ := by
  unfold dividedSeries
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin (n + 1), ‖p (n + 1)‖ := by
      apply Finset.sum_le_sum
      intro j _
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hnorm : ‖(p (n + 1)).curryMid j (axis i 1)‖ ≤ ‖p (n + 1)‖ := by
        simpa [axis_apply, Pi.norm_single] using ((p (n + 1)).curryMid j).le_opNorm (axis i 1)
      have hprod : (∏ l : Fin n, ‖if (j.succAbove l).val < j.val
          then ContinuousLinearMap.id ℂ E else erase i‖) ≤ 1 := by
        apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
        intro l _
        split
        · simp
        · exact erase_norm i
      exact (mul_le_mul hnorm hprod (by positivity) (norm_nonneg _)).trans_eq (mul_one _)
    _ = _ := by simp

private theorem dividedSeries_radius_pos (i : Fin 3) (p : FormalMultilinearSeries ℂ E ℂ)
    (hp : 0 < p.radius) : 0 < (dividedSeries i p).radius := by
  obtain ⟨C, r, hC, hr, hb⟩ := p.le_mul_pow_of_radius_pos hp
  let s : ℝ≥0 := (⟨2 * r, by positivity⟩ : ℝ≥0)⁻¹
  have hs : 0 < s := by
    change 0 < (⟨2 * r, by positivity⟩ : ℝ≥0)⁻¹
    exact inv_pos.mpr (show 0 < (⟨2 * r, by positivity⟩ : ℝ≥0) from
      NNReal.coe_pos.mp (mul_pos (by norm_num) hr))
  have hs' : (s : ℝ) = (2 * r)⁻¹ := rfl
  refine (ENNReal.coe_pos.mpr hs).trans_le ((dividedSeries i p).le_radius_of_bound (C * r) ?_)
  intro n
  have hn : (n + 1 : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (by simpa using Nat.choose_succ_le_two_pow n 1)
  calc
    ‖dividedSeries i p n‖ * (s : ℝ) ^ n
        ≤ ((n + 1 : ℝ) * ‖p (n + 1)‖) * (s : ℝ) ^ n := by
          gcongr
          exact norm_dividedSeries i p n
    _ ≤ (2 ^ n * (C * r ^ (n + 1))) * (s : ℝ) ^ n := by gcongr; exact hb _
    _ = C * r := by
      rw [hs', inv_pow, pow_succ, mul_pow]
      have hrn : r ^ n ≠ 0 := pow_ne_zero _ hr.ne'
      have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp

private theorem dividedSeries_apply (i : Fin 3) (p : FormalMultilinearSeries ℂ E ℂ)
    (n : ℕ) (w : E) :
    w i * dividedSeries i p n (fun _ => w) =
      p (n + 1) (fun _ => w) - p (n + 1) (fun _ => erase i w) := by
  let args (k : ℕ) (l : Fin (n + 1)) := if l.val < k then w else erase i w
  let val (k : ℕ) := p (n + 1) (args k)
  have hv0 : val 0 = p (n + 1) (fun _ => erase i w) := by simp [val, args]
  have hvn : val (n + 1) = p (n + 1) (fun _ => w) := by
    apply congrArg (p (n + 1))
    funext l
    exact if_pos l.isLt
  rw [← hv0, ← hvn, ← Finset.sum_range_sub val, ← Fin.sum_univ_eq_sum_range]
  simp only [dividedSeries, sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let tail (l : Fin n) := args j.val (j.succAbove l)
  have ha : j.insertNth w tail = args (j.val + 1) := by
    ext l
    by_cases hl : l = j
    · subst l
      simp [args]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl
      have hne := Fin.succAbove_ne j k
      have hv : (j.succAbove k).val ≠ j.val := fun h => hne (Fin.ext h)
      simp only [Fin.insertNth_apply_succAbove, tail, args]
      have hiff : (j.succAbove k).val < j.val + 1 ↔ (j.succAbove k).val < j.val := by omega
      simp only [hiff]
  have hb : j.insertNth (erase i w) tail = args j.val := by
    ext l
    by_cases hl : l = j
    · subst l
      simp [args]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl
      simp [tail]
  have hc :
      (fun l : Fin n =>
        (if (j.succAbove l).val < j.val then ContinuousLinearMap.id ℂ E else erase i) w)
        = tail := by
    funext l
    change (if (j.succAbove l).val < j.val then ContinuousLinearMap.id ℂ E else erase i) w =
      (if (j.succAbove l).val < j.val then w else erase i w)
    split <;> rfl
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hc]
  change w i • ((p (n + 1)).curryMid j (axis i 1)) tail = _
  rw [← smul_apply, ← map_smul]
  rw [← erase_sub, map_sub]
  simp only [sub_apply, ContinuousMultilinearMap.curryMid_apply, ha, hb, val]

/-- An analytic germ admits division by a coordinate after subtracting its restriction to the coordinate hyperplane. -/
private theorem analytic_divide_coord (i : Fin 3) {f : E → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ g : E → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ w in 𝓝 (0 : E), f w - f (erase i w) = w i * g w := by
  obtain ⟨p, r, hp⟩ := hf
  let q := dividedSeries i p
  have hq : 0 < q.radius := dividedSeries_radius_pos i p (hp.r_pos.trans_le hp.r_le)
  refine ⟨q.sum, (q.hasFPowerSeriesOnBall hq).analyticAt, ?_⟩
  have hw : ∀ᶠ w in 𝓝 (0 : E), w ∈ Metric.eball (0 : E) r :=
    Metric.eball_mem_nhds _ hp.r_pos
  have he : ∀ᶠ w in 𝓝 (0 : E), erase i w ∈ Metric.eball (0 : E) r := by
    have ht : Tendsto (erase i) (𝓝 (0 : E)) (𝓝 (0 : E)) := by
      simpa using ((erase i).continuous.continuousAt :
        ContinuousAt (erase i) (0 : E)).tendsto
    exact ht hw
  filter_upwards [hw, he, Metric.eball_mem_nhds (0 : E) hq] with w hw he hwq
  have hsum := (hp.hasSum hw).sub (hp.hasSum he)
  have hs : HasSum (fun n : ℕ => p (n + 1) (fun _ => w) - p (n + 1) (fun _ => erase i w))
      (f w - f (erase i w)) := by
    simpa [Finset.sum_range_one, zero_add, Subsingleton.elim
      (fun _ : Fin 0 => w) (fun _ : Fin 0 => erase i w)] using (hasSum_nat_add_iff' 1).mpr hsum
  have hqs := (q.hasSum hwq).mul_left (w i)
  have heq : (fun n : ℕ => w i * q n (fun _ => w)) =
      (fun n : ℕ => p (n + 1) (fun _ => w) - p (n + 1) (fun _ => erase i w)) :=
    funext fun n => dividedSeries_apply i p n w
  exact hs.unique (heq ▸ hqs)

private abbrev x : A₃ := coord 0
private abbrev y : A₃ := coord 1
private abbrev z : A₃ := coord 2

private def cubic : MvPolynomial (Fin 3) ℂ :=
  X 0 ^ 2 * X 2 + X 0 * X 1 ^ 2

private theorem cubic_ne_zero : cubic ≠ 0 := by
  intro h
  have he := congrArg (eval (![1, 0, 1] : E)) h
  norm_num [cubic, Matrix.cons_val_two] at he

private theorem cubic_homogeneous : cubic.IsHomogeneous 3 :=
  ((isHomogeneous_X_pow (R := ℂ) 0 2).mul (isHomogeneous_X ℂ 2)).add
    ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X_pow (R := ℂ) 1 2))

private def quad : A₃ := 2 * x * z + y ^ 2

private def J : Ideal A₃ := Ideal.span ({quad, x * y, x ^ 2} : Set A₃)

private theorem quad_mem : quad ∈ J := Ideal.subset_span (by simp)
private theorem xy_mem : x * y ∈ J := Ideal.subset_span (by simp)
private theorem x_sq_mem : x ^ 2 ∈ J := Ideal.subset_span (by simp)

private theorem y_cube_mem : y ^ 3 ∈ J := by
  have h := J.sub_mem (J.mul_mem_left y quad_mem) (J.mul_mem_left (2 * z) xy_mem)
  convert h using 1
  unfold quad
  ring

private theorem cubic_germ : polynomialGerm 3 cubic = x ^ 2 * z + x * y ^ 2 := by
  simp only [cubic, map_add, map_mul, map_pow, coord]

private theorem partials_cubic (i : Fin 3) :
    polynomialGerm 3 (pderiv i cubic) = ![quad, 2 * (x * y), x ^ 2] i := by
  fin_cases i <;>
    simp [cubic, pow_two, pderiv_X, quad, coord] <;> ring

private theorem two_unit : IsUnit (2 : A₃) := by
  let c : ℂ →+* A₃ :=
    (Germ.coeRingHom (𝓝 (0 : E))).comp (Pi.constRingHom E ℂ) |>.codRestrict A₃
      (fun a => Subring.mem_map.mpr ⟨fun _ => a, analyticAt_const, rfl⟩)
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0)).map c

private theorem jacobian_cubic : jacobian 3 cubic = J := by
  have mem_d (i : Fin 3) : polynomialGerm 3 (pderiv i cubic) ∈ jacobian 3 cubic :=
    Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have mem_x : quad ∈ jacobian 3 cubic := by simpa [partials_cubic] using mem_d 0
  have mem_y : x * y ∈ jacobian 3 cubic := by
    have h : 2 * (x * y) ∈ jacobian 3 cubic := by simpa [partials_cubic] using mem_d 1
    obtain ⟨u, hu⟩ := two_unit
    have ht := (jacobian 3 cubic).mul_mem_left (↑u⁻¹ : A₃) h
    rw [← mul_assoc, ← hu, Units.inv_mul, one_mul] at ht
    exact ht
  have mem_z : x ^ 2 ∈ jacobian 3 cubic := by simpa [partials_cubic] using mem_d 2
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro a (rfl | ⟨i, rfl⟩)
    · rw [cubic_germ]
      have h := J.sub_mem (J.mul_mem_left x quad_mem) (J.mul_mem_left z x_sq_mem)
      have he : x * quad - z * x ^ 2 = x ^ 2 * z + x * y ^ 2 := by
        unfold quad
        ring
      exact he ▸ h
    · change polynomialGerm 3 (pderiv i cubic) ∈ J
      rw [partials_cubic]
      fin_cases i
      · exact quad_mem
      · exact J.mul_mem_left 2 xy_mem
      · exact x_sq_mem
  · apply Ideal.span_le.mpr
    rintro a (rfl | rfl | rfl)
    · exact mem_x
    · exact mem_y
    · exact mem_z

private theorem coordinateIdeal_eq : coordinateIdeal 2 = Ideal.span ({x, y} : Set A₃) := by
  unfold coordinateIdeal
  congr 1
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [coord]
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private abbrev U := Germ (𝓝 (0 : ℂ)) ℂ

private theorem axis_tendsto (i : Fin 3) : Tendsto (axis i) (𝓝 (0 : ℂ)) (𝓝 (0 : E)) := by
  simpa using ((axis i).continuous.continuousAt : ContinuousAt (axis i) (0 : ℂ)).tendsto

private def pullback (i : Fin 3) : Germ (𝓝 (0 : E)) ℂ →+* U where
  toFun a := a.compTendsto (axis i) (axis_tendsto i)
  map_one' := rfl
  map_zero' := rfl
  map_mul' a b := Germ.inductionOn₂ a b fun _ _ => rfl
  map_add' a b := Germ.inductionOn₂ a b fun _ _ => rfl

private def restrict (i : Fin 3) : A₃ →+* U :=
  (pullback i).comp (Subring.subtype A₃)

private theorem restrict_germ (i : Fin 3) (f : E → ℂ) (hf : AnalyticAt ℂ f 0) :
    restrict i (germ f hf) = (fun t : ℂ => f (axis i t) : ℂ → ℂ) := rfl

private theorem restrict_coord (i j : Fin 3) :
    restrict i (coord j) = (fun t : ℂ => axis i t j : ℂ → ℂ) := by
  change pullback i (coord j).val = _
  rw [coord_val]
  rfl

private theorem restrict_coord_zero {i j : Fin 3} (h : j ≠ i) :
    restrict i (coord j) = 0 := by
  rw [restrict_coord]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun t => by
    change axis i t j = 0
    rw [axis_apply]
    exact Pi.single_eq_of_ne (M := fun _ : Fin 3 => ℂ) h t

private theorem restrict_coord_self (i : Fin 3) :
    restrict i (coord i) = (id : ℂ → ℂ) := by
  rw [restrict_coord]
  congr 1
  funext t
  rw [axis_apply]
  exact Pi.single_eq_same (M := fun _ : Fin 3 => ℂ) i t

private theorem lift_analytic {A : ℂ → ℂ} (hA : AnalyticAt ℂ A 0) :
    AnalyticAt ℂ (fun w : E => A (w 2)) 0 :=
  hA.comp_of_eq ((coordMap 2).analyticAt 0) rfl

private def liftAxis (A : ℂ → ℂ) (hA : AnalyticAt ℂ A 0) : A₃ :=
  germ (fun w : E => A (w 2)) (lift_analytic hA)

private theorem liftAxis_zero {A : ℂ → ℂ} (hA : AnalyticAt ℂ A 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℂ), A t = 0) : liftAxis A hA = 0 := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact ((coordMap 2).continuous.continuousAt : ContinuousAt (coordMap 2) (0 : E)).tendsto h

private theorem restrict_liftAxis (A : ℂ → ℂ) (hA : AnalyticAt ℂ A 0) :
    restrict 2 (liftAxis A hA) = (A : U) := by
  rw [liftAxis, restrict_germ]
  rfl

private theorem erase_erase (w : E) : erase 0 (erase 1 w) = axis 2 (w 2) := by
  funext i
  fin_cases i <;> simp [erase_apply, axis_apply, Function.update_of_ne,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide]

private theorem split_axis (a : A₃) :
    ∃ (A : ℂ → ℂ) (hA : AnalyticAt ℂ A 0) (b c : A₃),
      a = liftAxis A hA + x * b + y * c := by
  obtain ⟨f, hf, rfl⟩ := exists_rep a
  have ht : AnalyticAt ℂ (f ∘ erase 0) 0 :=
    hf.comp_of_eq ((erase 0).analyticAt 0) (map_zero _)
  obtain ⟨g, hg, heqg⟩ := analytic_divide_coord 0 hf
  obtain ⟨h, hh, heqh⟩ := analytic_divide_coord 1 ht
  refine ⟨f ∘ axis 2, hf.comp_of_eq ((axis 2).analyticAt 0) (map_zero _),
    germ g hg, germ h hh, ?_⟩
  apply Subtype.ext
  simp only [Subring.coe_add, Subring.coe_mul, coord_val]
  change (f : Germ (𝓝 (0 : E)) ℂ) =
    (fun w : E => f (axis 2 (w 2)) + w 0 * g w + w 1 * h w)
  apply Germ.coe_eq.mpr
  filter_upwards [heqg, heqh] with w hg' hh'
  change f (erase 0 w) - f (erase 0 (erase 1 w)) = w 1 * h w at hh'
  rw [erase_erase] at hh'
  linear_combination hg' + hh'

private theorem coordinateIdeal_ker : coordinateIdeal 2 = RingHom.ker (restrict 2) := by
  have hx : restrict 2 x = 0 := restrict_coord_zero (by decide)
  have hy : restrict 2 y = 0 := restrict_coord_zero (by decide)
  rw [coordinateIdeal_eq]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro a (rfl | rfl)
    exacts [hx, hy]
  · intro a ha
    change restrict 2 a = 0 at ha
    obtain ⟨A, hA, b, c, he⟩ := split_axis a
    have hA0 : (A : U) = 0 := by
      simpa only [he, map_add, map_mul, hx, hy, zero_mul, add_zero, restrict_liftAxis] using ha
    have ha0 := liftAxis_zero hA (Germ.coe_eq.mp hA0)
    rw [he, ha0, zero_add]
    exact Ideal.mem_span_pair.mpr ⟨b, c, by ring⟩

private theorem germ_of_pow_zero {a : U} {n : ℕ} (h : a ^ n = 0) : a = 0 := by
  revert h
  refine Germ.inductionOn a fun f h => ?_
  have he : ∀ᶠ t in 𝓝 (0 : ℂ), f t ^ n = 0 := Germ.coe_eq.mp h
  exact Germ.coe_eq.mpr (he.mono fun t ht => by
    by_contra hn
    exact pow_ne_zero n hn ht)

private theorem radical_J : J.radical = coordinateIdeal 2 := by
  have hx : restrict 2 x = 0 := restrict_coord_zero (by decide)
  have hy : restrict 2 y = 0 := restrict_coord_zero (by decide)
  have hJ : J ≤ RingHom.ker (restrict 2) := by
    apply Ideal.span_le.mpr
    rintro a (rfl | rfl | rfl) <;>
      change restrict 2 _ = 0 <;> simp [quad, hx, hy]
  apply le_antisymm
  · rw [coordinateIdeal_ker]
    intro a ha
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ha
    exact germ_of_pow_zero (by rw [← map_pow]; exact hJ hn)
  · rw [coordinateIdeal_eq]
    apply Ideal.span_le.mpr
    rintro a (rfl | rfl)
    · exact Ideal.mem_radical_iff.mpr ⟨2, x_sq_mem⟩
    · exact Ideal.mem_radical_iff.mpr ⟨3, y_cube_mem⟩

private theorem partials_radical_ne : (partialJacobian 2 cubic).radical ≠ coordinateIdeal 2 := by
  intro he
  have hJ : partialJacobian 2 cubic ≤ RingHom.ker (restrict 0) := by
    apply Ideal.span_le.mpr
    rintro a ⟨i, rfl⟩
    have hy : restrict 0 y = 0 := restrict_coord_zero (by decide)
    have hz : restrict 0 z = 0 := restrict_coord_zero (by decide)
    change restrict 0 (polynomialGerm 3 (pderiv i.castSucc cubic)) = 0
    rw [partials_cubic]
    fin_cases i <;> simp [quad, hy, hz]
  have hx : x ∈ (partialJacobian 2 cubic).radical := by
    rw [he, coordinateIdeal_eq]
    exact Ideal.subset_span (by simp)
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
  have hx0 : restrict 0 x = 0 := germ_of_pow_zero (by rw [← map_pow]; exact hJ hn)
  rw [restrict_coord_self] at hx0
  have hh : ∀ᶠ t : ℂ in 𝓝 0, t = 0 := Germ.coe_eq.mp hx0
  have hne : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t, ht, hnt⟩ := ((hh.filter_mono nhdsWithin_le_nhds).and hne).exists
  exact hnt ht

/-- Every class modulo the full Jacobian ideal is a linear combination of $1,x,y$ with coefficients on the $z$-axis. -/
private theorem normal_form (b : A₃) :
    ∃ (A B C : ℂ → ℂ) (hA : AnalyticAt ℂ A 0) (hB : AnalyticAt ℂ B 0)
      (hC : AnalyticAt ℂ C 0),
      b - (liftAxis A hA + x * liftAxis B hB + y * liftAxis C hC) ∈ J := by
  let q := Ideal.Quotient.mk J
  have hxy : q x * q y = 0 := by
    simpa only [map_mul] using Ideal.Quotient.eq_zero_iff_mem.mpr xy_mem
  have hxx : q x ^ 2 = 0 := by
    simpa only [map_pow] using Ideal.Quotient.eq_zero_iff_mem.mpr x_sq_mem
  have hquad : 2 * q x * q z + q y ^ 2 = 0 := by
    simpa only [quad, map_add, map_mul, map_pow, map_ofNat] using
      Ideal.Quotient.eq_zero_iff_mem.mpr quad_mem
  obtain ⟨A, hA, u, v, hb⟩ := split_axis b
  obtain ⟨C, hC, v₁, v₂, hv⟩ := split_axis v
  let u' := u - 2 * z * v₂
  obtain ⟨B, hB, u₁, u₂, hu⟩ := split_axis u'
  refine ⟨A, B, C, hA, hB, hC, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  have hb' : q b = q (liftAxis A hA) + q x * q u' + q y * q (liftAxis C hC) := by
    have hbq := congrArg q hb
    have hvq := congrArg q hv
    simp only [map_add, map_mul] at hbq hvq
    rw [hbq, hvq]
    simp only [u', map_sub, map_mul, map_ofNat]
    linear_combination q v₁ * hxy + q v₂ * hquad
  have huq := congrArg q hu
  simp only [map_add, map_mul] at huq
  simp only [map_sub, map_add, map_mul]
  rw [hb', huq]
  linear_combination q u₁ * hxx + q u₂ * hxy

private theorem quadratic_coefficients {D : ℂ → ℂ} (hD : ContinuousAt D 0)
    {A B C : ℂ} (heq : ∀ᶠ t : ℂ in 𝓝 0, A + t * B + t ^ 2 * C = t ^ 3 * D t) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have hA : A = 0 := by
    have h := Filter.EventuallyEq.eq_of_nhds
      (f := fun t => A + t * B + t ^ 2 * C) (g := fun t => t ^ 3 * D t) heq
    simpa using h
  have hne : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  have heq₁ : (fun t : ℂ => B + t * C) =ᶠ[𝓝[≠] 0] (fun t => t ^ 2 * D t) := by
    filter_upwards [heq.filter_mono nhdsWithin_le_nhds, hne] with t ht ht0
    apply mul_left_cancel₀ ht0
    linear_combination ht - hA
  have hb₁ : ContinuousAt (fun t : ℂ => B + t * C) 0 := by fun_prop
  have hd₁ : ContinuousAt (fun t : ℂ => t ^ 2 * D t) 0 := by fun_prop
  have hB : B = 0 := by
    simpa using ((hb₁.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hd₁).mp heq₁).eq_of_nhds
  have heq₂ : (fun _ : ℂ => C) =ᶠ[𝓝[≠] 0] (fun t => t * D t) := by
    filter_upwards [heq₁, hne] with t ht ht0
    apply mul_left_cancel₀ ht0
    linear_combination ht - hB
  have hd₂ : ContinuousAt (fun t : ℂ => t * D t) 0 := by fun_prop
  have hC : C = 0 := by
    simpa using ((continuousAt_const.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hd₂).mp
      heq₂).eq_of_nhds
  exact ⟨hA, hB, hC⟩

private def curve (s t : ℂ) : E := ![-2 * s * t ^ 2, 2 * s * t, s]

private theorem curve_x (s t : ℂ) : curve s t 0 = -2 * s * t ^ 2 := rfl
private theorem curve_y (s t : ℂ) : curve s t 1 = 2 * s * t := rfl
private theorem curve_z (s t : ℂ) : curve s t 2 = s := rfl

private theorem curve_zero (s : ℂ) : curve s 0 = axis 2 s := by
  funext i
  fin_cases i <;> simp [curve, axis_apply, Matrix.cons_val_two]

private theorem continuous_curve (s : ℂ) : Continuous (curve s) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [curve, Matrix.cons_val_two] <;> fun_prop

private theorem germ_combination
    {a : E → ℂ} (ha : AnalyticAt ℂ a 0)
    {A B C : ℂ → ℂ} (hA : AnalyticAt ℂ A 0) (hB : AnalyticAt ℂ B 0)
    (hC : AnalyticAt ℂ C 0)
    (hmem : germ a ha * (liftAxis A hA + x * liftAxis B hB + y * liftAxis C hC) ∈ J) :
    ∃ (d e f : E → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ e 0 ∧ AnalyticAt ℂ f 0 ∧
      ∀ᶠ w in 𝓝 (0 : E),
        a w * (A (w 2) + w 0 * B (w 2) + w 1 * C (w 2)) =
          d w * (2 * w 0 * w 2 + w 1 ^ 2) + e w * (w 0 * w 1) + f w * w 0 ^ 2 := by
  obtain ⟨d, e, f, heq⟩ := Submodule.mem_span_triple.mp hmem
  obtain ⟨d, hd, rfl⟩ := exists_rep d
  obtain ⟨e, he, rfl⟩ := exists_rep e
  obtain ⟨f, hf, rfl⟩ := exists_rep f
  refine ⟨d, e, f, hd, he, hf, Germ.coe_eq.mp ?_⟩
  have hv := congrArg Subtype.val heq.symm
  simp only [smul_eq_mul, quad, Subring.coe_mul, Subring.coe_add, Subring.coe_pow,
    coord_val] at hv
  exact hv

/-- The substitution $(x,y,z)=(-2st^2,2st,s)$ recovers the three normal coefficients modulo $t^3$. -/
private theorem coefficients_vanish
    {a : E → ℂ} (ha : AnalyticAt ℂ a 0) (ha0 : restrict 2 (germ a ha) ≠ 0)
    {A B C : ℂ → ℂ} (hA : AnalyticAt ℂ A 0) (hB : AnalyticAt ℂ B 0)
    (hC : AnalyticAt ℂ C 0)
    (hmem : germ a ha * (liftAxis A hA + x * liftAxis B hB + y * liftAxis C hC) ∈ J) :
    ∀ᶠ s : ℂ in 𝓝[≠] 0, A s = 0 ∧ B s = 0 ∧ C s = 0 := by
  obtain ⟨d, e, f, _hd, he, hf, heq⟩ := germ_combination ha hA hB hC hmem
  obtain ⟨V, hV, hVo, hV0⟩ := eventually_nhds_iff.mp heq
  have haxis : AnalyticAt ℂ (a ∘ axis 2) 0 :=
    ha.comp_of_eq ((axis 2).analyticAt 0) (map_zero _)
  have hane : ∀ᶠ s : ℂ in 𝓝[≠] 0, a (axis 2 s) ≠ 0 := by
    refine haxis.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
    intro h
    apply ha0
    exact Germ.coe_eq.mpr h
  have hVa : ∀ᶠ s : ℂ in 𝓝 0, axis 2 s ∈ V :=
    (axis_tendsto 2).eventually (hVo.mem_nhds hV0)
  have hca := (axis_tendsto 2).eventually ha.eventually_continuousAt
  have hce := (axis_tendsto 2).eventually he.eventually_continuousAt
  have hcf := (axis_tendsto 2).eventually hf.eventually_continuousAt
  have hsne : ∀ᶠ s : ℂ in 𝓝[≠] 0, s ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hane, hsne, hVa.filter_mono nhdsWithin_le_nhds,
    hca.filter_mono nhdsWithin_le_nhds, hce.filter_mono nhdsWithin_le_nhds,
    hcf.filter_mono nhdsWithin_le_nhds] with s hs hs0 hsv hsa hse hsf
  have hc : ContinuousAt (curve s) 0 := (continuous_curve s).continuousAt
  have hv : ∀ᶠ t : ℂ in 𝓝 0, curve s t ∈ V :=
    hc.tendsto.eventually (hVo.mem_nhds (curve_zero s ▸ hsv))
  rw [← curve_zero s] at hsa hse hsf hs
  have ha' : ContinuousAt (fun t => a (curve s t)) 0 := hsa.comp hc
  have he' : ContinuousAt (fun t => e (curve s t)) 0 := hse.comp hc
  have hf' : ContinuousAt (fun t => f (curve s t)) 0 := hsf.comp hc
  let D (t : ℂ) := (-4 * s ^ 2 * e (curve s t) + 4 * s ^ 2 * t * f (curve s t)) / a (curve s t)
  have hD : ContinuousAt D 0 := by
    apply ContinuousAt.div _ ha' hs
    fun_prop
  have heq' : ∀ᶠ t : ℂ in 𝓝 0,
      A s + t * (2 * s * C s) + t ^ 2 * (-2 * s * B s) = t ^ 3 * D t := by
    filter_upwards [hv, ha'.eventually_ne hs] with t ht hta
    have ht' := hV (curve s t) ht
    simp only [curve_x, curve_y, curve_z] at ht'
    dsimp only [D]
    field_simp
    linear_combination ht'
  obtain ⟨hAz, hCz, hBz⟩ := quadratic_coefficients hD heq'
  exact ⟨hAz, (mul_eq_zero.mp hBz).resolve_left (mul_ne_zero (by norm_num) hs0),
    (mul_eq_zero.mp hCz).resolve_left (mul_ne_zero (by norm_num) hs0)⟩

private theorem primary_J : J.IsPrimary := by
  apply Ideal.isPrimary_iff.mpr
  constructor
  · intro h
    have h1 : (1 : A₃) ∈ J := by rw [h]; trivial
    have hm : (1 : A₃) ∈ J.radical := Ideal.le_radical h1
    rw [radical_J, coordinateIdeal_ker] at hm
    exact one_ne_zero ((restrict 2).map_one.symm.trans hm)
  · intro b a hab
    by_cases ha0 : a ∈ J.radical
    · exact Or.inr ha0
    · left
      have hnz : restrict 2 a ≠ 0 := by
        simpa only [radical_J, coordinateIdeal_ker, RingHom.mem_ker] using ha0
      obtain ⟨a, ha, rfl⟩ := exists_rep a
      obtain ⟨A, B, C, hA, hB, hC, hnormal⟩ := normal_form b
      have hm := J.sub_mem (show germ a ha * b ∈ J from mul_comm b _ ▸ hab)
        (J.mul_mem_left (germ a ha) hnormal)
      rw [mul_sub, sub_sub_cancel] at hm
      have hz := coefficients_vanish ha hnz hA hB hC hm
      have lift_zero {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
          (he : ∀ᶠ s : ℂ in 𝓝[≠] 0, F s = 0) : liftAxis F hF = 0 :=
        liftAxis_zero hF ((hF.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
          continuousAt_const).mp he)
      have ha' := lift_zero hA (hz.mono fun _ h => h.1)
      have hb' := lift_zero hB (hz.mono fun _ h => h.2.1)
      have hc' := lift_zero hC (hz.mono fun _ h => h.2.2)
      simpa [ha', hb', hc'] using hnormal

end

end OMA.P_mo_422730

open OMA.P_mo_422730 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422730.main) := by
  intro h
  apply partials_radical_ne
  exact h 2 3 cubic cubic_ne_zero cubic_homogeneous
    (by rw [jacobian_cubic]; exact radical_J) (by rw [jacobian_cubic]; exact primary_J)
