import OMAStatements.S_mo_266717

open OMA.S_mo_266717
open Filter

namespace ClarkeInverseExample

abbrev Plane := Fin 2 → ℝ
abbrev PlaneMap := Plane →L[ℝ] Plane

def pairVec (a b : ℝ) : Plane := fun i => if i = 0 then a else b

lemma pair_zero (a b : ℝ) : pairVec a b 0 = a := rfl

lemma pair_one (a b : ℝ) : pairVec a b 1 = b := rfl

lemma plane_ext {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

lemma vector_add (u v : Plane) (i : Fin 2) : (u + v) i = u i + v i := rfl

lemma vector_smul (a : ℝ) (v : Plane) (i : Fin 2) : (a • v) i = a * v i := rfl

noncomputable def axis0 : Plane := pairVec 1 0

noncomputable def axis1 : Plane := pairVec 0 1

noncomputable def direction : Plane := pairVec (-2) 1

noncomputable def coordinate (i : Fin 2) : Plane →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

noncomputable def triangle (a b c : ℝ) : PlaneMap :=
  ContinuousLinearMap.pi fun i : Fin 2 =>
    if i = 0 then a • coordinate 0 else b • coordinate 0 + c • coordinate 1

lemma triangle_zero (a b c : ℝ) (v : Plane) :
    triangle a b c v 0 = a * v 0 := rfl

lemma triangle_one (a b c : ℝ) (v : Plane) :
    triangle a b c v 1 = b * v 0 + c * v 1 := rfl

lemma combination_apply (a b : ℝ) (A B : PlaneMap) (v : Plane) (i : Fin 2) :
    (a • A + b • B) v i = a * A v i + b * B v i := rfl

lemma triangle_inverse (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    triangle a b c * triangle (1 / a) (-b / (a * c)) (1 / c) = 1 ∧
    triangle (1 / a) (-b / (a * c)) (1 / c) * triangle a b c = 1 := by
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    change triangle a b c (triangle (1 / a) (-b / (a * c)) (1 / c) v) = v
    apply plane_ext <;> simp only [triangle_zero, triangle_one] <;>
      field_simp [ha, hc, mul_ne_zero ha hc] <;> ring
  · apply ContinuousLinearMap.ext
    intro v
    change triangle (1 / a) (-b / (a * c)) (1 / c) (triangle a b c v) = v
    apply plane_ext <;> simp only [triangle_zero, triangle_one] <;>
      field_simp [ha, hc, mul_ne_zero ha hc] <;> ring

lemma triangle_from_columns (L : PlaneMap) (hz : L axis1 0 = 0) :
    L = triangle (L axis0 0) (L axis0 1) (L axis1 1) := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = v 0 • axis0 + v 1 • axis1 := by
    apply plane_ext <;> simp [axis0, axis1, pair_zero, pair_one]
  calc
    L v = L (v 0 • axis0 + v 1 • axis1) := congrArg (fun w : Plane => L w) hv
    _ = triangle (L axis0 0) (L axis0 1) (L axis1 1) v := by
      rw [map_add, map_smul, map_smul]
      apply plane_ext
      · simp only [vector_add, vector_smul, triangle_zero, hz, mul_zero, add_zero] <;> ring
      · simp only [vector_add, vector_smul, triangle_one] <;> ring

noncomputable def ramp (t : ℝ) : ℝ := max t 0

noncomputable def grow (t : ℝ) : ℝ := t + ramp t

noncomputable def shrink (t : ℝ) : ℝ := t - ramp t / 2

lemma ramp_mono : Monotone ramp := by
  intro s t h
  exact max_le_max h le_rfl

lemma shrink_grow (t : ℝ) : shrink (grow t) = t := by
  by_cases ht : 0 ≤ t
  · have hsum : 0 ≤ t + t := add_nonneg ht ht
    simp only [shrink, grow, ramp, max_eq_left ht, max_eq_left hsum] <;> ring
  · have hn : t ≤ 0 := le_of_not_ge ht
    simp [shrink, grow, ramp, max_eq_right hn]

lemma grow_shrink (t : ℝ) : grow (shrink t) = t := by
  by_cases ht : 0 ≤ t
  · have hhalf : 0 ≤ t - t / 2 := by linarith
    simp only [grow, shrink, ramp, max_eq_left ht, max_eq_left hhalf] <;> ring
  · have hn : t ≤ 0 := le_of_not_ge ht
    simp [grow, shrink, ramp, max_eq_right hn]

lemma ramp_shrink (t : ℝ) : ramp (shrink t) = ramp t / 2 := by
  by_cases ht : 0 ≤ t
  · have hhalf : 0 ≤ t - t / 2 := by linarith
    simp only [shrink, ramp, max_eq_left ht, max_eq_left hhalf] <;> ring
  · have hn : t ≤ 0 := le_of_not_ge ht
    simp [shrink, ramp, max_eq_right hn]

noncomputable def forwardMap (x : Plane) : Plane :=
  pairVec (grow (x 0)) (grow (x 1 + ramp (x 0)) - ramp (x 0))

noncomputable def inverseMap (x : Plane) : Plane :=
  pairVec (shrink (x 0))
    (shrink (x 1 + ramp (shrink (x 0))) - ramp (shrink (x 0)))

lemma forward_zero (x : Plane) : forwardMap x 0 = x 0 + ramp (x 0) := rfl

lemma forward_one (x : Plane) :
    forwardMap x 1 = x 1 + ramp (x 1 + ramp (x 0)) := by
  simp only [forwardMap, pair_one, grow] <;> ring

lemma inverse_one (x : Plane) :
    inverseMap x 1 = x 1 - ramp (x 1 + ramp (x 0) / 2) / 2 := by
  simp only [inverseMap, pair_one, ramp_shrink]
  unfold shrink
  ring

lemma inverse_left : Function.LeftInverse inverseMap forwardMap := by
  intro x
  apply plane_ext <;> simp [forwardMap, inverseMap, pair_zero, pair_one, shrink_grow]

lemma inverse_right : Function.RightInverse inverseMap forwardMap := by
  intro x
  apply plane_ext <;> simp [forwardMap, inverseMap, pair_zero, pair_one, grow_shrink]

lemma ramp_lipschitz : LipschitzWith 1 ramp :=
  (LipschitzWith.id : LipschitzWith 1 (fun t : ℝ => t)).max_const 0

lemma half_ramp_lipschitz : LipschitzWith 1 (fun t : ℝ => ramp t / 2) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have h := ramp_lipschitz.dist_le_mul s t
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h ⊢
  rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hn := abs_nonneg (ramp s - ramp t)
  linarith

lemma grow_lipschitz : LipschitzWith (1 + 1) grow :=
  (LipschitzWith.id : LipschitzWith 1 (fun t : ℝ => t)).add ramp_lipschitz

lemma shrink_lipschitz : LipschitzWith (1 + 1) shrink :=
  (LipschitzWith.id : LipschitzWith 1 (fun t : ℝ => t)).sub half_ramp_lipschitz

lemma pair_lipschitz {a b : Plane → ℝ} {K J : NNReal}
    (ha : LipschitzWith K a) (hb : LipschitzWith J b) :
    LipschitzWith (max K J) (fun x => pairVec (a x) (b x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hn : 0 ≤ (↑(max K J) : ℝ) * dist x y := by positivity
  refine (dist_pi_le_iff hn).2 ?_
  intro i
  fin_cases i
  · exact (ha.weaken (le_max_left K J)).dist_le_mul x y
  · exact (hb.weaken (le_max_right K J)).dist_le_mul x y

lemma forward_lipschitz : ∃ K, LipschitzWith K forwardMap := by
  have h0 : LipschitzWith 1 (fun x : Plane => x 0) := LipschitzWith.eval 0
  have h1 : LipschitzWith 1 (fun x : Plane => x 1) := LipschitzWith.eval 1
  have hr := ramp_lipschitz.comp h0
  exact ⟨_, pair_lipschitz (grow_lipschitz.comp h0)
    ((grow_lipschitz.comp (h1.add hr)).sub hr)⟩

lemma inverse_lipschitz : ∃ K, LipschitzWith K inverseMap := by
  have h0 : LipschitzWith 1 (fun x : Plane => x 0) := LipschitzWith.eval 0
  have h1 : LipschitzWith 1 (fun x : Plane => x 1) := LipschitzWith.eval 1
  have hs := shrink_lipschitz.comp h0
  have hr := ramp_lipschitz.comp hs
  exact ⟨_, pair_lipschitz hs ((shrink_lipschitz.comp (h1.add hr)).sub hr)⟩

lemma line_derivative {F : Plane → Plane} {x : Plane} (h : DifferentiableAt ℝ F x)
    (v : Plane) (i : Fin 2) :
    HasDerivAt (fun t : ℝ => F (x + t • v) i) (fderiv ℝ F x v i) 0 := by
  have hspan : HasFDerivAt (fun t : ℝ => t • v)
      (ContinuousLinearMap.toSpanSingleton ℝ v) 0 :=
    (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt
  have ht : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hspan.hasDerivAt.const_add x
  have hF : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using h.hasFDerivAt
  have hi : HasFDerivAt (coordinate i) (coordinate i) (F (x + (0 : ℝ) • v)) :=
    (coordinate i).hasFDerivAt
  exact hi.comp_hasDerivAt 0 (hF.comp_hasDerivAt 0 ht)

lemma monotone_derivative_nonneg {u : ℝ → ℝ} {d : ℝ}
    (h : HasDerivAt u d 0) (hu : Monotone u) : 0 ≤ d := by
  apply ge_of_tendsto h.tendsto_slope_zero_right
  have hs : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioi (0 : ℝ) :=
    self_mem_nhdsWithin
  filter_upwards [hs] with t ht
  have ht' : 0 < t := ht
  have hd : 0 ≤ u t - u 0 := sub_nonneg.mpr (hu ht'.le)
  simpa only [zero_add, smul_eq_mul] using mul_nonneg (inv_nonneg.mpr ht'.le) hd

lemma forward_diag_zero (x : Plane) (hx : DifferentiableAt ℝ forwardMap x) :
    1 ≤ fderiv ℝ forwardMap x axis0 0 := by
  have hm : Monotone (fun t : ℝ => forwardMap (x + t • axis0) 0 - t) := by
    intro s t hst
    simp only [forward_zero, vector_add, vector_smul, axis0, pair_zero, mul_one]
    have hr : ramp (x 0 + s) ≤ ramp (x 0 + t) := ramp_mono (by linarith)
    linarith
  have hd := monotone_derivative_nonneg
    ((line_derivative hx axis0 0).sub (hasDerivAt_id' (0 : ℝ))) hm
  linarith

lemma forward_diag_one (x : Plane) (hx : DifferentiableAt ℝ forwardMap x) :
    1 ≤ fderiv ℝ forwardMap x axis1 1 := by
  have hm : Monotone (fun t : ℝ => forwardMap (x + t • axis1) 1 - t) := by
    intro s t hst
    simp only [forward_one, vector_add, vector_smul, axis1, pair_zero, pair_one,
      mul_zero, mul_one, add_zero]
    have hr : ramp (x 1 + s + ramp (x 0)) ≤ ramp (x 1 + t + ramp (x 0)) :=
      ramp_mono (by linarith)
    linarith
  have hd := monotone_derivative_nonneg
    ((line_derivative hx axis1 1).sub (hasDerivAt_id' (0 : ℝ))) hm
  linarith

lemma forward_off_diag (x : Plane) (hx : DifferentiableAt ℝ forwardMap x) :
    fderiv ℝ forwardMap x axis1 0 = 0 := by
  have heq : (fun t : ℝ => forwardMap (x + t • axis1) 0) = fun _ => forwardMap x 0 := by
    funext t
    simp only [forward_zero, vector_add, vector_smul, axis1, pair_zero, mul_zero, add_zero]
  have hd := line_derivative hx axis1 0
  rw [heq] at hd
  exact hd.unique (hasDerivAt_const (0 : ℝ) (forwardMap x 0))

lemma ramp_affine (a b t : ℝ) :
    b + t + ramp (a - 2 * t) / 2 = max (b + t) (b + a / 2) := by
  by_cases ht : 0 ≤ a - 2 * t
  · have hmax : b + t ≤ b + a / 2 := by linarith
    rw [ramp, max_eq_left ht, max_eq_right hmax] <;> ring
  · have hn : a - 2 * t ≤ 0 := le_of_not_ge ht
    have hmax : b + a / 2 ≤ b + t := by linarith
    rw [ramp, max_eq_right hn, max_eq_left hmax] <;> ring

lemma inverse_deviation (x : Plane) (t : ℝ) :
    t - inverseMap (x + t • direction) 1 =
      ramp (max (x 1 + t) (x 1 + x 0 / 2)) / 2 - x 1 := by
  have h0 : (x + t • direction) 0 = x 0 - 2 * t := by
    simp only [vector_add, vector_smul, direction, pair_zero] <;> ring
  have h1 : (x + t • direction) 1 = x 1 + t := by
    simp only [vector_add, vector_smul, direction, pair_one, mul_one]
  rw [inverse_one, h0, h1, ramp_affine]
  ring

lemma inverse_derivative_bound (x : Plane) (hx : DifferentiableAt ℝ inverseMap x) :
    fderiv ℝ inverseMap x direction 1 ≤ 1 := by
  have hm : Monotone (fun t : ℝ => t - inverseMap (x + t • direction) 1) := by
    intro s t hst
    simp only [inverse_deviation]
    have hadd : x 1 + s ≤ x 1 + t := by linarith
    have hmax : max (x 1 + s) (x 1 + x 0 / 2) ≤ max (x 1 + t) (x 1 + x 0 / 2) :=
      max_le_max hadd le_rfl
    have hr := ramp_mono hmax
    linarith
  have hd := monotone_derivative_nonneg
    ((hasDerivAt_id' (0 : ℝ)).sub (line_derivative hx direction 1)) hm
  linarith

noncomputable def entry (v : Plane) (i : Fin 2) : PlaneMap →L[ℝ] ℝ :=
  (coordinate i).comp (ContinuousLinearMap.apply ℝ Plane v)

lemma jacobian_le (F : Plane → Plane) (x : Plane) (ell : PlaneMap →L[ℝ] ℝ) (c : ℝ)
    (h : ∀ y, DifferentiableAt ℝ F y → ell (fderiv ℝ F y) ≤ c)
    {L : PlaneMap} (hL : L ∈ clarkeJacobian F x) : ell L ≤ c := by
  have hcomb (A B : PlaneMap) (hA : ell A ≤ c) (hB : ell B ≤ c)
      (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      ell (a • A + b • B) ≤ c := by
    rw [map_add, map_smul, map_smul]
    change a * ell A + b * ell B ≤ c
    calc
      _ ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left hA ha) (mul_le_mul_of_nonneg_left hB hb)
      _ = c := by rw [← add_mul, hab, one_mul]
  have hc : Convex ℝ {M : PlaneMap | ell M ≤ c} := by
    apply convex_iff_add_mem.mpr
    intros
    apply hcomb <;> assumption
  have hs : clarkeJacobian F x ⊆ {M : PlaneMap | ell M ≤ c} := by
    unfold clarkeJacobian
    refine convexHull_min ?_ hc
    rintro M ⟨u, hu, hd, hlim⟩
    change ell M ≤ c
    exact le_of_tendsto ((ell.continuous.tendsto M).comp hlim)
      (Eventually.of_forall fun j => h (u j) (hd j))
  exact hs hL

lemma jacobian_ge (F : Plane → Plane) (x : Plane) (ell : PlaneMap →L[ℝ] ℝ) (c : ℝ)
    (h : ∀ y, DifferentiableAt ℝ F y → c ≤ ell (fderiv ℝ F y))
    {L : PlaneMap} (hL : L ∈ clarkeJacobian F x) : c ≤ ell L := by
  have hh := jacobian_le F x (-ell) (-c) (fun y hy => by
    change -(ell (fderiv ℝ F y)) ≤ -c
    exact neg_le_neg (h y hy)) hL
  change -(ell L) ≤ -c at hh
  linarith

lemma forward_units (L : PlaneMap) (hL : L ∈ clarkeJacobian forwardMap (0 : Plane)) :
    IsUnit L := by
  have ha := jacobian_ge forwardMap 0 (entry axis0 0) 1
    (fun y hy => forward_diag_zero y hy) hL
  have hc := jacobian_ge forwardMap 0 (entry axis1 1) 1
    (fun y hy => forward_diag_one y hy) hL
  have hzu := jacobian_le forwardMap 0 (entry axis1 0) 0
    (fun y hy => (forward_off_diag y hy).le) hL
  have hzl := jacobian_ge forwardMap 0 (entry axis1 0) 0
    (fun y hy => (forward_off_diag y hy).ge) hL
  change 1 ≤ L axis0 0 at ha
  change 1 ≤ L axis1 1 at hc
  have hz : L axis1 0 = 0 := le_antisymm hzu hzl
  have ha' : L axis0 0 ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ha)
  have hc' : L axis1 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hc)
  rw [triangle_from_columns L hz]
  obtain ⟨hab, hba⟩ := triangle_inverse (L axis0 0) (L axis0 1) (L axis1 1) ha' hc'
  exact ⟨⟨_, _, hab, hba⟩, rfl⟩

lemma inverse_jacobian_bound (x : Plane) (L : PlaneMap)
    (hL : L ∈ clarkeJacobian inverseMap x) : L direction 1 ≤ 1 :=
  jacobian_le inverseMap x (entry direction 1) 1
    (fun y hy => inverse_derivative_bound y hy) hL

lemma derivative_negative {x : Plane} (hx0 : x 0 < 0) (hx1 : x 1 < 0) :
    HasFDerivAt forwardMap (triangle 1 0 1) x := by
  have hc : ContinuousAt (fun _ : Plane => (0 : ℝ)) x := continuousAt_const
  have h0 : ∀ᶠ y in nhds x, y 0 < 0 :=
    (coordinate 0).continuous.continuousAt.eventually_lt hc hx0
  have h1 : ∀ᶠ y in nhds x, y 1 < 0 :=
    (coordinate 1).continuous.continuousAt.eventually_lt hc hx1
  have heq : forwardMap =ᶠ[nhds x] (fun y : Plane => triangle 1 0 1 y) := by
    filter_upwards [h0, h1] with y hy0 hy1
    apply plane_ext
    · simp only [forward_zero, triangle_zero, ramp, max_eq_right hy0.le, add_zero, one_mul]
    · simp only [forward_one, triangle_one, ramp, max_eq_right hy0.le, max_eq_right hy1.le,
        add_zero, zero_mul, one_mul, zero_add]
  exact (triangle 1 0 1).hasFDerivAt.congr_of_eventuallyEq heq

lemma derivative_positive {x : Plane} (hx0 : 0 < x 0) (hx1 : 0 < x 1 + x 0) :
    HasFDerivAt forwardMap (triangle 2 1 2) x := by
  have hc : ContinuousAt (fun _ : Plane => (0 : ℝ)) x := continuousAt_const
  have hsum : Continuous (fun y : Plane => y 1 + y 0) :=
    (coordinate 1).continuous.add (coordinate 0).continuous
  have h0 : ∀ᶠ y in nhds x, 0 < y 0 :=
    hc.eventually_lt (coordinate 0).continuous.continuousAt hx0
  have h1 : ∀ᶠ y in nhds x, 0 < y 1 + y 0 :=
    hc.eventually_lt hsum.continuousAt hx1
  have heq : forwardMap =ᶠ[nhds x] (fun y : Plane => triangle 2 1 2 y) := by
    filter_upwards [h0, h1] with y hy0 hy1
    apply plane_ext
    · simp only [forward_zero, triangle_zero, ramp, max_eq_left hy0.le] <;> ring
    · simp only [forward_one, triangle_one, ramp, max_eq_left hy0.le, max_eq_left hy1.le] <;> ring
  exact (triangle 2 1 2).hasFDerivAt.congr_of_eventuallyEq heq

lemma ray_jacobian (L : PlaneMap) (v : Plane)
    (h : ∀ t : ℝ, 0 < t → HasFDerivAt forwardMap L (t • v)) :
    L ∈ clarkeJacobian forwardMap (0 : Plane) := by
  unfold clarkeJacobian
  apply subset_convexHull ℝ
  let t : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have ht : Tendsto t atTop (nhds (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : Tendsto (fun _ : ℕ => v) atTop (nhds v) := tendsto_const_nhds
  have hd (j : ℕ) : HasFDerivAt forwardMap L (t j • v) :=
    h (t j) (by
      dsimp [t]
      positivity)
  refine ⟨fun j => t j • v, ?_, fun j => (hd j).differentiableAt, ?_⟩
  · simpa only [zero_smul] using ht.smul hv
  · have heq : (fun j => fderiv ℝ forwardMap (t j • v)) = fun _ => L :=
      funext fun j => (hd j).fderiv
    rw [heq]
    exact tendsto_const_nhds

lemma negative_piece_mem : triangle 1 0 1 ∈ clarkeJacobian forwardMap (0 : Plane) := by
  apply ray_jacobian _ (pairVec (-1) (-1))
  intro t ht
  apply derivative_negative <;> simp only [vector_smul, pair_zero, pair_one] <;> linarith

lemma positive_piece_mem : triangle 2 1 2 ∈ clarkeJacobian forwardMap (0 : Plane) := by
  apply ray_jacobian _ axis0
  intro t ht
  apply derivative_positive <;> simpa only [vector_smul, axis0, pair_zero, pair_one,
    mul_zero, mul_one, zero_add] using ht

lemma midpoint_mem : triangle (3 / 2) (1 / 2) (3 / 2) ∈ clarkeJacobian forwardMap (0 : Plane) := by
  have hm : (1 / 2 : ℝ) • triangle 1 0 1 + (1 / 2 : ℝ) • triangle 2 1 2
      ∈ clarkeJacobian forwardMap (0 : Plane) := by
    apply (convex_iff_add_mem.mp (convex_convexHull ℝ _))
      negative_piece_mem positive_piece_mem <;> norm_num
  have heq : (1 / 2 : ℝ) • triangle 1 0 1 + (1 / 2 : ℝ) • triangle 2 1 2 =
      triangle (3 / 2) (1 / 2) (3 / 2) := by
    apply ContinuousLinearMap.ext
    intro v
    apply plane_ext <;> simp only [combination_apply, triangle_zero, triangle_one] <;> ring
  rwa [heq] at hm

end ClarkeInverseExample

open ClarkeInverseExample

theorem OMA.solution : type_of% @OMA.S_mo_266717.main := by
  intro claimed
  have heq := claimed 2 forwardMap inverseMap (0 : Plane)
    forward_lipschitz inverse_lipschitz inverse_left inverse_right forward_units
  let N : PlaneMap := triangle (1 / (3 / 2)) (-(1 / 2) / ((3 / 2) * (3 / 2))) (1 / (3 / 2))
  have hproducts : triangle (3 / 2) (1 / 2) (3 / 2) * N = 1 ∧
      N * triangle (3 / 2) (1 / 2) (3 / 2) = 1 :=
    triangle_inverse (3 / 2) (1 / 2) (3 / 2) (by norm_num) (by norm_num)
  have hN : N ∈ convexHull ℝ {T : PlaneMap | ∃ M ∈ clarkeJacobian forwardMap (0 : Plane),
      M * T = 1 ∧ T * M = 1} := by
    apply subset_convexHull ℝ
    exact ⟨triangle (3 / 2) (1 / 2) (3 / 2), midpoint_mem, hproducts⟩
  rw [← heq] at hN
  have hb := inverse_jacobian_bound (forwardMap 0) N hN
  norm_num [N, triangle_one, direction, pair_zero, pair_one] at hb
