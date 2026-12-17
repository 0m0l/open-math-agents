import OMAStatements.S_mo_205815

open OMA.S_mo_205815
open Set
open scoped BigOperators

namespace OMA.Mo205815

section HilbertGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def blend (x y : E) (t : ℝ) : E := (1 - t) • x + t • y

@[simp] lemma blend_zero (x y : E) : blend x y 0 = x := by simp [blend]

@[simp] lemma blend_one (x y : E) : blend x y 1 = y := by simp [blend]

@[simp] lemma blend_same (x : E) (t : ℝ) : blend x x t = x := by
  rw [blend, ← add_smul, sub_add_cancel, one_smul]

lemma blend_mem {S : Set E} (hS : Convex ℝ S) {x y : E}
    (hx : x ∈ S) (hy : y ∈ S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    blend x y t ∈ S :=
  hS hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

lemma blend_dist (x y : E) (s t : ℝ) :
    dist (blend x y s) (blend x y t) = |s - t| * dist x y := by
  have he : blend x y s - blend x y t = (s - t) • (y - x) := by
    unfold blend
    module
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm y x]

lemma blend_norm_sq (x y : E) (t : ℝ) :
    ‖blend x y t‖ ^ 2 =
      (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - (1 - t) * t * ‖x - y‖ ^ 2 := by
  unfold blend
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma blend_dist_sq (x y z : E) (t : ℝ) :
    dist (blend x y t) z ^ 2 =
      (1 - t) * dist x z ^ 2 + t * dist y z ^ 2 - (1 - t) * t * dist x y ^ 2 := by
  have he : blend x y t - z = blend (x - z) (y - z) t := by
    unfold blend
    module
  have hd : (x - z) - (y - z) = x - y := by abel
  simp only [dist_eq_norm, he, blend_norm_sq, hd]

lemma cat_of_convex {S : Set E} (hS : Convex ℝ S) : IsCAT0 ↥S := by
  classical
  constructor
  · intro x y
    by_cases hxy : x = y
    · subst y
      refine ⟨fun _ => x, rfl, rfl, ?_⟩
      intro s hs t ht
      have hs' : s = 0 := le_antisymm (by simpa using hs.2) hs.1
      have ht' : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      simp [hs', ht']
    · have hd : 0 < dist x y := dist_pos.mpr hxy
      let γ : ℝ → ↥S := fun t =>
        if ht : t ∈ Icc (0 : ℝ) (dist x y) then
          ⟨blend x.val y.val (t / dist x y),
            blend_mem hS x.property y.property
              ⟨div_nonneg ht.1 hd.le, (div_le_iff₀ hd).2 (by simpa using ht.2)⟩⟩
        else x
      have hzero : (0 : ℝ) ∈ Icc 0 (dist x y) := ⟨le_rfl, hd.le⟩
      have hend : dist x y ∈ Icc 0 (dist x y) := ⟨hd.le, le_rfl⟩
      refine ⟨γ, ?_, ?_, ?_⟩
      · apply Subtype.ext
        simp [γ, hzero]
      · apply Subtype.ext
        simp [γ, hend, hd.ne']
      · intro s hs t ht
        change dist (γ s).val (γ t).val = _
        simp only [γ, dif_pos hs, dif_pos ht, blend_dist]
        have he : dist x.val y.val = dist x y := rfl
        rw [he, ← sub_div, abs_div, abs_of_pos hd]
        field_simp [hd.ne']
  · intro x y
    let m : ↥S := ⟨blend x.val y.val (1 / 2),
      blend_mem hS x.property y.property ⟨by norm_num, by norm_num⟩⟩
    refine ⟨m, ?_, ?_, ?_⟩
    · change dist x.val (blend x.val y.val (1 / 2)) = dist x.val y.val / 2
      calc
        _ = |(0 : ℝ) - 1 / 2| * dist x.val y.val := by
          simpa only [blend_zero] using blend_dist x.val y.val 0 (1 / 2)
        _ = _ := by
          rw [show |(0 : ℝ) - 1 / 2| = 1 / 2 by norm_num]
          ring
    · change dist y.val (blend x.val y.val (1 / 2)) = dist x.val y.val / 2
      calc
        _ = |(1 : ℝ) - 1 / 2| * dist x.val y.val := by
          simpa only [blend_one] using blend_dist x.val y.val 1 (1 / 2)
        _ = _ := by
          rw [show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num]
          ring
    · intro z
      change dist z.val (blend x.val y.val (1 / 2)) ^ 2 ≤
        (dist z.val x.val ^ 2 + dist z.val y.val ^ 2) / 2 - dist x.val y.val ^ 2 / 4
      rw [dist_comm z.val (blend x.val y.val (1 / 2)), dist_comm z.val x.val,
        dist_comm z.val y.val]
      linarith only [blend_dist_sq x.val y.val z.val (1 / 2)]

lemma geodesic_val {S : Set E} {x y : ↥S} {γ : ℝ → ↥S}
    (hγ : IsGeodesicSeg x y γ) {t : ℝ} (ht : t ∈ Icc 0 (dist x y)) :
    (γ t).val = blend x.val y.val (t / dist x y) := by
  by_cases hd : dist x y = 0
  · have ht' : t = 0 := le_antisymm (hd ▸ ht.2) ht.1
    have hxy : x = y := dist_eq_zero.mp hd
    subst t
    rw [hγ.1, hxy, blend_same]
  · have hzero : (0 : ℝ) ∈ Icc 0 (dist x y) := ⟨le_rfl, dist_nonneg⟩
    have hend : dist x y ∈ Icc 0 (dist x y) := ⟨dist_nonneg, le_rfl⟩
    have hx : dist x.val (γ t).val = t := by
      have h := hγ.2.2 0 hzero t ht
      rw [hγ.1, zero_sub, abs_neg, abs_of_nonneg ht.1] at h
      exact h
    have hy : dist y.val (γ t).val = dist x y - t := by
      have h := hγ.2.2 (dist x y) hend t ht
      rw [hγ.2.1, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
      exact h
    have hxy : dist x.val y.val = dist x y := rfl
    have h := blend_dist_sq x.val y.val (γ t).val (t / dist x y)
    rw [hx, hy, hxy] at h
    have hz : dist (blend x.val y.val (t / dist x y)) (γ t).val ^ 2 = 0 :=
      h.trans (by field_simp [hd] <;> ring)
    exact (dist_eq_zero.mp (by nlinarith only [hz])).symm

lemma convex_image {S : Set E} (hS : Convex ℝ S) {C : Set ↥S}
    (hC : IsConvexSet C) : Convex ℝ (Subtype.val '' C) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  by_cases he : x = y
  · subst y
    rw [← add_smul, hab, one_smul]
    exact ⟨x, hx, rfl⟩
  · obtain ⟨γ, hγ⟩ := (cat_of_convex hS).1 x y
    have hd : 0 < dist x y := dist_pos.mpr he
    have hb' : b ≤ 1 := by linarith
    have ht : b * dist x y ∈ Icc 0 (dist x y) := by
      refine ⟨mul_nonneg hb hd.le, ?_⟩
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hb' hd.le
    refine ⟨γ (b * dist x y), hC x hx y hy γ hγ _ ht, ?_⟩
    have hr : b * dist x y / dist x y = b := by field_simp [hd.ne']
    rw [geodesic_val hγ ht, hr, blend, show 1 - b = a by linarith]

end HilbertGeometry

abbrev BlockIndex := Σ n : ℕ, Fin (n + 1)

abbrev Coordinate := Option (Option BlockIndex)

abbrev Hilbert := lp (fun _ : Coordinate => ℝ) 2

def blockCoord (n : ℕ) (i : Fin (n + 1)) : Coordinate := some (some ⟨n, i⟩)

noncomputable def width (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)

lemma one_le_width (n : ℕ) : 1 ≤ width n := by
  unfold width
  exact_mod_cast (show 1 ≤ n + 1 by omega)

lemma width_pos (n : ℕ) : 0 < width n := zero_lt_one.trans_le (one_le_width n)

noncomputable def axis (i : Coordinate) : Hilbert := by
  classical
  exact lp.single (E := fun _ : Coordinate => ℝ) 2 i (1 : ℝ)

noncomputable def coord (i : Coordinate) : Hilbert →L[ℝ] ℝ :=
  lp.evalCLM ℝ (fun _ : Coordinate => ℝ) 2 i

@[simp] lemma coord_axis_self (i : Coordinate) : coord i (axis i) = 1 := by
  classical
  change (lp.single 2 i (1 : ℝ) : Hilbert) i = 1
  exact lp.single_apply_self (E := fun _ : Coordinate => ℝ) 2 i 1

@[simp] lemma coord_axis_ne {i j : Coordinate} (h : i ≠ j) :
    coord i (axis j) = 0 := by
  classical
  change (lp.single 2 j (1 : ℝ) : Hilbert) i = 0
  exact lp.single_apply_ne (E := fun _ : Coordinate => ℝ) 2 j 1 h

lemma two_ennreal_pos : (0 : ENNReal) < 2 :=
  zero_lt_one.trans ENNReal.one_lt_two

@[simp] lemma norm_axis (i : Coordinate) : ‖axis i‖ = 1 := by
  classical
  unfold axis
  simpa only [norm_one] using
    (lp.norm_single (E := fun _ : Coordinate => ℝ) two_ennreal_pos i (1 : ℝ))

lemma coord_abs_le (i : Coordinate) (x : Hilbert) : |coord i x| ≤ ‖x‖ := by
  change |x i| ≤ ‖x‖
  simpa only [Real.norm_eq_abs] using
    (lp.norm_apply_le_norm (E := fun _ : Coordinate => ℝ) two_ennreal_pos.ne' x i)

noncomputable def generator (q : BlockIndex) : Hilbert :=
  axis (some none) + (width q.1)⁻¹ • axis (blockCoord q.1 q.2)

def seeds : Set Hilbert := insert (axis none) (insert (axis (some none)) (range generator))

def base : Set Hilbert := closure (convexHull ℝ seeds)

lemma base_convex : Convex ℝ base := (convex_convexHull ℝ seeds).closure

lemma mem_base_of_mem_seeds : seeds ⊆ base := fun _ h =>
  subset_closure (subset_convexHull ℝ seeds h)

lemma generator_mem_base (q : BlockIndex) : generator q ∈ base :=
  mem_base_of_mem_seeds (by
    exact mem_insert_of_mem _ (mem_insert_of_mem _ ⟨q, rfl⟩))

lemma height_axis_mem_base : axis none ∈ base :=
  mem_base_of_mem_seeds (mem_insert _ _)

lemma generator_dist (q : BlockIndex) :
    dist (generator q) (axis (some none)) = (width q.1)⁻¹ := by
  rw [generator, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_axis, mul_one,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (width_pos _))]

set_option maxHeartbeats 1000000 in
lemma seeds_totallyBounded : TotallyBounded seeds := by
  classical
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  let f : (Σ n : Fin N, Fin (n.val + 1)) → Hilbert :=
    fun q => generator ⟨q.1.val, q.2⟩
  let T := insert (axis none) (insert (axis (some none)) (range f))
  refine ⟨T, ((finite_range f).insert _).insert _, ?_⟩
  have hH : axis none ∈ T := mem_insert _ _
  have hP : axis (some none) ∈ T := mem_insert_of_mem _ (mem_insert _ _)
  intro x hx
  simp only [seeds, mem_insert_iff, mem_range] at hx
  rcases hx with rfl | rfl | ⟨q, rfl⟩
  · exact mem_iUnion₂.2 ⟨_, hH, by simpa only [Metric.mem_ball, dist_self]⟩
  · exact mem_iUnion₂.2 ⟨_, hP, by simpa only [Metric.mem_ball, dist_self]⟩
  · by_cases hq : q.1 < N
    · have hmem : generator q ∈ T := by
        apply mem_insert_of_mem
        apply mem_insert_of_mem
        exact ⟨⟨⟨q.1, hq⟩, q.2⟩, by cases q; rfl⟩
      exact mem_iUnion₂.2 ⟨_, hmem, by simpa only [Metric.mem_ball, dist_self]⟩
    · refine mem_iUnion₂.2 ⟨_, hP, ?_⟩
      rw [Metric.mem_ball, generator_dist]
      have hcast : (N : ℝ) ≤ (q.1 : ℝ) := by
        exact_mod_cast (Nat.le_of_not_gt hq)
      have hw : ε⁻¹ < width q.1 := by
        simp only [width, Nat.cast_add, Nat.cast_one]
        linarith
      have hm : 1 < width q.1 * ε :=
        (div_lt_iff₀ hε).1 (by simpa only [one_div] using hw)
      rw [← one_div]
      exact (div_lt_iff₀ (width_pos _)).2 (by simpa only [mul_comm] using hm)

lemma base_compact : IsCompact base :=
  seeds_totallyBounded.convexHull.closure.isCompact_of_isClosed isClosed_closure

noncomputable def level : Hilbert →L[ℝ] ℝ := coord none + coord (some none)

lemma level_apply (x : Hilbert) : level x = coord none x + coord (some none) x := rfl

lemma level_base {x : Hilbert} (hx : x ∈ base) : level x = 1 := by
  let F : Set Hilbert := {x | level x = 1}
  have hclosed : IsClosed F := isClosed_eq level.continuous continuous_const
  have hconv : Convex ℝ F := by
    intro x hx y hy a b ha hb hab
    change level x = 1 at hx
    change level y = 1 at hy
    change level (a • x + b • y) = 1
    simpa only [map_add, map_smul, smul_eq_mul, hx, hy, mul_one] using hab
  have hsub : seeds ⊆ F := by
    intro y hy
    simp only [seeds, mem_insert_iff, mem_range] at hy
    change level y = 1
    rcases hy with rfl | rfl | ⟨q, rfl⟩
    · simp [level_apply]
    · simp [level_apply]
    · simp [level_apply, generator, blockCoord, smul_eq_mul]
  exact closure_minimal (convexHull_min hsub hconv) hclosed hx

lemma level_le (x : Hilbert) : level x ≤ 2 * ‖x‖ := by
  have h₁ := (le_abs_self (coord none x)).trans (coord_abs_le none x)
  have h₂ := (le_abs_self (coord (some none) x)).trans (coord_abs_le (some none) x)
  rw [level_apply]
  linarith

def cone : Set Hilbert := {x | ∃ b : ℝ, ∃ k ∈ base, 0 ≤ b ∧ x = b • k}

lemma base_subset_cone : base ⊆ cone := fun x hx =>
  ⟨1, x, hx, zero_le_one, by simp⟩

lemma cone_smul {x : Hilbert} {a : ℝ} (ha : 0 ≤ a) (hx : x ∈ cone) :
    a • x ∈ cone := by
  obtain ⟨b, k, hk, hb, rfl⟩ := hx
  exact ⟨a * b, k, hk, mul_nonneg ha hb, smul_smul _ _ _⟩

lemma cone_add {x y : Hilbert} (hx : x ∈ cone) (hy : y ∈ cone) : x + y ∈ cone := by
  obtain ⟨a, u, hu, ha, rfl⟩ := hx
  obtain ⟨b, v, hv, hb, rfl⟩ := hy
  by_cases h : a + b = 0
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    exact ⟨0, u, hu, le_rfl, by simp [ha', hb']⟩
  · have hp : 0 < a + b :=
      lt_of_le_of_ne (add_nonneg ha hb) (fun he => h he.symm)
    have hc : (a / (a + b)) • u + (b / (a + b)) • v ∈ base :=
      base_convex hu hv (div_nonneg ha hp.le) (div_nonneg hb hp.le) (by
        rw [← add_div, div_self h])
    refine ⟨a + b, _, hc, hp.le, ?_⟩
    have h₁ : (a + b) * (a / (a + b)) = a := by field_simp [h] <;> ring
    have h₂ : (a + b) * (b / (a + b)) = b := by field_simp [h] <;> ring
    rw [smul_add, smul_smul, smul_smul, h₁, h₂]

noncomputable def prob (n : ℕ) (i : Fin (n + 1)) : Hilbert →L[ℝ] ℝ :=
  ((width n) ^ 2)⁻¹ • coord (blockCoord n i)

lemma prob_apply (n : ℕ) (i : Fin (n + 1)) (x : Hilbert) :
    prob n i x = coord (blockCoord n i) x / (width n) ^ 2 := by
  change ((width n) ^ 2)⁻¹ * coord (blockCoord n i) x = _
  rw [div_eq_mul_inv, mul_comm]

noncomputable def mass (n : ℕ) : Hilbert →L[ℝ] ℝ := ∑ i, prob n i

lemma mass_apply (n : ℕ) (x : Hilbert) : mass n x = ∑ i, prob n i x := by
  rw [mass, ContinuousLinearMap.sum_apply]

noncomputable def sample (n : ℕ) (i : Option (Fin (n + 1))) (x : Hilbert) : ℝ :=
  match i with
  | none => 1 - mass n x
  | some j => prob n j x

lemma sample_continuous (n : ℕ) (i : Option (Fin (n + 1))) : Continuous (sample n i) := by
  cases i with
  | none => exact continuous_const.sub (mass n).continuous
  | some j => exact (prob n j).continuous

lemma sample_combo (n : ℕ) (i : Option (Fin (n + 1))) (x y : Hilbert)
    {a b : ℝ} (hab : a + b = 1) :
    sample n i (a • x + b • y) = a * sample n i x + b * sample n i y := by
  cases i with
  | none =>
    simp only [sample, map_add, map_smul, smul_eq_mul]
    linarith only [hab]
  | some j => simp [sample, smul_eq_mul]

lemma sample_add_axis (n : ℕ) (i : Option (Fin (n + 1))) (x : Hilbert) :
    sample n i (x + axis none) = sample n i x := by
  have hp (j : Fin (n + 1)) : prob n j (axis none) = 0 := by
    simp [prob_apply, blockCoord]
  have hm : mass n (axis none) = 0 := by simp [mass_apply, hp]
  cases i with
  | none => simp [sample, hm]
  | some j => simp [sample, hp]

def constraints : Set Hilbert := {x | ∀ n i, 0 ≤ sample n i x}

lemma constraints_closed : IsClosed constraints := by
  have he : constraints = ⋂ n, ⋂ i, {x : Hilbert | 0 ≤ sample n i x} := by
    ext x
    simp [constraints]
  rw [he]
  exact isClosed_iInter fun n => isClosed_iInter fun i =>
    isClosed_le continuous_const (sample_continuous n i)

def domain : Set Hilbert := cone ∩ constraints

abbrev Point := ↥domain

lemma domain_convex : Convex ℝ domain := by
  intro x hx y hy a b ha hb hab
  refine ⟨cone_add (cone_smul ha hx.1) (cone_smul hb hy.1), ?_⟩
  intro n i
  rw [sample_combo n i x y hab]
  exact add_nonneg (mul_nonneg ha (hx.2 n i)) (mul_nonneg hb (hy.2 n i))

lemma add_height_mem {x : Hilbert} (hx : x ∈ domain) : x + axis none ∈ domain := by
  refine ⟨cone_add hx.1 (base_subset_cone height_axis_mem_base), ?_⟩
  intro n i
  rw [sample_add_axis]
  exact hx.2 n i

def coneSlice (R : ℝ) : Set Hilbert :=
  (fun p : ℝ × Hilbert => p.1 • p.2) '' (Icc 0 R ×ˢ base)

lemma coneSlice_compact (R : ℝ) : IsCompact (coneSlice R) :=
  (isCompact_Icc.prod base_compact).image (continuous_fst.smul continuous_snd)

set_option maxHeartbeats 1000000 in
instance pointProper : ProperSpace Point where
  isCompact_closedBall x r := by
    let R : ℝ := 2 * (‖x.val‖ + r)
    apply Subtype.isCompact_iff.2
    have he : Subtype.val '' Metric.closedBall x r =
        coneSlice R ∩ (constraints ∩ Metric.closedBall x.val r) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hdist : dist z.val x.val ≤ r := hz
        have hnorm : ‖z.val‖ ≤ ‖x.val‖ + r := by
          have ht := norm_add_le (z.val - x.val) x.val
          rw [sub_add_cancel] at ht
          rw [dist_eq_norm] at hdist
          linarith
        obtain ⟨b, k, hk, hb, heq⟩ := z.property.1
        have hlevel : level z.val = b := by
          rw [heq, map_smul, smul_eq_mul, level_base hk, mul_one]
        have hbR : b ≤ R := by
          dsimp [R]
          linarith only [level_le z.val, hlevel, hnorm]
        exact ⟨⟨(b, k), ⟨⟨hb, hbR⟩, hk⟩, heq.symm⟩, z.property.2, hdist⟩
      · rintro ⟨⟨⟨b, k⟩, ⟨hb, hk⟩, rfl⟩, hy, hdist⟩
        exact ⟨⟨b • k, ⟨⟨b, k, hk, hb.1, rfl⟩, hy⟩⟩, hdist, rfl⟩
    rw [he]
    exact (coneSlice_compact R).inter_right (constraints_closed.inter Metric.isClosed_closedBall)

def A : Set Point := {x | ∀ n, ∃ i, Real.exp (-coord none x.val) ≤ sample n i x.val}

lemma exp_neg_one_bound : 2 * Real.exp (-1) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos 1)).2
  linarith only [Real.add_one_le_exp (1 : ℝ)]

set_option maxHeartbeats 1500000 in
lemma quasi_A : IsQuasiConvex A 1 := by
  intro x hx y hy γ hγ t ht
  by_cases hd : dist x y = 0
  · have ht' : t = 0 := le_antisymm (hd ▸ ht.2) ht.1
    rw [ht', hγ.1]
    exact ⟨x, hx, by simp⟩
  · have hd' : 0 < dist x y :=
      lt_of_le_of_ne dist_nonneg (fun he => hd he.symm)
    let b := t / dist x y
    let a := 1 - b
    have hb : 0 ≤ b := div_nonneg ht.1 hd'.le
    have hb' : b ≤ 1 := (div_le_iff₀ hd').2 (by simpa using ht.2)
    have ha : 0 ≤ a := sub_nonneg.mpr hb'
    have hab : a + b = 1 := sub_add_cancel _ _
    have hv : (γ t).val = a • x.val + b • y.val := geodesic_val hγ ht
    let w : Point := ⟨(γ t).val + axis none, add_height_mem (γ t).property⟩
    refine ⟨w, ?_, ?_⟩
    · intro n
      obtain ⟨i, hi⟩ := hx n
      obtain ⟨j, hj⟩ := hy n
      let u := a * coord none x.val + b * coord none y.val
      have hw : coord none w.val = u + 1 := by
        change coord none ((γ t).val + axis none) = u + 1
        rw [hv]
        simp [u, smul_eq_mul]
      have hs (k : Option (Fin (n + 1))) :
          sample n k w.val = a * sample n k x.val + b * sample n k y.val := by
        change sample n k ((γ t).val + axis none) = _
        rw [sample_add_axis, hv, sample_combo n k x.val y.val hab]
      have hexp : Real.exp (-u) ≤
          a * Real.exp (-coord none x.val) + b * Real.exp (-coord none y.val) := by
        have hh := convexOn_exp.2
          (mem_univ (-coord none x.val)) (mem_univ (-coord none y.val)) ha hb hab
        change Real.exp (a * (-coord none x.val) + b * (-coord none y.val)) ≤
          a * Real.exp (-coord none x.val) + b * Real.exp (-coord none y.val) at hh
        rwa [show a * (-coord none x.val) + b * (-coord none y.val) = -u by
          dsimp [u]
          ring] at hh
      have htwo : 2 * Real.exp (-coord none w.val) ≤ Real.exp (-u) := by
        rw [hw, show -(u + 1) = -u + (-1) by ring, Real.exp_add]
        calc
          _ = Real.exp (-u) * (2 * Real.exp (-1)) := by ring
          _ ≤ Real.exp (-u) * 1 :=
            mul_le_mul_of_nonneg_left exp_neg_one_bound (Real.exp_nonneg _)
          _ = _ := mul_one _
      have hL : a * Real.exp (-coord none x.val) ≤ sample n i w.val := by
        rw [hs i]
        exact (mul_le_mul_of_nonneg_left hi ha).trans
          (le_add_of_nonneg_right (mul_nonneg hb (y.property.2 n i)))
      have hR : b * Real.exp (-coord none y.val) ≤ sample n j w.val := by
        rw [hs j]
        exact (mul_le_mul_of_nonneg_left hj hb).trans
          (le_add_of_nonneg_left (mul_nonneg ha (x.property.2 n j)))
      have hsum := htwo.trans (hexp.trans (add_le_add hL hR))
      by_cases h : Real.exp (-coord none w.val) ≤ sample n i w.val
      · exact ⟨i, h⟩
      · refine ⟨j, ?_⟩
        linarith only [hsum, lt_of_not_ge h]
    · change dist (γ t).val ((γ t).val + axis none) ≤ 1
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_axis]

noncomputable def vertex (n : ℕ) (i : Fin (n + 1)) : Hilbert :=
  (width n) ^ 3 • axis (some none) + (width n) ^ 2 • axis (blockCoord n i)

lemma vertex_in_cone (n : ℕ) (i : Fin (n + 1)) : vertex n i ∈ cone := by
  have h : (width n) ^ 3 * (width n)⁻¹ = (width n) ^ 2 := by
    field_simp [(width_pos n).ne'] <;> ring
  have he : (width n) ^ 3 • generator ⟨n, i⟩ = vertex n i := by
    change (width n) ^ 3 •
      (axis (some none) + (width n)⁻¹ • axis (blockCoord n i)) = _
    rw [smul_add, smul_smul, h, vertex]
  rw [← he]
  exact cone_smul (pow_nonneg (width_pos n).le _) (base_subset_cone (generator_mem_base _))

@[simp] lemma height_vertex (n : ℕ) (i : Fin (n + 1)) :
    coord none (vertex n i) = 0 := by
  simp [vertex, blockCoord, smul_eq_mul]

lemma prob_vertex_same (n : ℕ) (i j : Fin (n + 1)) :
    prob n j (vertex n i) = if j = i then 1 else 0 := by
  have hp : blockCoord n j ≠ (some none : Coordinate) := by simp [blockCoord]
  by_cases h : j = i
  · subst j
    rw [if_pos rfl, prob_apply]
    have hc : coord (blockCoord n i) (vertex n i) = width n ^ 2 := by
      simp [vertex, blockCoord, smul_eq_mul]
    rw [hc, div_self (pow_ne_zero _ (width_pos n).ne')]
  · have hh : blockCoord n j ≠ blockCoord n i := by
      intro he
      apply h
      simpa [blockCoord] using he
    simp [prob_apply, vertex, h, coord_axis_ne hp, coord_axis_ne hh, smul_eq_mul]

lemma prob_vertex_other {m n : ℕ} (h : m ≠ n) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    prob m j (vertex n i) = 0 := by
  have hp : blockCoord m j ≠ (some none : Coordinate) := by simp [blockCoord]
  have hh : blockCoord m j ≠ blockCoord n i := by
    intro he
    have he' : (⟨m, j⟩ : BlockIndex) = ⟨n, i⟩ := Option.some.inj (Option.some.inj he)
    exact h (congrArg Sigma.fst he')
  simp [prob_apply, vertex, coord_axis_ne hp, coord_axis_ne hh, smul_eq_mul]

lemma mass_vertex_same (n : ℕ) (i : Fin (n + 1)) : mass n (vertex n i) = 1 := by
  simp [mass_apply, prob_vertex_same]

lemma mass_vertex_other {m n : ℕ} (h : m ≠ n) (i : Fin (n + 1)) :
    mass m (vertex n i) = 0 := by
  simp [mass_apply, prob_vertex_other h]

lemma vertex_mem (n : ℕ) (i : Fin (n + 1)) : vertex n i ∈ domain := by
  refine ⟨vertex_in_cone n i, ?_⟩
  intro m j
  by_cases h : m = n
  · subst m
    cases j with
    | none => simp [sample, mass_vertex_same]
    | some j =>
      by_cases hj : j = i <;> simp [sample, prob_vertex_same, hj]
  · cases j with
    | none => simp [sample, mass_vertex_other h]
    | some j => simp [sample, prob_vertex_other h]

noncomputable def vertexPoint (n : ℕ) (i : Fin (n + 1)) : Point :=
  ⟨vertex n i, vertex_mem n i⟩

lemma vertexPoint_mem_A (n : ℕ) (i : Fin (n + 1)) : vertexPoint n i ∈ A := by
  intro m
  by_cases h : m = n
  · subst m
    exact ⟨some i, by simp [vertexPoint, sample, prob_vertex_same]⟩
  · exact ⟨none, by simp [vertexPoint, sample, mass_vertex_other h]⟩

noncomputable def center (n : ℕ) : Hilbert := ∑ i, (width n)⁻¹ • vertex n i

lemma weight_sum (n : ℕ) : (∑ _ : Fin (n + 1), (width n)⁻¹) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (width_pos n).ne'

lemma center_mem (n : ℕ) : center n ∈ domain := by
  unfold center
  exact domain_convex.sum_mem
    (fun _ _ => inv_nonneg.mpr (width_pos n).le) (weight_sum n) (fun i _ => vertex_mem n i)

noncomputable def centerPoint (n : ℕ) : Point := ⟨center n, center_mem n⟩

lemma centerPoint_mem_hull (n : ℕ) : centerPoint n ∈ hull A := by
  change centerPoint n ∈ ⋂₀ {C : Set Point | IsConvexSet C ∧ A ⊆ C}
  apply mem_sInter.2
  intro C hC
  change IsConvexSet C ∧ A ⊆ C at hC
  have hc : Convex ℝ (Subtype.val '' C) := convex_image domain_convex hC.1
  have hmem (i : Fin (n + 1)) : vertex n i ∈ Subtype.val '' C :=
    ⟨vertexPoint n i, hC.2 (vertexPoint_mem_A n i), rfl⟩
  have hm : center n ∈ Subtype.val '' C := by
    unfold center
    exact hc.sum_mem
      (fun _ _ => inv_nonneg.mpr (width_pos n).le) (weight_sum n) (fun i _ => hmem i)
  obtain ⟨p, hp, he⟩ := hm
  have hp' : p = centerPoint n := Subtype.ext he
  exact hp' ▸ hp

lemma height_center (n : ℕ) : coord none (center n) = 0 := by
  simp [center, map_sum, smul_eq_mul]

lemma prob_center (n : ℕ) (i : Fin (n + 1)) :
    prob n i (center n) = (width n)⁻¹ := by
  simp [center, map_sum, smul_eq_mul, prob_vertex_same, mul_ite]

lemma mass_center (n : ℕ) : mass n (center n) = 1 := by
  rw [mass_apply]
  simp only [prob_center]
  exact weight_sum n

set_option maxHeartbeats 1000000 in
lemma center_far (R : ℝ) (hR : 0 ≤ R) :
    ∃ p ∈ hull A, ∀ x ∈ A, ¬ dist p x ≤ R := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((R + 1) / Real.exp (-R))
  have hw : (R + 1) / Real.exp (-R) < width n := by
    simp only [width, Nat.cast_add, Nat.cast_one]
    linarith
  have hsmall : (R + 1) / width n < Real.exp (-R) := by
    have hh := (div_lt_iff₀ (Real.exp_pos (-R))).1 hw
    exact (div_lt_iff₀ (width_pos n)).2 (by simpa only [mul_comm] using hh)
  refine ⟨centerPoint n, centerPoint_mem_hull n, ?_⟩
  intro x hx hdist
  have hd : ‖x.val - center n‖ ≤ R := by
    rw [← dist_eq_norm]
    change dist x (centerPoint n) ≤ R
    rwa [dist_comm]
  have hh : coord none x.val ≤ R := by
    have hb := (le_abs_self (coord none (x.val - center n))).trans
      ((coord_abs_le none _).trans hd)
    simpa only [map_sub, height_center, sub_zero] using hb
  have hp (i : Fin (n + 1)) :
      |prob n i x.val - (width n)⁻¹| ≤ R / (width n) ^ 2 := by
    rw [← prob_center n i, ← map_sub, prob_apply, abs_div,
      abs_of_nonneg (sq_nonneg (width n))]
    exact div_le_div_of_nonneg_right ((coord_abs_le (blockCoord n i) _).trans hd)
      (sq_nonneg _)
  have hden : width n ≤ (width n) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (one_le_width n)) (width_pos n).le]
  have hscale : R / (width n) ^ 2 ≤ R / width n :=
    div_le_div_of_nonneg_left hR (width_pos n) hden
  have hmissing : 1 - mass n x.val ≤ R / width n := by
    have hi (i : Fin (n + 1)) :
        (width n)⁻¹ - prob n i x.val ≤ R / (width n) ^ 2 := by
      linarith only [(abs_le.mp (hp i)).1]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
    rw [Finset.sum_sub_distrib, weight_sum, ← mass_apply] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have he : width n * (R / (width n) ^ 2) = R / width n := by
      field_simp [(width_pos n).ne'] <;> ring
    exact hsum.trans_eq he
  have hbound (i : Option (Fin (n + 1))) :
      sample n i x.val ≤ (R + 1) / width n := by
    cases i with
    | none =>
      change 1 - mass n x.val ≤ _
      exact hmissing.trans (div_le_div_of_nonneg_right (by linarith) (width_pos n).le)
    | some j =>
      change prob n j x.val ≤ _
      have hj := (abs_le.mp (hp j)).2
      rw [add_div, one_div]
      linarith only [hj, hscale]
  obtain ⟨i, hi⟩ := hx n
  exact (not_lt_of_ge ((Real.exp_le_exp.mpr (neg_le_neg hh)).trans
    (hi.trans (hbound i)))) hsmall

end OMA.Mo205815

open OMA.Mo205815

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_205815.main) := by
  intro h
  obtain ⟨r, hr⟩ := h Point (cat_of_convex domain_convex) A ⟨1, quasi_A⟩
  obtain ⟨p, hp, hfar⟩ := center_far (max r 0) (le_max_right r 0)
  obtain ⟨x, hx, hd⟩ := hr p hp
  exact hfar x hx (hd.trans (le_max_left r 0))
