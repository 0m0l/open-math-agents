import OMAStatements.S_mo_486994

open Set Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_486994

private def dot (u v : ℝ) (p : Plane) : ℝ := u * p.1 + v * p.2

private lemma origin_mem : (0 : Plane) ∈ disk := by
  norm_num [disk]

private lemma disk_convex : Convex ℝ disk := by
  intro x hx y hy a b ha hb hab
  change x.1 ^ 2 + x.2 ^ 2 ≤ 1 at hx
  change y.1 ^ 2 + y.2 ^ 2 ≤ 1 at hy
  change (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 ≤ 1
  have h := add_nonneg (sq_nonneg (x.1 - y.1)) (sq_nonneg (x.2 - y.2))
  calc
    _ = a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2) -
        (a * b) * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
      linear_combination
        (a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2)) * hab
    _ ≤ 1 := by
      linarith [mul_nonneg (mul_nonneg ha hb) h,
        mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

private lemma disk_compact : IsCompact disk := by
  have hc : IsClosed disk := isClosed_le (by fun_prop) continuous_const
  have hs : disk ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    intro x hx
    change x.1 ^ 2 + x.2 ^ 2 ≤ 1 at hx
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    all_goals
      by_contra! h
      nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hc hs

private lemma hull_closed (r : ℝ) : IsClosed (hull r) := by
  let f : ℝ × Plane → Plane := fun q => AffineMap.lineMap (r, 0) q.2 q.1
  have hf : Continuous f := by
    simp only [f, AffineMap.lineMap_apply]
    fun_prop
  have heq : hull r = f '' (Icc (0 : ℝ) 1 ×ˢ disk) := by
    rw [hull, convexHull_insert ⟨0, origin_mem⟩, disk_convex.convexHull_eq]
    ext x
    simp only [mem_convexJoin, mem_singleton_iff, exists_eq_left, segment_eq_image_lineMap,
      mem_image, mem_prod]
    constructor
    · rintro ⟨p, hp, t, ht, rfl⟩
      exact ⟨(t, p), ⟨ht, hp⟩, rfl⟩
    · rintro ⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩
      exact ⟨p, hp, t, ht, rfl⟩
  rw [heq]
  exact ((isCompact_Icc.prod disk_compact).image hf).isClosed

private lemma disk_support (u v : ℝ) {p : Plane} (hp : p ∈ disk) :
    dot u v p ≤ Real.sqrt (u ^ 2 + v ^ 2) := by
  change p.1 ^ 2 + p.2 ^ 2 ≤ 1 at hp
  have hn : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  have hs : (dot u v p) ^ 2 ≤ u ^ 2 + v ^ 2 := by
    dsimp [dot]
    nlinarith [sq_nonneg (u * p.2 - v * p.1),
      mul_nonneg hn (sub_nonneg.mpr hp)]
  nlinarith [Real.sq_sqrt hn, Real.sqrt_nonneg (u ^ 2 + v ^ 2)]

private lemma disk_support_attained (u v : ℝ) :
    ∃ p ∈ disk, dot u v p = Real.sqrt (u ^ 2 + v ^ 2) := by
  let s := Real.sqrt (u ^ 2 + v ^ 2)
  have hs : s ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hz : s = 0
  · refine ⟨0, origin_mem, ?_⟩
    change dot u v 0 = s
    simp [dot, hz]
  · refine ⟨(u / s, v / s), ?_, ?_⟩
    · change (u / s) ^ 2 + (v / s) ^ 2 ≤ 1
      rw [div_pow, div_pow, ← add_div, ← hs, div_self (pow_ne_zero _ hz)]
    · change u * (u / s) + v * (v / s) = s
      field_simp
      nlinarith

private lemma hull_support (r u v : ℝ) {x : Plane} (hx : x ∈ hull r) :
    dot u v x ≤ max (Real.sqrt (u ^ 2 + v ^ 2)) (r * u) := by
  apply convexHull_min (s := insert (r, 0) disk) _ _ hx
  · intro p hp
    rcases mem_insert_iff.mp hp with rfl | hp
    · change dot u v (r, 0) ≤ max (Real.sqrt (u ^ 2 + v ^ 2)) (r * u)
      simp [dot, mul_comm]
    · exact (disk_support u v hp).trans (le_max_left _ _)
  · intro p hp q hq c d hc hd hcd
    change dot u v p ≤ _ at hp
    change dot u v q ≤ _ at hq
    change dot u v (c • p + d • q) ≤ _
    have heq : dot u v (c • p + d • q) = c * dot u v p + d * dot u v q := by
      change u * (c * p.1 + d * q.1) + v * (c * p.2 + d * q.2) = _
      unfold dot
      ring
    rw [heq]
    calc
      _ ≤ c * max (Real.sqrt (u ^ 2 + v ^ 2)) (r * u) +
          d * max (Real.sqrt (u ^ 2 + v ^ 2)) (r * u) :=
        add_le_add (mul_le_mul_of_nonneg_left hp hc) (mul_le_mul_of_nonneg_left hq hd)
      _ = _ := by rw [← add_mul, hcd, one_mul]

private lemma translation_bound (r a b c : ℝ) (hr : 1 < r)
    (h : (fun p : Plane => (c + a * p.1, b * p.2)) '' disk ⊆ hull r) :
    a - 1 ≤ c := by
  have hp : ((-1, 0) : Plane) ∈ disk := by norm_num [disk]
  have hh := hull_support r (-1) 0 (h (mem_image_of_mem _ hp))
  norm_num [dot, max_eq_left (show -(r : ℝ) ≤ 1 by linarith)] at hh
  linarith

private lemma hull_of_unit_support (r : ℝ) (x : Plane)
    (h : ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 → dot u v x ≤ max 1 (r * u)) :
    x ∈ hull r := by
  by_contra hnot
  obtain ⟨f, c, hsmall, hlarge⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) (hull_closed r) hnot
  let u : ℝ := f (1, 0)
  let v : ℝ := f (0, 1)
  have hlinear (p : Plane) : f p = dot u v p := by
    have hp : p = p.1 • ((1, 0) : Plane) + p.2 • ((0, 1) : Plane) := by
      ext <;> simp
    calc
      _ = f (p.1 • ((1, 0) : Plane) + p.2 • ((0, 1) : Plane)) := congrArg f hp
      _ = _ := by
        simp only [map_add, map_smul, smul_eq_mul, dot, u, v]
        ring
  have hd : disk ⊆ hull r := fun z hz => subset_convexHull ℝ _ (mem_insert_of_mem _ hz)
  have hr : (r, 0) ∈ hull r := subset_convexHull ℝ _ (mem_insert _ _)
  have h0 := hsmall 0 (hd origin_mem)
  let s := Real.sqrt (u ^ 2 + v ^ 2)
  have he : s ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hs : 0 < s := by
    have hsn : 0 ≤ s := Real.sqrt_nonneg _
    by_contra! hh
    have hz : s = 0 := le_antisymm hh hsn
    have hu : u = 0 := by nlinarith [sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u]
    rw [hlinear, hu, hv] at hlarge
    simp [dot] at hlarge
    exact (not_lt_of_ge hlarge.le) (by simpa using h0)
  have hunit : (u / s) ^ 2 + (v / s) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← he, div_self (pow_ne_zero _ hs.ne')]
  have hx := h (u / s) (v / s) hunit
  have hscaled : dot u v x ≤ max s (r * u) := by
    rcases le_max_iff.mp hx with hl | hl
    · apply (le_max_left s (r * u)).trans' _
      change (u / s) * x.1 + (v / s) * x.2 ≤ 1 at hl
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hs] at hl
      simpa [dot] using hl
    · apply (le_max_right s (r * u)).trans' _
      change (u / s) * x.1 + (v / s) * x.2 ≤ r * (u / s) at hl
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← mul_div_assoc,
        div_le_div_iff_of_pos_right hs] at hl
      exact hl
  obtain ⟨z, hz, hz'⟩ := disk_support_attained u v
  have hsz : s < c := by
    have := hsmall z (hd hz)
    rwa [hlinear, hz'] at this
  have hrt : r * u < c := by
    have := hsmall _ hr
    simpa [hlinear, dot, mul_comm] using this
  rw [hlinear] at hlarge
  exact (not_lt_of_ge hscaled) (lt_trans (max_lt hsz hrt) hlarge)

private lemma deform_contained (r a b : ℝ) (hr : 1 < r) (ha : 1 ≤ a)
    (_hb : 0 < b) (_hb' : b ≤ 1) :
    deform a b '' disk ⊆ hull r ↔ 2 * (a - 1) ≤ (r - 1) * (1 - b ^ 2) := by
  constructor
  · intro h
    let v := Real.sqrt (r ^ 2 - 1)
    have hv : v ^ 2 = r ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have hs : Real.sqrt (1 ^ 2 + v ^ 2) = r := by
      rw [hv, show (1 : ℝ) ^ 2 + (r ^ 2 - 1) = r ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    obtain ⟨p, hp, hp'⟩ := disk_support_attained a (b * v)
    have hy := hull_support r 1 v (h (mem_image_of_mem (deform a b) hp))
    rw [hs, mul_one, max_self] at hy
    have heq : dot 1 v (deform a b p) = (a - 1) + dot a (b * v) p := by
      simp only [dot, deform]
      ring
    rw [heq, hp'] at hy
    have hsq := Real.sq_sqrt (show 0 ≤ a ^ 2 + (b * v) ^ 2 by positivity)
    have hpoly : 0 ≤ (r + 1) * ((r - 1) * (1 - b ^ 2) - 2 * (a - 1)) := by
      calc
        0 ≤ (r - (a - 1)) ^ 2 - (Real.sqrt (a ^ 2 + (b * v) ^ 2)) ^ 2 := by
          have := Real.sqrt_nonneg (a ^ 2 + (b * v) ^ 2)
          nlinarith
        _ = _ := by
          rw [hsq]
          linear_combination -(b ^ 2) * hv
    have := nonneg_of_mul_nonneg_right hpoly (show 0 < r + 1 by linarith)
    linarith
  · intro h
    rintro _ ⟨p, hp, rfl⟩
    apply hull_of_unit_support
    intro u v huv
    let M := max 1 (r * u)
    have hb2 : b ^ 2 ≤ 1 := by nlinarith [_hb, _hb']
    have hcoef : 0 ≤ 2 * a - 1 - b ^ 2 := by linarith
    have hr0 : 0 < r := by linarith
    have hrA : 0 ≤ r - (a - 1) := by
      have := mul_nonneg (sub_nonneg.mpr hr.le) (sq_nonneg b)
      nlinarith
    have hdiff : 0 ≤ M - (a - 1) * u := by
      by_cases hu : 0 ≤ u
      · have := mul_nonneg hrA hu
        have : r * u ≤ M := le_max_right _ _
        linarith
      · have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) (le_of_not_ge hu)
        have : 1 ≤ M := le_max_left _ _
        linarith
    have hsq : (a * u) ^ 2 + (b * v) ^ 2 ≤ (M - (a - 1) * u) ^ 2 := by
      by_cases hu : r * u ≤ 1
      · have hu' : -1 ≤ u := by nlinarith [sq_nonneg v]
        have hprod := mul_nonneg hcoef (sub_nonneg.mpr hu)
        have hinner : 0 ≤ (1 - b ^ 2) - (2 * a - 1 - b ^ 2) * u := by
          apply nonneg_of_mul_nonneg_right _ hr0
          nlinarith
        dsimp [M]
        rw [max_eq_left hu]
        have heq :
            (1 - (a - 1) * u) ^ 2 - ((a * u) ^ 2 + (b * v) ^ 2) =
            (1 + u) * ((1 - b ^ 2) - (2 * a - 1 - b ^ 2) * u) := by
          linear_combination -(b ^ 2) * huv
        linarith [mul_nonneg (show 0 ≤ 1 + u by linarith) hinner]
      · have hu' : 1 ≤ r * u := (le_of_not_ge hu)
        have hru : 0 ≤ (r * u) ^ 2 - 1 := by nlinarith
        have hc : 0 ≤ (r + 1) * ((r - 1) * (1 - b ^ 2) - 2 * (a - 1)) :=
          mul_nonneg (by linarith) (sub_nonneg.mpr h)
        dsimp [M]
        rw [max_eq_right hu']
        have heq :
            (r * u - (a - 1) * u) ^ 2 - ((a * u) ^ 2 + (b * v) ^ 2) =
            (r + 1) * ((r - 1) * (1 - b ^ 2) - 2 * (a - 1)) * u ^ 2 +
              b ^ 2 * ((r * u) ^ 2 - 1) := by
          linear_combination -(b ^ 2) * huv
        linarith [mul_nonneg hc (sq_nonneg u), mul_nonneg (sq_nonneg b) hru]
    have hroot := Real.sq_sqrt (show 0 ≤ (a * u) ^ 2 + (b * v) ^ 2 by positivity)
    have hsch : Real.sqrt ((a * u) ^ 2 + (b * v) ^ 2) ≤ M - (a - 1) * u := by
      nlinarith [Real.sqrt_nonneg ((a * u) ^ 2 + (b * v) ^ 2)]
    have heq : dot u v (deform a b p) = (a - 1) * u + dot (a * u) (b * v) p := by
      simp only [dot, deform]
      ring
    rw [heq]
    linarith [disk_support (a * u) (b * v) hp]

private lemma flow_laws (l t s : ℝ) (p : Plane) :
    flow l 0 p = p ∧ flow l (t + s) p = flow l t (flow l s p) ∧
    (flow l t (-1, p.2)).1 = -1 ∧
    HasDerivAt (fun u => (flow l u p).1) (1 + (flow l t p).1) t ∧
    HasDerivAt (fun u => (flow l u p).2) (-l * (flow l t p).2) t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [flow, deform]
  · simp only [flow, deform, Prod.mk.injEq, Real.exp_add, mul_add]
    constructor <;> ring
  · simp [flow, deform]
  · have h := ((Real.hasDerivAt_exp t).mul_const (1 + p.1)).const_add (-1)
    convert h using 1 <;> first | rfl | simp [flow, deform]
  · have h := (((hasDerivAt_id t).const_mul (-l)).exp).mul_const p.2
    convert h using 1 <;> first | rfl | (simp [flow, deform]; ring)

private lemma flow_small (r l : ℝ) (hr : 1 < r) (hl : 0 < l) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), flow l t '' disk ⊆ hull r) ↔ 1 < (r - 1) * l := by
  let F : ℝ → ℝ := fun t => (r - 1) * (1 - Real.exp (-(2 * l) * t)) -
    2 * (Real.exp t - 1)
  have hF0 : F 0 = 0 := by simp [F]
  have hDeriv : HasDerivAt F (2 * ((r - 1) * l - 1)) 0 := by
    have h₁ := ((hasDerivAt_id (0 : ℝ)).const_mul (-(2 * l))).exp
    have h₂ := ((h₁.const_sub 1).const_mul (r - 1)).sub
      (((Real.hasDerivAt_exp 0).sub_const 1).const_mul 2)
    convert h₂ using 1 <;> first | rfl | (simp; ring)
  have htest (t : ℝ) (ht : 0 < t) :
      (flow l t '' disk ⊆ hull r) ↔ 0 ≤ F t := by
    rw [flow, deform_contained r _ _ hr (Real.one_le_exp ht.le) (Real.exp_pos _)
      (Real.exp_le_one_iff.mpr (by nlinarith))]
    simp only [F, sub_nonneg]
    rw [← Real.exp_nat_mul]
    norm_num
    ring_nf
  constructor
  · intro hev
    have hpos : ∃ t : ℝ, t ∈ Ioi 0 ∧ flow l t '' disk ⊆ hull r := by
      have hright : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
      exact (hright.and hev).exists
    obtain ⟨t, ht, hsub⟩ := hpos
    have ht' : 0 < t := ht
    have hFt := (htest t ht').mp hsub
    have he₁ := Real.add_one_lt_exp
      (show -(2 * l) * t ≠ 0 from
        mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hl.ne')) ht'.ne')
    have he₂ := Real.add_one_lt_exp ht'.ne'
    dsimp [F] at hFt
    have hmul := mul_lt_mul_of_pos_left he₁ (sub_pos.mpr hr)
    by_contra! hn
    have htn := mul_nonneg (sub_nonneg.mpr hn) ht'.le
    nlinarith
  · intro h
    have hd : 0 < deriv F 0 := by
      rw [hDeriv.deriv]
      linarith
    have hev := eventually_nhdsWithin_sign_eq_of_deriv_pos hd hF0
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with t hsign (ht : 0 < t)
    apply (htest t ht).mpr
    rw [sub_zero, sign_pos ht, sign_eq_one_iff] at hsign
    exact hsign.le

private lemma flow_volume (l t : ℝ) :
    volume (flow l t '' disk) =
      ENNReal.ofReal (Real.exp ((1 - l) * t)) * volume disk := by
  let : (volume : Measure Plane).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  let a := Real.exp t
  let b := Real.exp (-l * t)
  let idR : ℝ →ₗ[ℝ] ℝ := LinearMap.id
  let L : Plane →ₗ[ℝ] Plane := (a • idR).prodMap (b • idR)
  let z : Plane := (a - 1, 0)
  have hz : flow l t = (z + ·) ∘ L := by
    funext p
    ext <;> simp [flow, deform, L, idR, z, a, b, smul_eq_mul] <;> ring
  have hdet : LinearMap.det L = a * b := by
    simp [L, idR, LinearMap.det_prodMap]
  have himage : flow l t '' disk = (z + ·) '' (L '' disk) := by
    rw [image_image, hz]
    rfl
  have htranslate : (z + ·) '' (L '' disk) = (-z + ·) ⁻¹' (L '' disk) := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      change -z + (z + q) ∈ L '' disk
      simpa using hq
    · intro hp
      exact ⟨-z + p, hp, by simp⟩
  rw [himage, htranslate, measure_preimage_add, Measure.addHaar_image_linearMap, hdet,
    abs_of_pos (by dsimp [a, b]; positivity)]
  congr 2
  dsimp [a, b]
  rw [← Real.exp_add]
  congr 1
  ring

private lemma flow_larger (r : ℝ) (hr : 2 < r) :
    ∃ l : ℝ, 0 < l ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      flow l t '' disk ⊆ hull r ∧ volume disk < volume (flow l t '' disk) := by
  have hr' : 1 < r := by linarith
  have hlow : 1 / (r - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨l, h₁, h₂⟩ := exists_between hlow
  have hl : 0 < l := lt_trans (by positivity) h₁
  have h₃ : 1 < (r - 1) * l := by
    have := (div_lt_iff₀ (show 0 < r - 1 by linarith)).mp h₁
    rwa [mul_comm]
  refine ⟨l, hl, ?_⟩
  have hd : volume disk ≠ 0 := by
    apply (Measure.measure_pos_of_nonempty_interior volume _).ne'
    have ho : (0 : Plane) ∈ {p : Plane | p.1 ^ 2 + p.2 ^ 2 < 1} := by norm_num
    have hi : IsOpen {p : Plane | p.1 ^ 2 + p.2 ^ 2 < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    have hsub : {p : Plane | p.1 ^ 2 + p.2 ^ 2 < 1} ⊆ disk := by
      intro p hp
      change p.1 ^ 2 + p.2 ^ 2 ≤ 1
      exact le_of_lt hp
    exact ⟨0, interior_maximal hsub hi ho⟩
  filter_upwards [(flow_small r l hr' hl).mpr h₃, self_mem_nhdsWithin]
    with t hsub (ht : 0 < t)
  refine ⟨hsub, ?_⟩
  rw [flow_volume]
  have hfactor : 1 < ENNReal.ofReal (Real.exp ((1 - l) * t)) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)]
    exact Real.one_lt_exp_iff.mpr (by positivity)
  simpa using ENNReal.mul_lt_mul_left hd disk_compact.measure_ne_top hfactor

end OMA.S_mo_486994

open OMA.S_mo_486994 in
theorem OMA.solution : type_of% @OMA.S_mo_486994.main :=
  ⟨flow_laws, translation_bound, deform_contained, flow_small, flow_volume, flow_larger⟩
