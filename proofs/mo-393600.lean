import OMAStatements.S_mo_393600

namespace OMA393600Proof

open OMA.S_mo_393600

private lemma spiralPoint_norm_sq (t : ℝ) :
    (spiralPoint t).1 ^ 2 + (spiralPoint t).2 ^ 2 = t ^ 2 := by
  simp only [spiralPoint]
  nlinarith [Real.sin_sq_add_cos_sq t]

private lemma spiralPoint_sqDist_origin (t : ℝ) :
    squaredDistance (0, 0) (spiralPoint t) = t ^ 2 := by
  simp only [squaredDistance, zero_sub, neg_sq]
  exact spiralPoint_norm_sq t

private lemma spiralPoint_zero : spiralPoint 0 = (0, 0) := by
  simp [spiralPoint]

private lemma spiralPoint_pi : spiralPoint Real.pi = (-Real.pi, 0) := by
  simp [spiralPoint, Real.cos_pi, Real.sin_pi]

private lemma spiralPoint_half_pi : spiralPoint (Real.pi / 2) = (0, Real.pi / 2) := by
  simp [spiralPoint, Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma lineThrough_ne_circle {x y c : Point} {r₂ : ℝ} (hxy : x ≠ y) :
    lineThrough x y ≠ circle c r₂ := by
  intro heq
  have hmem : ∀ t : ℝ, (x.1 + t * (y.1 - x.1), x.2 + t * (y.2 - x.2)) ∈ circle c r₂ := by
    intro t
    rw [← heq]
    exact ⟨t, rfl, rfl⟩
  have h0 := hmem 0
  have h1 := hmem 1
  have hm1 := hmem (-1)
  simp only [circle, Set.mem_ofPred_eq, squaredDistance] at h0 h1 hm1
  have hd : (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2 > 0 := by
    by_contra hle
    push Not at hle
    have h1' : y.1 - x.1 = 0 := by nlinarith
    have h2' : y.2 - x.2 = 0 := by nlinarith
    apply hxy
    ext <;> linarith
  nlinarith

private lemma circle_ne_of_center_ne {c₁ c₂ : Point} {s₁ s₂ : ℝ} (h : c₁ ≠ c₂) :
    circle c₁ (s₁ ^ 2) ≠ circle c₂ (s₂ ^ 2) := by
  intro heq
  have hd_pos : 0 < (c₁.1 - c₂.1) ^ 2 + (c₁.2 - c₂.2) ^ 2 := by
    by_contra hle
    push Not at hle
    have h1' : c₁.1 - c₂.1 = 0 := by nlinarith
    have h2' : c₁.2 - c₂.2 = 0 := by nlinarith
    apply h
    ext <;> linarith
  by_cases hs₁ : s₁ = 0
  · subst hs₁
    have hc₁ : c₁ ∈ circle c₂ (s₂ ^ 2) := by
      rw [← heq]
      simp [circle, squaredDistance]
    simp only [circle, Set.mem_ofPred_eq, squaredDistance] at hc₁
    let p : Point := (2 * c₂.1 - c₁.1, 2 * c₂.2 - c₁.2)
    have hp2 : p ∈ circle c₂ (s₂ ^ 2) := by
      simp only [circle, Set.mem_ofPred_eq, squaredDistance, p]
      nlinarith
    rw [← heq] at hp2
    simp only [circle, Set.mem_ofPred_eq, squaredDistance, p] at hp2
    nlinarith
  · set d := Real.sqrt ((c₁.1 - c₂.1) ^ 2 + (c₁.2 - c₂.2) ^ 2)
    have hd_gt : 0 < d := Real.sqrt_pos.mpr hd_pos
    have hd_sq : d ^ 2 = (c₁.1 - c₂.1) ^ 2 + (c₁.2 - c₂.2) ^ 2 :=
      Real.sq_sqrt (le_of_lt hd_pos)
    let p₁ : Point := (c₁.1 + (s₁ / d) * (c₁.1 - c₂.1), c₁.2 + (s₁ / d) * (c₁.2 - c₂.2))
    let p₂ : Point := (c₁.1 - (s₁ / d) * (c₁.1 - c₂.1), c₁.2 - (s₁ / d) * (c₁.2 - c₂.2))
    have hp1 : p₁ ∈ circle c₁ (s₁ ^ 2) := by
      simp only [circle, Set.mem_ofPred_eq, squaredDistance, p₁]
      have hne : d ≠ 0 := ne_of_gt hd_gt
      field_simp [hne]
      linear_combination -s₁ ^ 2 * hd_sq
    have hp2 : p₂ ∈ circle c₁ (s₁ ^ 2) := by
      simp only [circle, Set.mem_ofPred_eq, squaredDistance, p₂]
      have hne : d ≠ 0 := ne_of_gt hd_gt
      field_simp [hne]
      linear_combination -s₁ ^ 2 * hd_sq
    rw [heq] at hp1 hp2
    simp only [circle, Set.mem_ofPred_eq, squaredDistance, p₁, p₂] at hp1 hp2
    have hdiff : 4 * (s₁ / d) * ((c₁.1 - c₂.1) ^ 2 + (c₁.2 - c₂.2) ^ 2) = 0 := by nlinarith
    have hprod : s₁ / d = 0 := by
      rcases mul_eq_zero.mp hdiff with h' | h'
      · linarith
      · linarith
    have : s₁ = 0 := (div_eq_zero_iff.mp hprod).resolve_right (ne_of_gt hd_gt)
    exact hs₁ this

private lemma lineThrough_ne_spiral {x y : Point} : lineThrough x y ≠ spiral := by
  intro heq
  have h0 : (0, 0) ∈ lineThrough x y := by
    rw [heq]
    exact ⟨0, le_refl 0, spiralPoint_zero.symm⟩
  have h1 : (-Real.pi, 0) ∈ lineThrough x y := by
    rw [heq]
    exact ⟨Real.pi, le_of_lt Real.pi_pos, spiralPoint_pi.symm⟩
  have h2 : (0, Real.pi / 2) ∈ lineThrough x y := by
    rw [heq]
    exact ⟨Real.pi / 2, by linarith [Real.pi_pos], spiralPoint_half_pi.symm⟩
  rcases h0 with ⟨t0, h0x, h0y⟩
  rcases h1 with ⟨t1, h1x, h1y⟩
  rcases h2 with ⟨t2, h2x, h2y⟩
  simp only at h0x h0y h1x h1y h2x h2y
  have hdx : y.1 - x.1 ≠ 0 := by
    intro h0; linarith [Real.pi_pos, show (t1 - t0) * (y.1 - x.1) = 0 by rw [h0]; ring]
  have ht2 : t2 - t0 = 0 := by
    have : (t2 - t0) * (y.1 - x.1) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hdx
  have hpi : Real.pi / 2 = 0 := by
    have : (t2 - t0) * (y.2 - x.2) = Real.pi / 2 := by linarith
    rw [ht2, zero_mul] at this
    exact this.symm
  linarith [Real.pi_pos]

private lemma circle_ne_spiral {c : Point} {r₂ : ℝ} : circle c r₂ ≠ spiral := by
  intro heq
  have hmem : ∀ k : ℕ, (2 * (k : ℝ) * Real.pi, 0) ∈ circle c r₂ := by
    intro k
    rw [heq]
    refine ⟨2 * (k : ℝ) * Real.pi, by positivity, ?_⟩
    simp only [spiralPoint]
    have hcos : Real.cos (2 * (k : ℝ) * Real.pi) = 1 := by
      rw [show (2 * (k : ℝ) * Real.pi : ℝ) = (k : ℝ) * (2 * Real.pi) by ring]
      exact Real.cos_nat_mul_two_pi k
    have hsin : Real.sin (2 * (k : ℝ) * Real.pi) = 0 := by
      rw [show (2 * (k : ℝ) * Real.pi : ℝ) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi (2 * k)
    simp [hcos, hsin]
  have h0 := hmem 0
  have h1 := hmem 1
  have h2 := hmem 2
  simp only [circle, Set.mem_ofPred_eq, squaredDistance, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at h0 h1 h2
  nlinarith [Real.pi_pos]

/-! ### Part 1: `IsConstructibleLength Real.pi` and compass-and-straightedge subfield `K₀` -/

private lemma known_xAxis : KnownCurve (lineThrough (0, 0) (1, 0)) :=
  KnownCurve.line KnownPoint.origin KnownPoint.unit (by norm_num)

private lemma mem_xAxis (x : ℝ) : (x, 0) ∈ lineThrough (0, 0) (1, 0) :=
  ⟨x, by ring, by ring⟩

private lemma known_neg_pi : KnownPoint (-Real.pi, 0) := by
  refine KnownPoint.intersection known_xAxis KnownCurve.archimedean lineThrough_ne_spiral
    (mem_xAxis (-Real.pi)) ?_
  exact ⟨Real.pi, le_of_lt Real.pi_pos, spiralPoint_pi.symm⟩

private lemma constructible_pi : IsConstructibleLength Real.pi :=
  ⟨(0, 0), (-Real.pi, 0), KnownPoint.origin, known_neg_pi, by
    simp [squaredDistance]⟩

private lemma known_of_constructible {r : ℝ} (h : IsConstructibleLength r) :
    KnownPoint (r, 0) := by
  rcases h with ⟨x, y, hx, hy, hsq⟩
  refine KnownPoint.intersection
    (KnownCurve.compass KnownPoint.origin hx hy)
    known_xAxis
    (lineThrough_ne_circle (by norm_num)).symm
    ?_ (mem_xAxis r)
  simp only [circle, Set.mem_ofPred_eq]
  rw [hsq]
  simp only [squaredDistance]
  ring

private lemma constructible_iff_known_x (r : ℝ) :
    IsConstructibleLength r ↔ KnownPoint (r, 0) :=
  ⟨known_of_constructible, fun h =>
    ⟨(0, 0), (r, 0), KnownPoint.origin, h, by simp [squaredDistance]⟩⟩

private lemma known_neg_one : KnownPoint (-1, 0) := by
  refine KnownPoint.intersection
    (KnownCurve.compass KnownPoint.origin KnownPoint.origin KnownPoint.unit)
    known_xAxis
    (lineThrough_ne_circle (by norm_num)).symm
    ?_ (mem_xAxis (-1))
  simp [circle, squaredDistance]

private lemma known_sqrt3_y : KnownPoint (0, Real.sqrt 3) := by
  have hsq : squaredDistance (-1, 0) (1, 0) = (2 : ℝ) ^ 2 := by
    simp [squaredDistance]; norm_num
  have hne : circle (1, 0) (squaredDistance (-1, 0) (1, 0)) ≠
      circle (-1, 0) (squaredDistance (-1, 0) (1, 0)) := by
    rw [hsq]
    exact circle_ne_of_center_ne (by norm_num)
  refine KnownPoint.intersection
    (KnownCurve.compass KnownPoint.unit known_neg_one KnownPoint.unit)
    (KnownCurve.compass known_neg_one known_neg_one KnownPoint.unit)
    hne ?_ ?_
  · simp only [circle, Set.mem_ofPred_eq, squaredDistance]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp only [circle, Set.mem_ofPred_eq, squaredDistance]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private lemma known_yAxis : KnownCurve (lineThrough (0, 0) (0, Real.sqrt 3)) := by
  refine KnownCurve.line KnownPoint.origin known_sqrt3_y ?_
  intro h
  have h2 : (0 : ℝ) = Real.sqrt 3 := congrArg Prod.snd h
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma mem_yAxis (y : ℝ) : (0, y) ∈ lineThrough (0, 0) (0, Real.sqrt 3) := by
  refine ⟨y / Real.sqrt 3, by ring, ?_⟩
  have hne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne]
  ring

private lemma known_y_of_x {r : ℝ} (h : KnownPoint (r, 0)) : KnownPoint (0, r) := by
  have hne : (0, 0) ≠ ((0, Real.sqrt 3) : Point) := by
    intro h'
    have : (0 : ℝ) = Real.sqrt 3 := congrArg Prod.snd h'
    linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
  refine KnownPoint.intersection
    (KnownCurve.compass KnownPoint.origin KnownPoint.origin h)
    known_yAxis
    (lineThrough_ne_circle hne).symm
    ?_ (mem_yAxis r)
  simp [circle, squaredDistance]

private lemma known_neg_x {r : ℝ} (h : KnownPoint (r, 0)) : KnownPoint (-r, 0) := by
  refine KnownPoint.intersection
    (KnownCurve.compass KnownPoint.origin KnownPoint.origin h)
    known_xAxis
    (lineThrough_ne_circle (by norm_num)).symm
    ?_ (mem_xAxis (-r))
  simp [circle, squaredDistance]

private lemma known_add_x {a b : ℝ} (ha : KnownPoint (a, 0)) (hb : KnownPoint (b, 0)) :
    KnownPoint (a + b, 0) := by
  refine KnownPoint.intersection
    (KnownCurve.compass ha KnownPoint.origin hb)
    known_xAxis
    (lineThrough_ne_circle (by norm_num)).symm
    ?_ (mem_xAxis (a + b))
  simp only [circle, Set.mem_ofPred_eq, squaredDistance]
  ring

private lemma known_pair {x y : ℝ} (hx : KnownPoint (x, 0)) (hy : KnownPoint (y, 0)) :
    KnownPoint (x, y) := by
  by_cases hx0 : x = 0
  · subst hx0; exact known_y_of_x hy
  · by_cases hy0 : y = 0
    · subst hy0; exact hx
    · have hne : circle (x, 0) (squaredDistance (0, 0) (y, 0)) ≠
          circle (0, y) (squaredDistance (0, 0) (x, 0)) := by
        have h1 : squaredDistance (0, 0) (y, 0) = y ^ 2 := by simp [squaredDistance]
        have h2 : squaredDistance (0, 0) (x, 0) = x ^ 2 := by simp [squaredDistance]
        rw [h1, h2]
        exact circle_ne_of_center_ne (by intro h'; exact hx0 (congrArg Prod.fst h'))
      refine KnownPoint.intersection
        (KnownCurve.compass hx KnownPoint.origin hy)
        (KnownCurve.compass (known_y_of_x hy) KnownPoint.origin hx)
        hne ?_ ?_
      · simp only [circle, Set.mem_ofPred_eq, squaredDistance]; ring
      · simp only [circle, Set.mem_ofPred_eq, squaredDistance]; ring

private lemma known_mul_x {a b : ℝ} (ha : KnownPoint (a, 0)) (hb : KnownPoint (b, 0)) :
    KnownPoint (a * b, 0) := by
  by_cases ha0 : a = 0
  · subst ha0; simpa using KnownPoint.origin
  · have h1b : KnownPoint (1, b) := known_pair KnownPoint.unit hb
    have ha1 : KnownPoint (a, 1) := known_pair ha KnownPoint.unit
    have hL1 : KnownCurve (lineThrough (0, 0) (1, b)) :=
      KnownCurve.line KnownPoint.origin h1b (by intro h'; exact zero_ne_one (congrArg Prod.fst h'))
    have hL2 : KnownCurve (lineThrough (a, 0) (a, 1)) :=
      KnownCurve.line ha ha1 (by intro h'; exact zero_ne_one (congrArg Prod.snd h'))
    have hne : lineThrough (0, 0) (1, b) ≠ lineThrough (a, 0) (a, 1) := by
      intro heq
      have h0 : (0, 0) ∈ lineThrough (a, 0) (a, 1) := by
        rw [← heq]; exact ⟨0, by ring, by ring⟩
      rcases h0 with ⟨t, ht, _⟩
      exact ha0 (by linarith)
    have hp : KnownPoint (a, a * b) :=
      KnownPoint.intersection hL1 hL2 hne
        ⟨a, by ring, by ring⟩
        ⟨a * b, by ring, by ring⟩
    exact known_of_constructible ⟨(a, 0), (a, a * b), ha, hp, by
      simp only [squaredDistance]; ring⟩

private lemma known_inv_x {a : ℝ} (ha : KnownPoint (a, 0)) : KnownPoint (a⁻¹, 0) := by
  by_cases ha0 : a = 0
  · subst ha0; simpa using KnownPoint.origin
  · have ha1 : KnownPoint (a, 1) := known_pair ha KnownPoint.unit
    have h11 : KnownPoint (1, 1) := known_pair KnownPoint.unit KnownPoint.unit
    have hL1 : KnownCurve (lineThrough (0, 0) (a, 1)) :=
      KnownCurve.line KnownPoint.origin ha1 (by intro h'; exact zero_ne_one (congrArg Prod.snd h'))
    have hL2 : KnownCurve (lineThrough (1, 0) (1, 1)) :=
      KnownCurve.line KnownPoint.unit h11 (by intro h'; exact zero_ne_one (congrArg Prod.snd h'))
    have hne : lineThrough (0, 0) (a, 1) ≠ lineThrough (1, 0) (1, 1) := by
      intro heq
      have h0 : (0, 0) ∈ lineThrough (1, 0) (1, 1) := by
        rw [← heq]; exact ⟨0, by ring, by ring⟩
      rcases h0 with ⟨t, ht, _⟩
      linarith
    have hp : KnownPoint (1, a⁻¹) :=
      KnownPoint.intersection hL1 hL2 hne
        ⟨a⁻¹, by field_simp [ha0]; ring, by ring⟩
        ⟨a⁻¹, by ring, by ring⟩
    exact known_of_constructible ⟨(1, 0), (1, a⁻¹), KnownPoint.unit, hp, by
      simp only [squaredDistance]; ring⟩

private def constructibleSubfield : Subfield ℝ where
  carrier := {r : ℝ | KnownPoint (r, 0)}
  zero_mem' := KnownPoint.origin
  one_mem' := KnownPoint.unit
  add_mem' := fun ha hb => known_add_x ha hb
  neg_mem' := fun ha => known_neg_x ha
  mul_mem' := fun ha hb => known_mul_x ha hb
  inv_mem' := fun {_} ha => known_inv_x ha

private lemma known_sq_of_known_point {p q : Point} (hp : KnownPoint p) (hq : KnownPoint q) :
    squaredDistance p q ∈ constructibleSubfield := by
  have hsq : 0 ≤ squaredDistance p q := by
    simp only [squaredDistance]; positivity
  have hrt : Real.sqrt (squaredDistance p q) ∈ constructibleSubfield := by
    apply known_of_constructible
    exact ⟨p, q, hp, hq, (Real.sq_sqrt hsq).symm⟩
  have hmul : Real.sqrt (squaredDistance p q) * Real.sqrt (squaredDistance p q) ∈
      constructibleSubfield := constructibleSubfield.mul_mem hrt hrt
  rwa [Real.mul_self_sqrt hsq] at hmul

private lemma known_coords_mem {p : Point} (hp : KnownPoint p) :
    p.1 ∈ constructibleSubfield ∧ p.2 ∈ constructibleSubfield := by
  have h0 : p.1 ^ 2 + p.2 ^ 2 ∈ constructibleSubfield := by
    have := known_sq_of_known_point KnownPoint.origin hp
    simpa [squaredDistance] using this
  have h1 : (1 - p.1) ^ 2 + p.2 ^ 2 ∈ constructibleSubfield := by
    have := known_sq_of_known_point KnownPoint.unit hp
    simpa [squaredDistance] using this
  have h2 : p.1 ^ 2 + (1 - p.2) ^ 2 ∈ constructibleSubfield := by
    have := known_sq_of_known_point (known_y_of_x KnownPoint.unit) hp
    simpa [squaredDistance] using this
  have htwo : (2 : ℝ) ∈ constructibleSubfield := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num]
    exact constructibleSubfield.add_mem constructibleSubfield.one_mem constructibleSubfield.one_mem
  constructor
  · have hx : p.1 = (p.1 ^ 2 + p.2 ^ 2 - ((1 - p.1) ^ 2 + p.2 ^ 2) + 1) / 2 := by ring
    rw [hx]
    exact constructibleSubfield.div_mem
      (constructibleSubfield.add_mem (constructibleSubfield.sub_mem h0 h1)
        constructibleSubfield.one_mem) htwo
  · have hy : p.2 = (p.1 ^ 2 + p.2 ^ 2 - (p.1 ^ 2 + (1 - p.2) ^ 2) + 1) / 2 := by ring
    rw [hy]
    exact constructibleSubfield.div_mem
      (constructibleSubfield.add_mem (constructibleSubfield.sub_mem h0 h2)
        constructibleSubfield.one_mem) htwo

private lemma constructibleSubfield_closed : IsClosedUnderSpiral constructibleSubfield := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Closure under square roots
    intro r hr h0
    have htwo : (2 : ℝ) ∈ constructibleSubfield := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num]
      exact constructibleSubfield.add_mem constructibleSubfield.one_mem constructibleSubfield.one_mem
    have hc : (r - 1) / 2 ∈ constructibleSubfield :=
      constructibleSubfield.div_mem (constructibleSubfield.sub_mem hr constructibleSubfield.one_mem) htwo
    have hR : (r + 1) / 2 ∈ constructibleSubfield :=
      constructibleSubfield.div_mem (constructibleSubfield.add_mem hr constructibleSubfield.one_mem) htwo
    have hne : (0, 0) ≠ ((0, Real.sqrt 3) : Point) := by
      intro h'
      have : (0 : ℝ) = Real.sqrt 3 := congrArg Prod.snd h'
      linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
    have hp : KnownPoint (0, Real.sqrt r) :=
      KnownPoint.intersection
        (KnownCurve.compass hc KnownPoint.origin hR)
        known_yAxis
        (lineThrough_ne_circle hne).symm
        (by
          simp only [circle, Set.mem_ofPred_eq, squaredDistance]
          nlinarith [Real.sq_sqrt h0])
        (mem_yAxis (Real.sqrt r))
    exact (known_coords_mem hp).2
  · -- Closure under cos and sin
    have hpos : ∀ t : ℝ, t ∈ constructibleSubfield → 0 < t →
        Real.cos t ∈ constructibleSubfield ∧ Real.sin t ∈ constructibleSubfield := by
      intro t ht htpos
      have hp : KnownPoint (spiralPoint t) :=
        KnownPoint.intersection
          (KnownCurve.compass KnownPoint.origin KnownPoint.origin ht)
          KnownCurve.archimedean
          circle_ne_spiral
          (by
            simp only [circle, Set.mem_ofPred_eq]
            rw [spiralPoint_sqDist_origin]
            simp [squaredDistance])
          ⟨t, le_of_lt htpos, rfl⟩
      have hcoords := known_coords_mem hp
      simp only [spiralPoint] at hcoords
      have htne : t ≠ 0 := ne_of_gt htpos
      constructor
      · have h1 : Real.cos t = (t * Real.cos t) / t := by field_simp [htne]
        rw [h1]
        exact constructibleSubfield.div_mem hcoords.1 ht
      · have h2 : Real.sin t = (t * Real.sin t) / t := by field_simp [htne]
        rw [h2]
        exact constructibleSubfield.div_mem hcoords.2 ht
    intro t ht
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have h := hpos (-t) (constructibleSubfield.neg_mem ht) (neg_pos.mpr hlt)
      rw [Real.cos_neg, Real.sin_neg] at h
      exact ⟨h.1, by simpa using constructibleSubfield.neg_mem h.2⟩
    · simp [constructibleSubfield.one_mem, constructibleSubfield.zero_mem]
    · exact hpos t ht hgt
  · -- Closure under line ∩ spiral
    intro a b c t ha hb hc hab ht heq
    have hp : KnownPoint (spiralPoint t) := by
      rcases hab with ha0 | hb0
      · have hp1 : KnownPoint (c / a, 0) := constructibleSubfield.div_mem hc ha
        have hp2 : KnownPoint ((c - b) / a, 1) :=
          known_pair (constructibleSubfield.div_mem (constructibleSubfield.sub_mem hc hb) ha)
            KnownPoint.unit
        have hne12 : (c / a, (0 : ℝ)) ≠ ((c - b) / a, 1) := by
          intro h'; exact zero_ne_one (congrArg Prod.snd h')
        refine KnownPoint.intersection
          (KnownCurve.line hp1 hp2 hne12)
          KnownCurve.archimedean
          lineThrough_ne_spiral
          ?_ ⟨t, ht, rfl⟩
        refine ⟨t * Real.sin t, ?_, by simp [spiralPoint]⟩
        simp only [spiralPoint]
        field_simp [ha0]
        linarith
      · have hp1 : KnownPoint (0, c / b) :=
          known_y_of_x (constructibleSubfield.div_mem hc hb)
        have hp2 : KnownPoint (1, (c - a) / b) :=
          known_pair KnownPoint.unit
            (constructibleSubfield.div_mem (constructibleSubfield.sub_mem hc ha) hb)
        have hne12 : ((0 : ℝ), c / b) ≠ (1, (c - a) / b) := by
          intro h'; exact zero_ne_one (congrArg Prod.fst h')
        refine KnownPoint.intersection
          (KnownCurve.line hp1 hp2 hne12)
          KnownCurve.archimedean
          lineThrough_ne_spiral
          ?_ ⟨t, ht, rfl⟩
        refine ⟨t * Real.cos t, by simp [spiralPoint], ?_⟩
        simp only [spiralPoint]
        field_simp [hb0]
        linarith
    exact known_of_constructible ⟨(0, 0), spiralPoint t, KnownPoint.origin, hp,
      spiralPoint_sqDist_origin t⟩
  · -- Closure under circle ∩ spiral
    intro a b r t ha hb hr hr0 ht heq
    have hp : KnownPoint (spiralPoint t) :=
      KnownPoint.intersection
        (KnownCurve.compass (known_pair ha hb) KnownPoint.origin hr)
        KnownCurve.archimedean
        circle_ne_spiral
        (by
          simp only [circle, Set.mem_ofPred_eq, squaredDistance, spiralPoint]
          nlinarith)
        ⟨t, ht, rfl⟩
    exact known_of_constructible ⟨(0, 0), spiralPoint t, KnownPoint.origin, hp,
      spiralPoint_sqDist_origin t⟩

/-! ### Part 2: Forward direction (`KnownPoint p → p.1 ∈ K ∧ p.2 ∈ K`) -/

private def PointIn (K : Subfield ℝ) (p : Point) : Prop :=
  p.1 ∈ K ∧ p.2 ∈ K

private def LineEq (a b c : ℝ) : Set Point :=
  {z | a * z.1 + b * z.2 = c}

private def CurveIn (K : Subfield ℝ) (C : Set Point) : Prop :=
  (∃ a b c : ℝ, a ∈ K ∧ b ∈ K ∧ c ∈ K ∧ (a ≠ 0 ∨ b ≠ 0) ∧ C = LineEq a b c) ∨
  (∃ a b r : ℝ, a ∈ K ∧ b ∈ K ∧ r ∈ K ∧ 0 ≤ r ∧ C = circle (a, b) (r ^ 2)) ∨
  C = spiral

private lemma lineThrough_curveIn {K : Subfield ℝ} {x y : Point}
    (hx : PointIn K x) (hy : PointIn K y) (hxy : x ≠ y) :
    CurveIn K (lineThrough x y) := by
  left
  refine ⟨-(y.2 - x.2), y.1 - x.1, -(y.2 - x.2) * x.1 + (y.1 - x.1) * x.2,
    K.neg_mem (K.sub_mem hy.2 hx.2), K.sub_mem hy.1 hx.1,
    K.add_mem (K.mul_mem (K.neg_mem (K.sub_mem hy.2 hx.2)) hx.1)
      (K.mul_mem (K.sub_mem hy.1 hx.1) hx.2),
    ?_, ?_⟩
  · by_contra h
    push Not at h
    apply hxy
    ext <;> linarith
  · ext z
    simp only [lineThrough, LineEq, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, h1, h2⟩
      rw [h1, h2]
      ring
    · intro hz
      by_cases hdx : y.1 - x.1 ≠ 0
      · refine ⟨(z.1 - x.1) / (y.1 - x.1), ?_, ?_⟩
        · field_simp [hdx]; ring
        · field_simp [hdx]; linarith
      · push Not at hdx
        have hdy : y.2 - x.2 ≠ 0 := by
          intro hdy
          apply hxy
          ext <;> linarith
        refine ⟨(z.2 - x.2) / (y.2 - x.2), ?_, ?_⟩
        · have hmul : (y.2 - x.2) * (z.1 - x.1) = 0 := by
            linear_combination -hz + (z.2 - x.2) * hdx
          have hz1 : z.1 = x.1 := by linarith [(mul_eq_zero.mp hmul).resolve_left hdy]
          rw [hz1, hdx]; ring
        · field_simp [hdy]; ring

private lemma inter_line_line {K : Subfield ℝ}
    {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} {p : Point}
    (ha₁ : a₁ ∈ K) (hb₁ : b₁ ∈ K) (hc₁ : c₁ ∈ K) (hab₁ : a₁ ≠ 0 ∨ b₁ ≠ 0)
    (ha₂ : a₂ ∈ K) (hb₂ : b₂ ∈ K) (hc₂ : c₂ ∈ K) (hab₂ : a₂ ≠ 0 ∨ b₂ ≠ 0)
    (hne : LineEq a₁ b₁ c₁ ≠ LineEq a₂ b₂ c₂)
    (hp₁ : p ∈ LineEq a₁ b₁ c₁) (hp₂ : p ∈ LineEq a₂ b₂ c₂) :
    PointIn K p := by
  simp only [LineEq, Set.mem_ofPred_eq] at hp₁ hp₂
  by_cases hdet : a₁ * b₂ - a₂ * b₁ ≠ 0
  · have hx : p.1 = (c₁ * b₂ - c₂ * b₁) / (a₁ * b₂ - a₂ * b₁) := by
      rw [eq_div_iff hdet]; linear_combination b₂ * hp₁ - b₁ * hp₂
    have hy : p.2 = (a₁ * c₂ - a₂ * c₁) / (a₁ * b₂ - a₂ * b₁) := by
      rw [eq_div_iff hdet]; linear_combination a₁ * hp₂ - a₂ * hp₁
    rw [PointIn, hx, hy]
    exact ⟨K.div_mem (K.sub_mem (K.mul_mem hc₁ hb₂) (K.mul_mem hc₂ hb₁))
        (K.sub_mem (K.mul_mem ha₁ hb₂) (K.mul_mem ha₂ hb₁)),
      K.div_mem (K.sub_mem (K.mul_mem ha₁ hc₂) (K.mul_mem ha₂ hc₁))
        (K.sub_mem (K.mul_mem ha₁ hb₂) (K.mul_mem ha₂ hb₁))⟩
  · push Not at hdet
    exfalso
    apply hne
    have hdet' : a₁ * b₂ = a₂ * b₁ := by linarith
    have hac : a₁ * c₂ = a₂ * c₁ := by
      linear_combination a₂ * hp₁ - a₁ * hp₂ + p.2 * hdet'
    have hbc : b₁ * c₂ = b₂ * c₁ := by
      linear_combination b₂ * hp₁ - b₁ * hp₂ - p.1 * hdet'
    ext z
    simp only [LineEq, Set.mem_ofPred_eq]
    have hkill_a : ∀ (h1 : a₁ ≠ 0) (h2 : a₂ ≠ 0),
        a₁ * z.1 + b₁ * z.2 = c₁ ↔ a₂ * z.1 + b₂ * z.2 = c₂ := fun h1 h2 => by
      constructor <;> intro hz
      · have : a₁ * (a₂ * z.1 + b₂ * z.2 - c₂) = 0 := by
          linear_combination a₂ * hz + z.2 * hdet' - hac
        linarith [(mul_eq_zero.mp this).resolve_left h1]
      · have : a₂ * (a₁ * z.1 + b₁ * z.2 - c₁) = 0 := by
          linear_combination a₁ * hz - z.2 * hdet' + hac
        linarith [(mul_eq_zero.mp this).resolve_left h2]
    have hkill_b : ∀ (h1 : b₁ ≠ 0) (h2 : b₂ ≠ 0),
        a₁ * z.1 + b₁ * z.2 = c₁ ↔ a₂ * z.1 + b₂ * z.2 = c₂ := fun h1 h2 => by
      constructor <;> intro hz
      · have : b₁ * (a₂ * z.1 + b₂ * z.2 - c₂) = 0 := by
          linear_combination b₂ * hz - z.1 * hdet' - hbc
        linarith [(mul_eq_zero.mp this).resolve_left h1]
      · have : b₂ * (a₁ * z.1 + b₁ * z.2 - c₁) = 0 := by
          linear_combination b₁ * hz + z.1 * hdet' + hbc
        linarith [(mul_eq_zero.mp this).resolve_left h2]
    rcases hab₁ with ha₁' | hb₁'
    · by_cases ha₂' : a₂ ≠ 0
      · exact hkill_a ha₁' ha₂'
      · push Not at ha₂'
        have hb₂' : b₂ ≠ 0 := hab₂.resolve_left (by simp [ha₂'])
        have : a₁ * b₂ = 0 := by rw [hdet', ha₂', zero_mul]
        exact absurd (mul_eq_zero.mp this) (by push Not; exact ⟨ha₁', hb₂'⟩)
    · by_cases hb₂' : b₂ ≠ 0
      · exact hkill_b hb₁' hb₂'
      · push Not at hb₂'
        have ha₂' : a₂ ≠ 0 := hab₂.resolve_right (by simp [hb₂'])
        have : a₂ * b₁ = 0 := by rw [← hdet', hb₂', mul_zero]
        exact absurd (mul_eq_zero.mp this) (by push Not; exact ⟨ha₂', hb₁'⟩)

private lemma mem_of_sq_mem {K : Subfield ℝ} (hK : IsClosedUnderSpiral K)
    {x : ℝ} (hx : x ^ 2 ∈ K) : x ∈ K := by
  have hrt : Real.sqrt (x ^ 2) ∈ K := hK.1 (x ^ 2) hx (sq_nonneg x)
  rw [Real.sqrt_sq_eq_abs] at hrt
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
  · rwa [h] at hrt
  · have := K.neg_mem hrt
    rw [h, neg_neg] at this
    exact this

private lemma inter_line_circle {K : Subfield ℝ} (hK : IsClosedUnderSpiral K)
    {a b c h k r : ℝ} {p : Point}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hab : a ≠ 0 ∨ b ≠ 0)
    (hh : h ∈ K) (hk : k ∈ K) (hr : r ∈ K)
    (hpL : p ∈ LineEq a b c) (hpC : p ∈ circle (h, k) (r ^ 2)) :
    PointIn K p := by
  simp only [LineEq, circle, Set.mem_ofPred_eq, squaredDistance] at hpL hpC
  by_cases hb0 : b = 0
  · subst hb0
    have ha0 : a ≠ 0 := hab.resolve_right (by intro h'; exact h' rfl)
    have hx : p.1 = c / a := by field_simp [ha0]; linarith
    have hxK : p.1 ∈ K := hx ▸ K.div_mem hc ha
    have hysq : (p.2 - k) ^ 2 ∈ K := by
      have : (p.2 - k) ^ 2 = r ^ 2 - (p.1 - h) ^ 2 := by nlinarith
      rw [this]
      exact K.sub_mem (K.pow_mem hr 2) (K.pow_mem (K.sub_mem hxK hh) 2)
    have hyK : p.2 ∈ K := by
      have := K.add_mem (mem_of_sq_mem hK hysq) hk
      simpa using this
    exact ⟨hxK, hyK⟩
  · -- Eliminate p.2 = (c - a * p.1) / b
    set A : ℝ := a ^ 2 + b ^ 2
    set B : ℝ := -(h * b ^ 2 + a * (c - k * b))
    set C : ℝ := (h * b) ^ 2 + (c - k * b) ^ 2 - (r * b) ^ 2
    have hA_pos : 0 < A := by positivity
    have hA_K : A ∈ K := K.add_mem (K.pow_mem ha 2) (K.pow_mem hb 2)
    have hB_K : B ∈ K := K.neg_mem (K.add_mem (K.mul_mem hh (K.pow_mem hb 2))
      (K.mul_mem ha (K.sub_mem hc (K.mul_mem hk hb))))
    have hC_K : C ∈ K := K.sub_mem
      (K.add_mem (K.pow_mem (K.mul_mem hh hb) 2) (K.pow_mem (K.sub_mem hc (K.mul_mem hk hb)) 2))
      (K.pow_mem (K.mul_mem hr hb) 2)
    have hquad : A * p.1 ^ 2 + 2 * B * p.1 + C = 0 := by
      have hsub : b * p.2 = c - a * p.1 := by linarith
      have hmul : (p.1 * b - h * b) ^ 2 + (b * p.2 - k * b) ^ 2 = (r * b) ^ 2 := by
        linear_combination b ^ 2 * hpC
      rw [hsub] at hmul
      dsimp only [A, B, C]
      nlinarith
    have hsq_eq : (A * p.1 + B) ^ 2 = B ^ 2 - A * C := by nlinarith
    have hsq_K : (A * p.1 + B) ^ 2 ∈ K := by
      rw [hsq_eq]
      exact K.sub_mem (K.pow_mem hB_K 2) (K.mul_mem hA_K hC_K)
    have hlin_K : A * p.1 + B ∈ K := mem_of_sq_mem hK hsq_K
    have hxK : p.1 ∈ K := by
      have : p.1 = ((A * p.1 + B) - B) / A := by
        have hAne : A ≠ 0 := ne_of_gt hA_pos
        field_simp [hAne]; ring
      rw [this]
      exact K.div_mem (K.sub_mem hlin_K hB_K) hA_K
    have hyK : p.2 ∈ K := by
      have : p.2 = (c - a * p.1) / b := by field_simp [hb0]; linarith
      rw [this]
      exact K.div_mem (K.sub_mem hc (K.mul_mem ha hxK)) hb
    exact ⟨hxK, hyK⟩

private lemma inter_circle_circle {K : Subfield ℝ} (hK : IsClosedUnderSpiral K)
    {h₁ k₁ r₁ h₂ k₂ r₂ : ℝ} {p : Point}
    (hh₁ : h₁ ∈ K) (hk₁ : k₁ ∈ K) (hr₁ : r₁ ∈ K)
    (hh₂ : h₂ ∈ K) (hk₂ : k₂ ∈ K) (hr₂ : r₂ ∈ K)
    (hne : circle (h₁, k₁) (r₁ ^ 2) ≠ circle (h₂, k₂) (r₂ ^ 2))
    (hp₁ : p ∈ circle (h₁, k₁) (r₁ ^ 2)) (hp₂ : p ∈ circle (h₂, k₂) (r₂ ^ 2)) :
    PointIn K p := by
  simp only [circle, Set.mem_ofPred_eq, squaredDistance] at hp₁ hp₂
  by_cases hcenter : h₁ = h₂ ∧ k₁ = k₂
  · exfalso
    rcases hcenter with ⟨rfl, rfl⟩
    have hr_eq : r₁ ^ 2 = r₂ ^ 2 := by nlinarith
    apply hne
    rw [hr_eq]
  · have hab : 2 * (h₂ - h₁) ≠ 0 ∨ 2 * (k₂ - k₁) ≠ 0 := by
      by_contra h
      push Not at h
      exact hcenter ⟨by linarith, by linarith⟩
    have htwo : (2 : ℝ) ∈ K := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num]
      exact K.add_mem K.one_mem K.one_mem
    have ha : 2 * (h₂ - h₁) ∈ K := K.mul_mem htwo (K.sub_mem hh₂ hh₁)
    have hb : 2 * (k₂ - k₁) ∈ K := K.mul_mem htwo (K.sub_mem hk₂ hk₁)
    have hc : r₁ ^ 2 - r₂ ^ 2 + (h₂ ^ 2 - h₁ ^ 2) + (k₂ ^ 2 - k₁ ^ 2) ∈ K :=
      K.add_mem (K.add_mem (K.sub_mem (K.pow_mem hr₁ 2) (K.pow_mem hr₂ 2))
        (K.sub_mem (K.pow_mem hh₂ 2) (K.pow_mem hh₁ 2)))
        (K.sub_mem (K.pow_mem hk₂ 2) (K.pow_mem hk₁ 2))
    have hpL : p ∈ LineEq (2 * (h₂ - h₁)) (2 * (k₂ - k₁))
        (r₁ ^ 2 - r₂ ^ 2 + (h₂ ^ 2 - h₁ ^ 2) + (k₂ ^ 2 - k₁ ^ 2)) := by
      simp only [LineEq, Set.mem_ofPred_eq]
      nlinarith
    exact inter_line_circle hK ha hb hc hab hh₁ hk₁ hr₁ hpL hp₁

private lemma inter_curveIn {K : Subfield ℝ} (hK : IsClosedUnderSpiral K)
    {A B : Set Point} {p : Point}
    (hA : CurveIn K A) (hB : CurveIn K B) (hne : A ≠ B) (hpA : p ∈ A) (hpB : p ∈ B) :
    PointIn K p := by
  rcases hA with ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hab₁, rfl⟩ |
      ⟨h₁, k₁, r₁, hh₁, hk₁, hr₁, hr₁0, rfl⟩ | rfl
  · rcases hB with ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hab₂, rfl⟩ |
        ⟨h₂, k₂, r₂, hh₂, hk₂, hr₂, hr₂0, rfl⟩ | rfl
    · exact inter_line_line ha₁ hb₁ hc₁ hab₁ ha₂ hb₂ hc₂ hab₂ hne hpA hpB
    · exact inter_line_circle hK ha₁ hb₁ hc₁ hab₁ hh₂ hk₂ hr₂ hpA hpB
    · rcases hpB with ⟨t, ht, rfl⟩
      simp only [LineEq, Set.mem_ofPred_eq, spiralPoint] at hpA
      have htK : t ∈ K := hK.2.2.1 a₁ b₁ c₁ t ha₁ hb₁ hc₁ hab₁ ht hpA
      have hcs := hK.2.1 t htK
      exact ⟨K.mul_mem htK hcs.1, K.mul_mem htK hcs.2⟩
  · rcases hB with ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hab₂, rfl⟩ |
        ⟨h₂, k₂, r₂, hh₂, hk₂, hr₂, hr₂0, rfl⟩ | rfl
    · exact inter_line_circle hK ha₂ hb₂ hc₂ hab₂ hh₁ hk₁ hr₁ hpB hpA
    · exact inter_circle_circle hK hh₁ hk₁ hr₁ hh₂ hk₂ hr₂ hne hpA hpB
    · rcases hpB with ⟨t, ht, rfl⟩
      simp only [circle, Set.mem_ofPred_eq, squaredDistance, spiralPoint] at hpA
      have heq : (t * Real.cos t - h₁) ^ 2 + (t * Real.sin t - k₁) ^ 2 = r₁ ^ 2 := by nlinarith
      have htK : t ∈ K := hK.2.2.2 h₁ k₁ r₁ t hh₁ hk₁ hr₁ hr₁0 ht heq
      have hcs := hK.2.1 t htK
      exact ⟨K.mul_mem htK hcs.1, K.mul_mem htK hcs.2⟩
  · rcases hB with ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hab₂, rfl⟩ |
        ⟨h₂, k₂, r₂, hh₂, hk₂, hr₂, hr₂0, rfl⟩ | rfl
    · rcases hpA with ⟨t, ht, rfl⟩
      simp only [LineEq, Set.mem_ofPred_eq, spiralPoint] at hpB
      have htK : t ∈ K := hK.2.2.1 a₂ b₂ c₂ t ha₂ hb₂ hc₂ hab₂ ht hpB
      have hcs := hK.2.1 t htK
      exact ⟨K.mul_mem htK hcs.1, K.mul_mem htK hcs.2⟩
    · rcases hpA with ⟨t, ht, rfl⟩
      simp only [circle, Set.mem_ofPred_eq, squaredDistance, spiralPoint] at hpB
      have heq : (t * Real.cos t - h₂) ^ 2 + (t * Real.sin t - k₂) ^ 2 = r₂ ^ 2 := by nlinarith
      have htK : t ∈ K := hK.2.2.2 h₂ k₂ r₂ t hh₂ hk₂ hr₂ hr₂0 ht heq
      have hcs := hK.2.1 t htK
      exact ⟨K.mul_mem htK hcs.1, K.mul_mem htK hcs.2⟩
    · exact absurd rfl hne

mutual

private lemma knownPoint_in_closed {K : Subfield ℝ} (hK : IsClosedUnderSpiral K) :
    ∀ {p : Point}, KnownPoint p → PointIn K p
  | _, .origin => ⟨K.zero_mem, K.zero_mem⟩
  | _, .unit => ⟨K.one_mem, K.zero_mem⟩
  | _, .intersection hA hB hne hpA hpB =>
    inter_curveIn hK (knownCurve_in_closed hK hA) (knownCurve_in_closed hK hB) hne hpA hpB

private lemma knownCurve_in_closed {K : Subfield ℝ} (hK : IsClosedUnderSpiral K) :
    ∀ {C : Set Point}, KnownCurve C → CurveIn K C
  | _, .line hx hy hxy =>
    lineThrough_curveIn (knownPoint_in_closed hK hx) (knownPoint_in_closed hK hy) hxy
  | _, .compass (x := x) (u := u) (v := v) hx hu hv => by
    right; left
    have hx' := knownPoint_in_closed hK hx
    have hu' := knownPoint_in_closed hK hu
    have hv' := knownPoint_in_closed hK hv
    have hsq_nonneg : 0 ≤ squaredDistance u v := by
      simp only [squaredDistance]; positivity
    have hsq_K : squaredDistance u v ∈ K :=
      K.add_mem (K.pow_mem (K.sub_mem hu'.1 hv'.1) 2) (K.pow_mem (K.sub_mem hu'.2 hv'.2) 2)
    refine ⟨x.1, x.2, Real.sqrt (squaredDistance u v), hx'.1, hx'.2,
      hK.1 _ hsq_K hsq_nonneg, Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt hsq_nonneg]
  | _, .archimedean => Or.inr (Or.inr rfl)
  | _, .tangent (t := t) ht hpt => by
    have hpt' := knownPoint_in_closed hK hpt
    have htsq : t ^ 2 ∈ K := by
      rw [← spiralPoint_norm_sq t]
      exact K.add_mem (K.pow_mem hpt'.1 2) (K.pow_mem hpt'.2 2)
    have htK : t ∈ K := by
      have := hK.1 (t ^ 2) htsq (sq_nonneg t)
      rwa [Real.sqrt_sq ht] at this
    have hcs := hK.2.1 t htK
    have hvel : PointIn K (spiralVelocity t) :=
      ⟨K.sub_mem hcs.1 (K.mul_mem htK hcs.2), K.add_mem hcs.2 (K.mul_mem htK hcs.1)⟩
    have hsum : PointIn K (spiralPoint t + spiralVelocity t) :=
      ⟨K.add_mem hpt'.1 hvel.1, K.add_mem hpt'.2 hvel.2⟩
    have hne : spiralPoint t ≠ spiralPoint t + spiralVelocity t := by
      intro heq
      have h1 : (spiralVelocity t).1 = 0 := by
        have := congrArg Prod.fst heq
        simp only [Prod.fst_add] at this; linarith
      have h2 : (spiralVelocity t).2 = 0 := by
        have := congrArg Prod.snd heq
        simp only [Prod.snd_add] at this; linarith
      simp only [spiralVelocity] at h1 h2
      have hsq : (Real.cos t - t * Real.sin t) ^ 2 + (Real.sin t + t * Real.cos t) ^ 2 =
          (1 + t ^ 2) * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
      rw [h1, h2, Real.sin_sq_add_cos_sq] at hsq
      nlinarith
    exact lineThrough_curveIn hpt' hsum hne

end

private lemma main_proof :
    (∀ r : ℝ, IsConstructibleLength r ↔
      ∀ K : Subfield ℝ, IsClosedUnderSpiral K → r ∈ K) ∧
    IsConstructibleLength Real.pi := by
  refine ⟨fun r => ⟨?_, ?_⟩, constructible_pi⟩
  · rintro ⟨x, y, hx, hy, hsq⟩ K hK
    have hxK := knownPoint_in_closed hK hx
    have hyK := knownPoint_in_closed hK hy
    have hr2 : r ^ 2 ∈ K := by
      rw [← hsq]
      exact K.add_mem (K.pow_mem (K.sub_mem hxK.1 hyK.1) 2)
        (K.pow_mem (K.sub_mem hxK.2 hyK.2) 2)
    exact mem_of_sq_mem hK hr2
  · intro h
    exact (constructible_iff_known_x r).mpr (h constructibleSubfield constructibleSubfield_closed)

end OMA393600Proof

theorem OMA.solution : type_of% @OMA.S_mo_393600.main :=
  OMA393600Proof.main_proof
