import OMAStatements.S_mo_436732

/-
Crux (exact polygon triangulation).
For every n : ℕ and every p : Polygon Plane n with IsSimplePolygon p,
there exist k : ℕ and pieces : Fin k → Triangle such that
IsDissection (polygonRegion p) pieces.
The boundary coverage step uses the sum of principal arguments of
the consecutive complex vertex ratios. Off the boundary this sum is an
integer multiple of 2π and is constant on each connected component.
Across the interior of one edge the two one-sided limits differ by 2π.
-/

namespace OMA.Mo436732

open S_mo_436732 Set MeasureTheory

private noncomputable def fermi (t k : ℝ) : Plane :=
  !₂[Real.sinh t / Real.cosh t, k / Real.cosh t]

private noncomputable def fermiQuad (h L p : ℝ) : Set Plane :=
  convexHull ℝ {fermi 0 (-h), fermi L (-h), fermi (p + L) 0, fermi p 0}

private theorem fermi_norm (t k : ℝ) :
    1 - ‖fermi t k‖ ^ 2 = (1 - k ^ 2) / Real.cosh t ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change 1 - ((Real.sinh t / Real.cosh t) ^ 2 + (k / Real.cosh t) ^ 2) = _
  have hc := Real.cosh_sq_sub_sinh_sq t
  field_simp [(Real.cosh_pos t).ne']
  linarith

private theorem fermi_disk (t k : ℝ) (hk : k ^ 2 < 1) : fermi t k ∈ kleinDisk := by
  have hd : 0 < 1 - ‖fermi t k‖ ^ 2 := by rw [fermi_norm]; positivity
  change ‖fermi t k‖ < 1
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (norm_nonneg (fermi t k))]

private theorem fermi_sqrt (t k : ℝ) (hk : k ^ 2 < 1) :
    Real.sqrt (1 - ‖fermi t k‖ ^ 2) = Real.sqrt (1 - k ^ 2) / Real.cosh t := by
  rw [fermi_norm, Real.sqrt_div (by linarith), Real.sqrt_sq (Real.cosh_pos t).le]

private theorem fermi_inner (s t k l : ℝ) :
    1 - inner ℝ (fermi s k) (fermi t l) =
      (Real.cosh (s - t) - k * l) / (Real.cosh s * Real.cosh t) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change 1 - (inner ℝ (Real.sinh s / Real.cosh s) (Real.sinh t / Real.cosh t) +
    inner ℝ (k / Real.cosh s) (l / Real.cosh t)) = _
  rw [Real.inner_apply, Real.inner_apply, Real.cosh_sub]
  field_simp [(Real.cosh_pos s).ne', (Real.cosh_pos t).ne']; ring

private theorem fermi_distance (s t k l : ℝ) (hk : k ^ 2 < 1) (hl : l ^ 2 < 1) :
    hyperbolicDistance (fermi s k) (fermi t l) =
      Real.arcosh ((Real.cosh (s - t) - k * l) /
        (Real.sqrt (1 - k ^ 2) * Real.sqrt (1 - l ^ 2))) := by
  unfold hyperbolicDistance
  rw [fermi_inner, fermi_sqrt _ _ hk, fermi_sqrt _ _ hl, div_mul_div_comm,
    div_div_div_cancel_right₀ (mul_ne_zero (Real.cosh_pos s).ne' (Real.cosh_pos t).ne')]

private theorem fermi_boost (a s t k l : ℝ) (hk : k ^ 2 < 1) (hl : l ^ 2 < 1) :
    hyperbolicDistance (fermi (s + a) k) (fermi (t + a) l) =
      hyperbolicDistance (fermi s k) (fermi t l) := by
  rw [fermi_distance _ _ _ _ hk hl, fermi_distance _ _ _ _ hk hl]
  rw [show s + a - (t + a) = s - t by ring]

private theorem fermi_halfTurn (a s t k l : ℝ) (hk : k ^ 2 < 1) (hl : l ^ 2 < 1) :
    hyperbolicDistance (fermi (2 * a - s) (-k)) (fermi (2 * a - t) (-l)) =
      hyperbolicDistance (fermi s k) (fermi t l) := by
  rw [fermi_distance _ _ _ _ (by simpa using hk) (by simpa using hl),
    fermi_distance _ _ _ _ hk hl]
  rw [show 2 * a - s - (2 * a - t) = -(s - t) by ring, Real.cosh_neg]
  simp

private def orient (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private theorem orient_cycle (a b c : Plane) : orient b c a = orient a b c := by
  unfold orient
  ring

private theorem orient_swap (a b c : Plane) : orient b a c = -orient a b c := by
  unfold orient
  ring

private theorem orient_rev (a b c : Plane) : orient a c b = -orient a b c := by
  unfold orient
  ring

private theorem orient_self_left (a b : Plane) : orient a b a = 0 := by simp [orient]

private theorem orient_self_right (a b : Plane) : orient a b b = 0 := by
  unfold orient
  ring

private theorem fermi_x_mono : StrictMono (fun t : ℝ => (fermi t 0) 0) := by
  intro p q hpq
  change Real.sinh p / Real.cosh p < Real.sinh q / Real.cosh q
  apply (div_lt_div_iff₀ (Real.cosh_pos p) (Real.cosh_pos q)).2
  have hs := Real.sinh_pos_iff.mpr (sub_pos.mpr hpq)
  rw [Real.sinh_sub] at hs
  linarith

private theorem fermi_orient_top (s p q h : ℝ) (hh : 0 < h) (hpq : p < q) :
    0 < orient (fermi s (-h)) (fermi q 0) (fermi p 0) := by
  have hp := fermi_x_mono hpq
  have hy : 0 < h / Real.cosh s := by positivity
  have he : orient (fermi s (-h)) (fermi q 0) (fermi p 0) =
      h / Real.cosh s * ((fermi q 0) 0 - (fermi p 0) 0) := by
    change (_ - _) * (0 / Real.cosh p - (-h / Real.cosh s)) -
      (0 / Real.cosh q - (-h / Real.cosh s)) * (_ - _) = _
    simp only [zero_div, neg_div]
    ring
  rw [he]
  exact mul_pos hy (sub_pos.mpr hp)

private theorem fermi_orient_base (L p h : ℝ) (hh : 0 < h) (hL : 0 < L) :
    0 < orient (fermi 0 (-h)) (fermi L (-h)) (fermi p 0) := by
  have hs : 0 < Real.sinh (L / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have hc := Real.cosh_pos (p - L / 2)
  have hdiff : Real.sinh L * Real.cosh p - (Real.cosh L - 1) * Real.sinh p =
      2 * Real.sinh (L / 2) * Real.cosh (p - L / 2) := by
    calc
      _ = Real.sinh (L - p) + Real.sinh p := by rw [Real.sinh_sub]; ring
      _ = _ := by
        rw [show L - p = L / 2 - (p - L / 2) by ring,
          show Real.sinh p = Real.sinh (L / 2 + (p - L / 2)) by congr 1; ring,
          Real.sinh_sub, Real.sinh_add]
        ring
  have hor : orient (fermi 0 (-h)) (fermi L (-h)) (fermi p 0) =
      h * (Real.sinh L * Real.cosh p - (Real.cosh L - 1) * Real.sinh p) /
        (Real.cosh L * Real.cosh p) := by
    change (Real.sinh L / Real.cosh L - Real.sinh 0 / Real.cosh 0) *
        (0 / Real.cosh p - (-h / Real.cosh 0)) -
      (-h / Real.cosh L - (-h / Real.cosh 0)) *
        (Real.sinh p / Real.cosh p - Real.sinh 0 / Real.cosh 0) = _
    simp only [Real.sinh_zero, Real.cosh_zero, zero_div, div_one]
    field_simp [(Real.cosh_pos L).ne', (Real.cosh_pos p).ne']; ring
  rw [hor, hdiff]
  positivity

private theorem vector_coord {x y : Plane} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) : x = y := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

private theorem affineIndependent_three {a b c : Plane} (h : orient a b c ≠ 0) :
    AffineIndependent ℝ ![a,b,c] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hv i
  rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw, Fin.sum_univ_three] at hv
  rw [Fin.sum_univ_three] at hw
  change w 0 • a + w 1 • b + w 2 • c = 0 at hv
  have h₀ : w 0 * a 0 + w 1 * b 0 + w 2 * c 0 = 0 :=
    congrArg (fun x : Plane => x 0) hv
  have h₁ : w 0 * a 1 + w 1 * b 1 + w 2 * c 1 = 0 :=
    congrArg (fun x : Plane => x 1) hv
  have hb : orient a b c * w 1 = 0 := by
    unfold orient
    linear_combination (c 1 - a 1) * h₀ - (c 0 - a 0) * h₁ -
      ((c 1 - a 1) * a 0 - (c 0 - a 0) * a 1) * hw
  have hc : orient a b c * w 2 = 0 := by
    unfold orient
    linear_combination (b 0 - a 0) * h₁ - (b 1 - a 1) * h₀ -
      ((b 0 - a 0) * a 1 - (b 1 - a 1) * a 0) * hw
  replace hb := (mul_eq_zero.mp hb).resolve_left h
  replace hc := (mul_eq_zero.mp hc).resolve_left h
  fin_cases i
  · change w 0 = 0
    linarith
  · exact hb
  · exact hc

private def triangle (a b c : Plane) (h : orient a b c ≠ 0) : Triangle :=
  ⟨![a,b,c], affineIndependent_three h⟩

private theorem triangle_closed (a b c : Plane) (h : orient a b c ≠ 0) :
    (triangle a b c h).closedInterior = convexHull ℝ {a,b,c} := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [triangle]
  · intro hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private theorem orient_combo (a b x y z : Plane) (r s t : ℝ) (hw : r + s + t = 1) :
    orient a b (r • x + s • y + t • z) =
      r * orient a b x + s * orient a b y + t * orient a b z := by
  simp only [orient, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination ((b 0 - a 0) * a 1 - (b 1 - a 1) * a 0) * hw

private theorem orient_sum (a b c x : Plane) :
    orient b c x + orient c a x + orient a b x = orient a b c := by
  unfold orient
  ring

private theorem orient_sum_smul (a b c x : Plane) :
    orient b c x • a + orient c a x • b + orient a b x • c = orient a b c • x := by
  apply vector_coord
  all_goals simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, orient]; ring

private theorem mem_triangle_of_orient {a b c x : Plane} (h : 0 < orient a b c)
    (hx₁ : 0 ≤ orient a b x) (hx₂ : 0 ≤ orient b c x) (hx₃ : 0 ≤ orient c a x) :
    x ∈ convexHull ℝ {a,b,c} := by
  let w : Fin 3 → ℝ := ![orient b c x / orient a b c, orient c a x / orient a b c,
    orient a b x / orient a b c]
  refine mem_convexHull_of_exists_fintype w ![a,b,c] ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact div_nonneg hx₂ h.le
    · exact div_nonneg hx₃ h.le
    · exact div_nonneg hx₁ h.le
  · rw [Fin.sum_univ_three]
    change orient b c x / orient a b c + orient c a x / orient a b c +
      orient a b x / orient a b c = 1
    rw [← add_div, ← add_div, orient_sum, div_self h.ne']
  · intro i
    fin_cases i <;> simp
  · rw [Fin.sum_univ_three]
    change (orient b c x / orient a b c) • a + (orient c a x / orient a b c) • b +
      (orient a b x / orient a b c) • c = x
    simp_rw [div_eq_inv_mul, mul_smul]
    rw [← smul_add, ← smul_add, orient_sum_smul, inv_smul_smul₀ h.ne']

private theorem orient_positive_inside {a b c x : Plane} (h : 0 < orient a b c)
    (hx : x ∈ (triangle a b c h.ne').interior) :
    0 < orient a b x ∧ 0 < orient b c x ∧ 0 < orient c a x := by
  obtain ⟨w, hw, hwpos, rfl⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at hw
  change 0 < orient a b (w 0 • a + w 1 • b + w 2 • c) ∧
    0 < orient b c (w 0 • a + w 1 • b + w 2 • c) ∧
    0 < orient c a (w 0 • a + w 1 • b + w 2 • c)
  simp only [orient_combo _ _ _ _ _ _ _ _ hw, orient_self_left, orient_self_right,
    mul_zero, add_zero, zero_add, orient_cycle a b c, ← orient_cycle c a b]
  exact ⟨mul_pos (hwpos 2).1 h, mul_pos (hwpos 0).1 h, mul_pos (hwpos 1).1 h⟩

private theorem convex_left (a b : Plane) : Convex ℝ {x | 0 ≤ orient a b x} := by
  intro x hx y hy r s hr hs hrs
  change 0 ≤ orient a b x at hx
  change 0 ≤ orient a b y at hy
  change 0 ≤ orient a b (r • x + s • y)
  rw [show r • x + s • y = r • x + s • y + (0 : ℝ) • x by simp,
    orient_combo _ _ _ _ _ _ _ _ (by linarith : r + s + 0 = 1), zero_mul, add_zero]
  exact add_nonneg (mul_nonneg hr hx) (mul_nonneg hs hy)

private theorem convexHull_quad_diagonal {a b c d : Plane}
    (habc : 0 < orient a b c) (habd : 0 < orient a b d)
    (hacd : 0 < orient a c d) (hbcd : 0 < orient b c d) :
    convexHull ℝ {a,b,c,d} = convexHull ℝ {a,b,c} ∪ convexHull ℝ {a,c,d} := by
  apply Subset.antisymm
  · intro x hx
    have hleft (u v : Plane) (h₁ : 0 ≤ orient u v a) (h₂ : 0 ≤ orient u v b)
        (h₃ : 0 ≤ orient u v c) (h₄ : 0 ≤ orient u v d) : 0 ≤ orient u v x := by
      have hmem : {a,b,c,d} ⊆ {z | 0 ≤ orient u v z} := by
        intro z hz
        simp only [mem_insert_iff, mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact h₁
        · exact h₂
        · exact h₃
        · exact h₄
      exact convexHull_min hmem (convex_left u v) hx
    have hab : 0 ≤ orient a b x :=
      hleft a b (by simp [orient_self_left]) (by simp [orient_self_right]) habc.le habd.le
    have hbc : 0 ≤ orient b c x := hleft b c (orient_cycle a b c ▸ habc.le)
      (by simp [orient_self_left]) (by simp [orient_self_right]) hbcd.le
    have hcd : 0 ≤ orient c d x := hleft c d (orient_cycle a c d ▸ hacd.le)
      (orient_cycle b c d ▸ hbcd.le) (by simp [orient_self_left]) (by simp [orient_self_right])
    have hda : 0 ≤ orient d a x := hleft d a (by simp [orient_self_right])
      (by rw [← orient_cycle d a b]; exact habd.le) (by rw [← orient_cycle d a c]; exact hacd.le)
      (by simp [orient_self_left])
    rcases le_total 0 (orient a c x) with h | h
    · exact Or.inr (mem_triangle_of_orient hacd h hcd hda)
    · rw [← neg_nonneg, ← orient_swap] at h
      exact Or.inl (mem_triangle_of_orient habc hab hbc h)
  · apply union_subset <;> apply convexHull_mono <;>
      simp only [insert_subset_iff, singleton_subset_iff, mem_insert_iff, mem_singleton_iff] <;> tauto

private theorem convexHull_quad_other_diagonal {a b c d : Plane}
    (habc : 0 < orient a b c) (habd : 0 < orient a b d)
    (hacd : 0 < orient a c d) (hbcd : 0 < orient b c d) :
    convexHull ℝ {a,b,c,d} = convexHull ℝ {a,b,d} ∪ convexHull ℝ {b,c,d} := by
  have h₁ : {a,b,c,d} = ({b,c,d,a} : Set Plane) := by
    ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  have h₂ : {b,d,a} = ({a,b,d} : Set Plane) := by
    ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  rw [h₁, convexHull_quad_diagonal hbcd (orient_cycle a b c ▸ habc)
    (orient_cycle a b d ▸ habd) (orient_cycle a c d ▸ hacd), h₂, union_comm]

private theorem segment_split {b c x : Plane} (hx : x ∈ segment ℝ b c) :
    segment ℝ b x ∪ segment ℝ x c = segment ℝ b c := by
  apply Subset.antisymm
  · exact union_subset ((convex_segment b c).segment_subset (left_mem_segment ℝ b c) hx)
      ((convex_segment b c).segment_subset hx (right_mem_segment ℝ b c))
  · have hx' : x ∈ range (AffineMap.lineMap b c : ℝ → Plane) := by
      rw [segment_eq_image_lineMap] at hx
      obtain ⟨t, _, ht⟩ := hx
      exact ⟨t, ht⟩
    rw [← insert_endpoints_openSegment]
    intro y hy
    simp only [mem_insert_iff] at hy
    rcases hy with (rfl | rfl | hy)
    · exact Or.inl (left_mem_segment ℝ _ _)
    · exact Or.inr (right_mem_segment ℝ _ _)
    · have hy' := openSegment_subset_union b c hx' hy
      simp only [mem_insert_iff, mem_union] at hy'
      rcases hy' with (rfl | hy' | hy')
      · exact Or.inl (right_mem_segment ℝ _ _)
      · exact Or.inl (openSegment_subset_segment ℝ _ _ hy')
      · exact Or.inr (openSegment_subset_segment ℝ _ _ hy')

private theorem convexHull_triangle_split {a b c x : Plane} (hx : x ∈ segment ℝ b c) :
    convexHull ℝ {a,b,c} = convexHull ℝ {a,b,x} ∪ convexHull ℝ {a,x,c} := by
  rw [convexHull_insert (insert_nonempty _ _), convexHull_pair,
    convexHull_insert (insert_nonempty _ _), convexHull_pair,
    convexHull_insert (insert_nonempty _ _), convexHull_pair,
    ← convexJoin_union_right, segment_split hx]

private theorem fermi_axis_segment {p q r : ℝ} (hp : p ≤ q) (hr : q ≤ r) :
    fermi q 0 ∈ segment ℝ (fermi p 0) (fermi r 0) := by
  let xp := (fermi p 0) 0
  let xq := (fermi q 0) 0
  let xr := (fermi r 0) 0
  have hp' : xp ≤ xq := fermi_x_mono.monotone hp
  have hr' : xq ≤ xr := fermi_x_mono.monotone hr
  by_cases h : xp = xr
  · have he : fermi q 0 = fermi p 0 := by
      apply vector_coord
      · change xq = xp
        linarith
      · change 0 / Real.cosh q = 0 / Real.cosh p
        simp
    rw [he]
    exact left_mem_segment ℝ _ _
  · have hden := sub_pos.mpr (lt_of_le_of_ne (hp'.trans hr') h)
    refine ⟨(xr - xq) / (xr - xp), (xq - xp) / (xr - xp), ?_, ?_, ?_, ?_⟩
    · exact div_nonneg (sub_nonneg.mpr hr') hden.le
    · exact div_nonneg (sub_nonneg.mpr hp') hden.le
    · rw [← add_div, show xr - xq + (xq - xp) = xr - xp by ring, div_self hden.ne']
    · apply vector_coord
      · change (xr - xq) / (xr - xp) * xp + (xq - xp) / (xr - xp) * xr = xq
        field_simp [hden.ne']; ring
      · change (_ : ℝ) * (0 / Real.cosh p) + _ * (0 / Real.cosh r) = 0 / Real.cosh q
        simp

private theorem fermiQuad_fan (h L p q r : ℝ) (hh : 0 < h) (hL : 0 < L)
    (hpq : p < q) (hqr : q < r) :
    let A := fermi 0 (-h)
    let B := fermi L (-h)
    convexHull ℝ {A,B,fermi r 0,fermi p 0} =
      convexHull ℝ {A,B,fermi q 0} ∪ convexHull ℝ {A,fermi q 0,fermi p 0} ∪
        convexHull ℝ {B,fermi r 0,fermi q 0} := by
  dsimp only
  have hx : fermi q 0 ∈ segment ℝ (fermi r 0) (fermi p 0) := by
    rw [segment_symm]
    exact fermi_axis_segment hpq.le hqr.le
  rw [convexHull_quad_other_diagonal (fermi_orient_base L r h hh hL)
      (fermi_orient_base L p h hh hL) (fermi_orient_top 0 p r h hh (hpq.trans hqr))
      (fermi_orient_top L p r h hh (hpq.trans hqr)), convexHull_triangle_split hx]
  calc
    _ = (convexHull ℝ {fermi 0 (-h),fermi L (-h),fermi p 0} ∪
        convexHull ℝ {fermi L (-h),fermi q 0,fermi p 0}) ∪
        convexHull ℝ {fermi L (-h),fermi r 0,fermi q 0} := by ac_rfl
    _ = _ := by
      rw [← convexHull_quad_other_diagonal (fermi_orient_base L q h hh hL)
        (fermi_orient_base L p h hh hL) (fermi_orient_top 0 p q h hh hpq)
        (fermi_orient_top L p q h hh hpq),
        convexHull_quad_diagonal (fermi_orient_base L q h hh hL)
        (fermi_orient_base L p h hh hL) (fermi_orient_top 0 p q h hh hpq)
        (fermi_orient_top L p q h hh hpq)]

private theorem triangle_positive_disjoint {t u : Triangle} {a b : Plane}
    (ht : ∀ ⦃x⦄, x ∈ t.interior → 0 < orient a b x)
    (hu : ∀ ⦃x⦄, x ∈ u.interior → 0 ≤ orient b a x) :
    Disjoint t.interior u.interior := by
  rw [Set.disjoint_left]
  intro x hx hy
  have h := hu hy
  rw [orient_swap] at h
  exact (not_le_of_gt (ht hx)) (neg_nonneg.mp h)

private theorem orient_nonneg_inside {a b c u v x : Plane} {h : orient a b c ≠ 0}
    (ha : 0 ≤ orient u v a) (hb : 0 ≤ orient u v b) (hc : 0 ≤ orient u v c)
    (hx : x ∈ (triangle a b c h).interior) : 0 ≤ orient u v x := by
  have hmem : {a,b,c} ⊆ {z | 0 ≤ orient u v z} := by
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hx' := (triangle a b c h).interior_subset_closedInterior hx
  rw [triangle_closed] at hx'
  exact convexHull_min hmem (convex_left u v) hx'

private theorem dissection_three {s : Set Plane} (a b c : Triangle)
    (ha : ∀ j, a.points j ∈ kleinDisk) (hb : ∀ j, b.points j ∈ kleinDisk)
    (hc : ∀ j, c.points j ∈ kleinDisk)
    (hs : s = a.closedInterior ∪ b.closedInterior ∪ c.closedInterior)
    (hab : Disjoint a.interior b.interior) (hac : Disjoint a.interior c.interior)
    (hbc : Disjoint b.interior c.interior) :
    IsDissection s ![a,b,c] := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · rw [hs]
    ext x
    simp only [mem_iUnion, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, mem_union]
    change (_ ∨ _) ∨ _ ↔ x ∈ a.closedInterior ∨ x ∈ b.closedInterior ∨ x ∈ c.closedInterior
    exact or_assoc
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hab
    · exact hac
    · exact hab.symm
    · exact (hij rfl).elim
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact (hij rfl).elim

private theorem triangle_vertices_disk {a b c : Plane} {h : orient a b c ≠ 0}
    (ha : a ∈ kleinDisk) (hb : b ∈ kleinDisk) (hc : c ∈ kleinDisk) :
    ∀ j, (triangle a b c h).points j ∈ kleinDisk := by
  intro j
  fin_cases j
  · exact ha
  · exact hb
  · exact hc

private theorem trianglesCongruent_refl (t : Triangle) : TrianglesCongruent t t :=
  ⟨Equiv.refl _, fun _ _ => rfl⟩

private theorem fermiQuad_step {h L p q : ℝ} (hh : 0 < h) (hh₁ : h < 1)
    (hL : 0 < L) (hpq : p < q) (hqr : q < p + L) :
    Equidecomposable (fermiQuad h L p) (fermiQuad h L q) := by
  let A := fermi 0 (-h)
  let B := fermi L (-h)
  let U (t : ℝ) := fermi t 0
  let r := p + L
  let s := q + L
  have hrs : r < s := by change p + L < q + L; linarith
  have hqab : 0 < orient A B (U q) := fermi_orient_base L q h hh hL
  have hbrq : 0 < orient B (U r) (U q) := fermi_orient_top L q r h hh hqr
  have haqp : 0 < orient A (U q) (U p) := fermi_orient_top 0 p q h hh hpq
  have hbsr : 0 < orient B (U s) (U r) := fermi_orient_top L r s h hh hrs
  let X := triangle A B (U q) hqab.ne'
  let Y := triangle B (U r) (U q) hbrq.ne'
  let Z := triangle A (U q) (U p) haqp.ne'
  let W := triangle B (U s) (U r) hbsr.ne'
  have hk : (-h) ^ 2 < 1 := by nlinarith [mul_pos hh (sub_pos.mpr hh₁)]
  have h0 : (0 : ℝ) ^ 2 < 1 := by norm_num
  have hA : A ∈ kleinDisk := fermi_disk _ _ hk
  have hB : B ∈ kleinDisk := fermi_disk _ _ hk
  have hU (t : ℝ) : U t ∈ kleinDisk := fermi_disk _ _ h0
  have hXY : Disjoint X.interior Y.interior :=
    triangle_positive_disjoint
      (fun {_} hx => (orient_positive_inside hqab hx).2.1)
      (fun {_} hy => (orient_positive_inside hbrq hy).2.2.le)
  have hXZ : Disjoint X.interior Z.interior :=
    triangle_positive_disjoint
      (fun {_} hx => (orient_positive_inside hqab hx).2.2)
      (fun {_} hz => (orient_positive_inside haqp hz).1.le)
  have hYZ : Disjoint Y.interior Z.interior :=
    triangle_positive_disjoint (fun {_} hy => (orient_positive_inside hbrq hy).2.2)
      (fun {_} hz => orient_nonneg_inside (orient_cycle A B (U q) ▸ hqab.le)
        (by rw [orient_self_right]) (fermi_orient_top L p q h hh hpq).le hz)
  have hXW : Disjoint X.interior W.interior :=
    triangle_positive_disjoint (fun {_} hx => (orient_positive_inside hqab hx).2.1)
      (fun {_} hw => orient_nonneg_inside (by rw [orient_self_right])
        (by rw [orient_swap, orient_rev B (U s) (U q), neg_neg]
            exact (fermi_orient_top L q s h hh (hqr.trans hrs)).le)
        (by rw [orient_swap, orient_rev B (U r) (U q), neg_neg]
            exact hbrq.le) hw)
  have hYW : Disjoint Y.interior W.interior :=
    triangle_positive_disjoint
      (fun {_} hy => (orient_positive_inside hbrq hy).1)
      (fun {_} hw => (orient_positive_inside hbsr hw).2.2.le)
  have hXp : fermiQuad h L p = X.closedInterior ∪ Y.closedInterior ∪ Z.closedInterior := by
    change convexHull ℝ {A,B,U r,U p} = _
    dsimp only [X, Y, Z]
    simp only [triangle_closed]
    rw [fermiQuad_fan h L p q r hh hL hpq hqr]
    dsimp only [A, B, U]
    ac_rfl
  have hXq : fermiQuad h L q = X.closedInterior ∪ Y.closedInterior ∪ W.closedInterior := by
    change convexHull ℝ {A,B,U s,U q} = _
    dsimp only [X, Y, W]
    simp only [triangle_closed]
    have hs : U r ∈ segment ℝ (U s) (U q) := by
      rw [segment_symm]
      exact fermi_axis_segment hqr.le hrs.le
    rw [convexHull_quad_other_diagonal (fermi_orient_base L s h hh hL) hqab
      (fermi_orient_top 0 q s h hh (hqr.trans hrs))
      (fermi_orient_top L q s h hh (hqr.trans hrs)), convexHull_triangle_split hs]
    dsimp only [A, B, U]
    ac_rfl
  refine ⟨3, ![X,Y,Z], ![X,Y,W],
    dissection_three X Y Z (triangle_vertices_disk hA hB (hU q))
      (triangle_vertices_disk hB (hU r) (hU q))
      (triangle_vertices_disk hA (hU q) (hU p)) hXp hXY hXZ hYZ,
    dissection_three X Y W (triangle_vertices_disk hA hB (hU q))
      (triangle_vertices_disk hB (hU r) (hU q))
      (triangle_vertices_disk hB (hU s) (hU r)) hXq hXY hXW hYW, ?_⟩
  intro i
  fin_cases i
  · exact trianglesCongruent_refl X
  · exact trianglesCongruent_refl Y
  · refine ⟨Equiv.refl _, ?_⟩
    let t : Fin 3 → ℝ := ![0,q,p]
    let k : Fin 3 → ℝ := ![-h,0,0]
    have hk' (j : Fin 3) : (k j) ^ 2 < 1 := by
      fin_cases j
      · exact hk
      · exact h0
      · exact h0
    have hZ (j : Fin 3) : Z.points j = fermi (t j) (k j) := by
      fin_cases j <;> rfl
    have hW (j : Fin 3) : W.points j = fermi (t j + L) (k j) := by
      fin_cases j
      · change fermi L (-h) = fermi (0 + L) (-h)
        rw [zero_add]
      · rfl
      · rfl
    intro i j
    change hyperbolicDistance (Z.points i) (Z.points j) =
      hyperbolicDistance (W.points i) (W.points j)
    rw [hZ, hZ, hW, hW, fermi_boost _ _ _ _ _ (hk' i) (hk' j)]

private theorem fermi_middle (a b h : ℝ) :
    fermi ((a + b) / 2) 0 ∈ openSegment ℝ (fermi a (-h)) (fermi b h) := by
  let m := (a + b) / 2
  let d := (a - b) / 2
  let D := Real.cosh a + Real.cosh b
  have ha : m + d = a := by dsimp [m,d]; ring
  have hb : m - d = b := by dsimp [m,d]; ring
  have hD : 0 < D := add_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hs : Real.sinh a + Real.sinh b = 2 * Real.sinh m * Real.cosh d := by
    calc
      _ = Real.sinh (m + d) + Real.sinh (m - d) := by rw [ha,hb]
      _ = _ := by rw [Real.sinh_add, Real.sinh_sub]; ring
  have hc : D = 2 * Real.cosh m * Real.cosh d := by
    calc
      _ = Real.cosh (m + d) + Real.cosh (m - d) := by dsimp [D]; rw [ha,hb]
      _ = _ := by rw [Real.cosh_add, Real.cosh_sub]; ring
  refine ⟨Real.cosh a / D, Real.cosh b / D, div_pos (Real.cosh_pos _) hD,
    div_pos (Real.cosh_pos _) hD, ?_, ?_⟩
  · rw [← add_div]
    exact div_self hD.ne'
  · apply vector_coord
    · change Real.cosh a / D * (Real.sinh a / Real.cosh a) +
        Real.cosh b / D * (Real.sinh b / Real.cosh b) = Real.sinh m / Real.cosh m
      rw [mul_comm (Real.cosh a / D), mul_comm (Real.cosh b / D),
        div_mul_div_cancel₀ (Real.cosh_pos a).ne',
        div_mul_div_cancel₀ (Real.cosh_pos b).ne', ← add_div, hs, hc]
      field_simp [(Real.cosh_pos m).ne', (Real.cosh_pos d).ne']
    · change Real.cosh a / D * (-h / Real.cosh a) +
        Real.cosh b / D * (h / Real.cosh b) = 0 / Real.cosh m
      rw [mul_comm (Real.cosh a / D), mul_comm (Real.cosh b / D),
        div_mul_div_cancel₀ (Real.cosh_pos a).ne',
        div_mul_div_cancel₀ (Real.cosh_pos b).ne', ← add_div, neg_add_cancel, zero_div, zero_div]

private theorem orient_axis (p q : ℝ) (x : Plane) :
    orient (fermi p 0) (fermi q 0) x =
      ((fermi q 0) 0 - (fermi p 0) 0) * x 1 := by
  change (_ - _) * (x 1 - 0 / Real.cosh p) -
    (0 / Real.cosh q - 0 / Real.cosh p) * (_ - _) = _
  simp

private theorem convexHull_three_cycle (a b c : Plane) :
    convexHull ℝ {a,b,c} = convexHull ℝ {b,c,a} := by
  congr 1
  ext x
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

private theorem midpoint_split {a b c m n : Plane}
    (hm : m ∈ segment ℝ a c) (hn : n ∈ segment ℝ b c) :
    convexHull ℝ {a,b,c} =
      convexHull ℝ {a,b,n} ∪ convexHull ℝ {a,n,m} ∪ convexHull ℝ {c,m,n} := by
  have hm' : m ∈ segment ℝ c a := segment_symm ℝ c a ▸ hm
  rw [convexHull_triangle_split hn, convexHull_three_cycle a n c,
    convexHull_triangle_split hm', ← convexHull_three_cycle a n m,
    convexHull_three_cycle n c m, union_assoc]
  ac_rfl

private theorem fermi_triangle_midpoint_cut (h L p : ℝ) (hh : 0 < h) (hh₁ : h < 1)
    (hL : 0 < L) :
    Equidecomposable (convexHull ℝ {fermi 0 (-h),fermi L (-h),fermi (2 * p) h})
      (fermiQuad h L p) := by
  let A := fermi 0 (-h)
  let B := fermi L (-h)
  let C := fermi (2 * p) h
  let U (t : ℝ) := fermi t 0
  let q := p + L / 2
  let r := p + L
  have hpq : p < q := by dsimp [q]; linarith
  have hqr : q < r := by dsimp [q,r]; linarith
  have hqab : 0 < orient A B (U q) := fermi_orient_base L q h hh hL
  have haqp : 0 < orient A (U q) (U p) := fermi_orient_top 0 p q h hh hpq
  have hbrq : 0 < orient B (U r) (U q) := fermi_orient_top L q r h hh hqr
  have hCpos : 0 < C 1 := div_pos hh (Real.cosh_pos _)
  have hcpq : 0 < orient C (U p) (U q) := by
    rw [← orient_cycle C (U p) (U q), orient_axis]
    exact mul_pos (sub_pos.mpr (fermi_x_mono hpq)) hCpos
  let X := triangle A B (U q) hqab.ne'
  let Y := triangle A (U q) (U p) haqp.ne'
  let Z := triangle C (U p) (U q) hcpq.ne'
  let W := triangle B (U r) (U q) hbrq.ne'
  have hkh : h ^ 2 < 1 := by nlinarith [mul_pos hh (sub_pos.mpr hh₁)]
  have hkm : (-h) ^ 2 < 1 := by simpa using hkh
  have hk0 : (0 : ℝ) ^ 2 < 1 := by norm_num
  have hA : A ∈ kleinDisk := fermi_disk _ _ hkm
  have hB : B ∈ kleinDisk := fermi_disk _ _ hkm
  have hC : C ∈ kleinDisk := fermi_disk _ _ hkh
  have hU (t : ℝ) : U t ∈ kleinDisk := fermi_disk _ _ hk0
  have hP (t : ℝ) : 0 ≤ orient (U q) (U p) (fermi t (-h)) := by
    rw [orient_axis]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (fermi_x_mono.monotone hpq.le))
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh.le) (Real.cosh_pos _).le)
  have hXY : Disjoint X.interior Y.interior :=
    triangle_positive_disjoint
      (fun {_} hx => (orient_positive_inside hqab hx).2.2)
      (fun {_} hy => (orient_positive_inside haqp hy).1.le)
  have hXZ : Disjoint X.interior Z.interior :=
    (triangle_positive_disjoint
      (fun {_} hz => (orient_positive_inside hcpq hz).2.1)
      (fun {_} hx => orient_nonneg_inside (hP 0) (hP L) (by rw [orient_self_left]) hx)).symm
  have hYZ : Disjoint Y.interior Z.interior :=
    (triangle_positive_disjoint
      (fun {_} hz => (orient_positive_inside hcpq hz).2.1)
      (fun {_} hy => orient_nonneg_inside (hP 0) (by rw [orient_self_left])
        (by rw [orient_self_right]) hy)).symm
  have hXW : Disjoint X.interior W.interior :=
    triangle_positive_disjoint
      (fun {_} hx => (orient_positive_inside hqab hx).2.1)
      (fun {_} hw => (orient_positive_inside hbrq hw).2.2.le)
  have hYW : Disjoint Y.interior W.interior :=
    (triangle_positive_disjoint
      (fun {_} hw => (orient_positive_inside hbrq hw).2.2)
      (fun {_} hy => orient_nonneg_inside (orient_cycle A B (U q) ▸ hqab.le)
        (by rw [orient_self_right]) (fermi_orient_top L p q h hh hpq).le hy)).symm
  change Equidecomposable (convexHull ℝ {A,B,C}) _
  have hSource : convexHull ℝ {A,B,C} =
      X.closedInterior ∪ Y.closedInterior ∪ Z.closedInterior := by
    have hp : U p ∈ openSegment ℝ A C := by
      simpa only [zero_add, show 2 * p / 2 = p by ring] using fermi_middle 0 (2 * p) h
    have hq : U q ∈ openSegment ℝ B C := by
      simpa only [show (L + 2 * p) / 2 = q by dsimp [q]; ring] using fermi_middle L (2 * p) h
    dsimp only [X,Y,Z]
    simp only [triangle_closed]
    exact midpoint_split (openSegment_subset_segment ℝ _ _ hp)
      (openSegment_subset_segment ℝ _ _ hq)
  have hTarget : fermiQuad h L p =
      X.closedInterior ∪ Y.closedInterior ∪ W.closedInterior := by
    dsimp only [X,Y,W]
    simp only [triangle_closed]
    exact fermiQuad_fan h L p q r hh hL hpq hqr
  refine ⟨3, ![X,Y,Z], ![X,Y,W],
    dissection_three X Y Z (triangle_vertices_disk hA hB (hU q))
      (triangle_vertices_disk hA (hU q) (hU p))
      (triangle_vertices_disk hC (hU p) (hU q)) hSource hXY hXZ hYZ,
    dissection_three X Y W (triangle_vertices_disk hA hB (hU q))
      (triangle_vertices_disk hA (hU q) (hU p))
      (triangle_vertices_disk hB (hU r) (hU q)) hTarget hXY hXW hYW, ?_⟩
  intro i
  fin_cases i
  · exact trianglesCongruent_refl X
  · exact trianglesCongruent_refl Y
  · refine ⟨Equiv.refl _, ?_⟩
    let t : Fin 3 → ℝ := ![2 * p,p,q]
    let k : Fin 3 → ℝ := ![h,0,0]
    have hk (j : Fin 3) : (k j) ^ 2 < 1 := by
      fin_cases j
      · exact hkh
      · exact hk0
      · exact hk0
    have hZ (j : Fin 3) : Z.points j = fermi (t j) (k j) := by
      fin_cases j <;> rfl
    have hW (j : Fin 3) : W.points j = fermi (2 * q - t j) (-k j) := by
      fin_cases j
      · change fermi L (-h) = fermi (2 * q - 2 * p) (-h)
        rw [show 2 * q - 2 * p = L by dsimp [q]; ring]
      · change fermi r 0 = fermi (2 * q - p) (-0)
        rw [show 2 * q - p = r by dsimp [q,r]; ring, neg_zero]
      · change fermi q 0 = fermi (2 * q - q) (-0)
        rw [show 2 * q - q = q by ring, neg_zero]
    intro i j
    change hyperbolicDistance (Z.points i) (Z.points j) =
      hyperbolicDistance (W.points i) (W.points j)
    rw [hZ, hZ, hW, hW, fermi_halfTurn _ _ _ _ _ (hk i) (hk j)]

private theorem equidecomposable_symm {s t : Set Plane} (h : Equidecomposable s t) :
    Equidecomposable t s := by
  obtain ⟨n, ts, tt, hs, ht, hc⟩ := h
  refine ⟨n, tt, ts, ht, hs, fun i => ?_⟩
  obtain ⟨σ, hσ⟩ := hc i
  refine ⟨σ.symm, fun j k => ?_⟩
  simpa only [Equiv.apply_symm_apply] using (hσ (σ.symm j) (σ.symm k)).symm

private theorem fermiQuad_refl {h L p : ℝ} (hh : 0 < h) (hh₁ : h < 1)
    (hL : 0 < L) : Equidecomposable (fermiQuad h L p) (fermiQuad h L p) := by
  obtain ⟨n, _, pieces, _, hd, _⟩ := fermi_triangle_midpoint_cut h L p hh hh₁ hL
  exact ⟨n, pieces, pieces, hd, hd, fun i => trianglesCongruent_refl (pieces i)⟩

private theorem fermiQuad_shift_of_trans
    (htrans : ∀ {s t u : Set Plane}, Equidecomposable s t → Equidecomposable t u →
      Equidecomposable s u)
    {h L p q : ℝ} (hh : 0 < h) (hh₁ : h < 1) (hL : 0 < L) :
    Equidecomposable (fermiQuad h L p) (fermiQuad h L q) := by
  have forward (a b : ℝ) (hab : a < b) :
      Equidecomposable (fermiQuad h L a) (fermiQuad h L b) := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / L)
    have hNpos : (0 : ℝ) < N := (div_pos (sub_pos.mpr hab) hL).trans hN
    let d := (b - a) / (N : ℝ)
    have hd : 0 < d := div_pos (sub_pos.mpr hab) hNpos
    have hdL : d < L := by
      apply (div_lt_iff₀ hNpos).2
      have H := (div_lt_iff₀ hL).1 hN
      rwa [mul_comm]
    let x (n : ℕ) := a + (n : ℝ) * d
    have hx₀ : x 0 = a := by simp [x]
    have hxN : x N = b := by
      dsimp [x,d]
      field_simp [hNpos.ne']
      ring
    have hx (n : ℕ) : x (n + 1) = x n + d := by push_cast [x]; ring
    have invariant (n : ℕ) :
        Equidecomposable (fermiQuad h L a) (fermiQuad h L (x n)) := by
      induction n with
      | zero => rw [hx₀]; exact fermiQuad_refl hh hh₁ hL
      | succ n ih =>
        apply htrans ih
        apply fermiQuad_step hh hh₁ hL <;> rw [hx] <;> linarith
    simpa only [hxN] using invariant N
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · exact forward p q hpq
  · exact fermiQuad_refl hh hh₁ hL
  · exact equidecomposable_symm (forward q p hqp)

private theorem triangle_topological_interior (t : Triangle) :
    interior t.closedInterior = t.interior := by
  let b : AffineBasis (Fin 3) ℝ Plane :=
    ⟨t.points, t.independent, t.span_eq_top finrank_euclideanSpace_fin⟩
  have ht : t.closedInterior = convexHull ℝ (range b) :=
    t.convexHull_eq_closedInterior.symm
  rw [ht, b.interior_convexHull]
  ext x
  constructor
  · intro hx
    change ∀ i, 0 < b.coord i x at hx
    have hs := b.sum_coord_apply_eq_one x
    refine ⟨fun i => b.coord i x, hs, ?_, b.affineCombination_coord_eq_self x⟩
    intro i
    refine ⟨hx i, ?_⟩
    rw [Fin.sum_univ_three] at hs
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    fin_cases i
    · exact (show b.coord 0 x < 1 by linarith)
    · exact (show b.coord 1 x < 1 by linarith)
    · exact (show b.coord 2 x < 1 by linarith)
  · rintro ⟨w, hw, hp, rfl⟩
    intro i
    change 0 < b.coord i (Finset.univ.affineCombination ℝ b w)
    rw [b.coord_apply_combination_of_mem (Finset.mem_univ i) hw]
    exact (hp i).1

private theorem triangle_interior_ae (t : Triangle) :
    t.interior =ᵐ[(volume : Measure Plane)] t.closedInterior := by
  refine (LE.le.eventuallyLE t.interior_subset_closedInterior).antisymm (ae_le_set.mpr ?_)
  have hc : Convex ℝ t.closedInterior := by
    rw [← t.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  have hf := hc.addHaar_frontier (volume : Measure Plane)
  rwa [frontier, t.isClosed_closedInterior.closure_eq, triangle_topological_interior] at hf

private theorem kleinDisk_convex : Convex ℝ kleinDisk := by
  have h : kleinDisk = Metric.ball (0 : Plane) 1 := by
    ext x
    simp [kleinDisk, Metric.mem_ball, dist_zero_right]
  rw [h]
  exact convex_ball _ _

private theorem triangle_subset_disk (t : Triangle) (h : ∀ j, t.points j ∈ kleinDisk) :
    t.closedInterior ⊆ kleinDisk := by
  rw [← t.convexHull_eq_closedInterior]
  exact convexHull_min (range_subset_iff.mpr h) kleinDisk_convex

private theorem norm_sq_lt_one {x : Plane} (hx : x ∈ kleinDisk) : ‖x‖ ^ 2 < 1 := by
  change ‖x‖ < 1 at hx
  nlinarith [mul_pos (sub_pos.mpr hx) (add_pos_of_nonneg_of_pos (norm_nonneg x) zero_lt_one)]

private theorem density_continuous :
    ContinuousOn (fun x : Plane => ((1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖x‖ ^ 2))⁻¹)
      kleinDisk := by
  apply ContinuousOn.inv₀
  · fun_prop
  · intro x hx
    have h := sub_pos.mpr (norm_sq_lt_one hx)
    exact (mul_pos h (Real.sqrt_pos.mpr h)).ne'

private theorem area_dissection {s : Set Plane} {n : ℕ} {pieces : Fin n → Triangle}
    (h : IsDissection s pieces) :
    hyperbolicArea s = ∑ i, hyperbolicArea (pieces i).closedInterior := by
  obtain ⟨hDisk, hUnion, hDisjoint⟩ := h
  rw [hUnion]
  unfold hyperbolicArea
  rw [integral_iUnion_ae, tsum_fintype]
  · intro i
    exact (pieces i).isClosed_closedInterior.measurableSet.nullMeasurableSet
  · intro i j hij
    exact (hDisjoint hij).aedisjoint.congr (triangle_interior_ae (pieces i)).symm
      (triangle_interior_ae (pieces j)).symm
  · apply ContinuousOn.integrableOn_compact
    · exact isCompact_iUnion fun i => (pieces i).isCompact_closedInterior
    · exact density_continuous.mono (iUnion_subset fun i => triangle_subset_disk _ (hDisk i))

private abbrev LorentzSpace := ℝ × Plane

private noncomputable def lorentz : LinearMap.BilinForm ℝ LorentzSpace :=
  LinearMap.BilinForm.linMulLin (LinearMap.fst ℝ ℝ Plane) (LinearMap.fst ℝ ℝ Plane) -
    LinearMap.BilinForm.comp (innerₛₗ ℝ (E := Plane))
      (LinearMap.snd ℝ ℝ Plane) (LinearMap.snd ℝ ℝ Plane)

private theorem lorentz_apply (v w : LorentzSpace) :
    lorentz v w = v.1 * w.1 - inner ℝ v.2 w.2 := rfl

private noncomputable def diskRoot (x : Plane) : ℝ := Real.sqrt (1 - ‖x‖ ^ 2)

private theorem diskRoot_pos {x : Plane} (hx : x ∈ kleinDisk) : 0 < diskRoot x :=
  Real.sqrt_pos.mpr (sub_pos.mpr (norm_sq_lt_one hx))

private noncomputable def lorentzLift (x : Plane) : LorentzSpace :=
  (diskRoot x)⁻¹ • (1, x)

private theorem lorentzLift_apply (x y : Plane) :
    lorentz (lorentzLift x) (lorentzLift y) =
      (1 - inner ℝ x y) / (diskRoot x * diskRoot y) := by
  rw [lorentz_apply]
  change ((diskRoot x)⁻¹ * 1) * ((diskRoot y)⁻¹ * 1) -
      inner ℝ ((diskRoot x)⁻¹ • x) ((diskRoot y)⁻¹ • y) = _
  rw [mul_one, mul_one, real_inner_smul_left, real_inner_smul_right, div_eq_mul_inv, mul_inv]
  ring

private theorem cosh_hyperbolicDistance {x y : Plane} (hx : x ∈ kleinDisk)
    (hy : y ∈ kleinDisk) :
    Real.cosh (hyperbolicDistance x y) = lorentz (lorentzLift x) (lorentzLift y) := by
  rw [lorentzLift_apply]
  change Real.cosh (Real.arcosh _) = _
  apply Real.cosh_arcosh
  change 1 ≤ (1 - inner ℝ x y) / (diskRoot x * diskRoot y)
  rw [le_div_iff₀ (mul_pos (diskRoot_pos hx) (diskRoot_pos hy)), one_mul]
  have hx₀ := sub_nonneg.mpr (norm_sq_lt_one hx).le
  change ‖x‖ < 1 at hx
  change ‖y‖ < 1 at hy
  have hxy : ‖x‖ * ‖y‖ < 1 := by
    calc
      ‖x‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hx.le (norm_nonneg y)
      _ < 1 := by simpa using hy
  calc
    _ = Real.sqrt ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) :=
      (Real.sqrt_mul hx₀ _).symm
    _ ≤ Real.sqrt ((1 - ‖x‖ * ‖y‖) ^ 2) := by
      apply Real.sqrt_le_sqrt
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    _ = 1 - ‖x‖ * ‖y‖ := Real.sqrt_sq (sub_nonneg.mpr hxy.le)
    _ ≤ 1 - inner ℝ x y := sub_le_sub_left (real_inner_le_norm x y) _

private theorem homogeneous_independent_iff (v : Fin 3 → Plane) :
    LinearIndependent ℝ (fun i => ((1 : ℝ), v i)) ↔ AffineIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff, affineIndependent_iff_of_fintype]
  constructor
  · intro h w h₁ h₂
    rw [Finset.weightedVSub_eq_linear_combination Finset.univ h₁] at h₂
    apply h w
    apply Prod.ext
    · simpa only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, mul_one, Prod.fst_zero]
    · simpa only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero]
  · intro h w hw
    have h₁ : ∑ i, w i = 0 := by
      simpa only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, mul_one, Prod.fst_zero]
        using congrArg Prod.fst hw
    have h₂ : ∑ i, w i • v i = 0 := by
      simpa only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero] using congrArg Prod.snd hw
    apply h w h₁
    rwa [Finset.weightedVSub_eq_linear_combination Finset.univ h₁]

private theorem homogeneous_independent (t : Triangle) :
    LinearIndependent ℝ (fun i => ((1 : ℝ), t.points i)) :=
  (homogeneous_independent_iff t.points).2 t.independent

private theorem lorentzLift_independent (t : Triangle) (h : ∀ i, t.points i ∈ kleinDisk) :
    LinearIndependent ℝ (lorentzLift ∘ t.points) := by
  exact (homogeneous_independent t).units_smul
    (fun i => Units.mk0 (diskRoot (t.points i))⁻¹ (inv_ne_zero (diskRoot_pos (h i)).ne'))

private theorem congruent_lorentz (t u : Triangle)
    (ht : ∀ i, t.points i ∈ kleinDisk) (hu : ∀ i, u.points i ∈ kleinDisk)
    (h : TrianglesCongruent t u) :
    ∃ (e : LorentzSpace ≃ₗ[ℝ] LorentzSpace) (σ : Equiv.Perm (Fin 3)),
      (∀ v w, lorentz (e v) (e w) = lorentz v w) ∧
      (∀ i, e (lorentzLift (t.points i)) = lorentzLift (u.points (σ i))) := by
  obtain ⟨σ, hσ⟩ := h
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ LorentzSpace := by
    simp [LorentzSpace, Module.finrank_prod]
  let b := basisOfLinearIndependentOfCardEqFinrank (lorentzLift_independent t ht) hcard
  let c := basisOfLinearIndependentOfCardEqFinrank (lorentzLift_independent u hu) hcard
  have hb : ⇑b = lorentzLift ∘ t.points := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hc : ⇑c = lorentzLift ∘ u.points := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let e := b.equiv c σ
  have he (i : Fin 3) : e (b i) = c (σ i) := by simp only [e, Module.Basis.equiv_apply]
  have hform : LinearMap.BilinForm.comp lorentz e.toLinearMap e.toLinearMap = lorentz := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change lorentz (e (b i)) (e (b j)) = lorentz (b i) (b j)
    rw [he, he, hc, hb]
    change lorentz (lorentzLift (u.points (σ i))) (lorentzLift (u.points (σ j))) =
      lorentz (lorentzLift (t.points i)) (lorentzLift (t.points j))
    rw [← cosh_hyperbolicDistance (hu _) (hu _), ← cosh_hyperbolicDistance (ht i) (ht j), hσ]
  refine ⟨e, σ, fun v w => ?_, fun i => ?_⟩
  · exact congrArg (fun B : LinearMap.BilinForm ℝ LorentzSpace => B v w) hform
  · simpa only [hb, hc, Function.comp_apply] using he i

private theorem lorentzLift_self {x : Plane} (hx : x ∈ kleinDisk) :
    lorentz (lorentzLift x) (lorentzLift x) = 1 := by
  rw [lorentzLift_apply, real_inner_self_eq_norm_sq, ← sq, diskRoot,
    Real.sq_sqrt (sub_nonneg.mpr (norm_sq_lt_one hx).le)]
  exact div_self (sub_pos.mpr (norm_sq_lt_one hx)).ne'

private theorem lorentz_future {v : LorentzSpace} {b : Plane}
    (hb : b ∈ kleinDisk) (hv : 0 < lorentz v v)
    (hvb : 0 < lorentz v (lorentzLift b)) : 0 < v.1 := by
  rw [lorentz_apply, real_inner_self_eq_norm_sq] at hv
  have hnorm : ‖v.2‖ < |v.1| := by
    apply (sq_lt_sq₀ (norm_nonneg _) (abs_nonneg _)).1
    rw [sq_abs]
    nlinarith
  rw [lorentz_apply] at hvb
  change 0 < v.1 * ((diskRoot b)⁻¹ * 1) - inner ℝ v.2 ((diskRoot b)⁻¹ • b) at hvb
  rw [mul_one, real_inner_smul_right, mul_comm v.1, ← mul_sub] at hvb
  have htime := pos_of_mul_pos_right hvb (inv_pos.mpr (diskRoot_pos hb)).le
  have hinner : -‖v.2‖ ≤ inner ℝ v.2 b := by
    have hbound := (abs_le.mp (abs_real_inner_le_norm v.2 b)).1
    change ‖b‖ < 1 at hb
    have hprod := mul_le_mul_of_nonneg_left hb.le (norm_nonneg v.2)
    linarith
  by_contra! h
  rw [abs_of_nonpos h] at hnorm
  linarith

private noncomputable def projectPoint (v : LorentzSpace) : Plane :=
  v.1⁻¹ • v.2

private theorem projectPoint_smul {r : ℝ} (hr : r ≠ 0) (v : LorentzSpace) :
    projectPoint (r • v) = projectPoint v := by
  unfold projectPoint
  change (r * v.1)⁻¹ • (r • v.2) = v.1⁻¹ • v.2
  rw [mul_inv, smul_smul, mul_comm r⁻¹ v.1⁻¹, mul_assoc, inv_mul_cancel₀ hr, mul_one]

private theorem projectPoint_lift {x : Plane} (hx : x ∈ kleinDisk) :
    projectPoint (lorentzLift x) = x := by
  rw [lorentzLift, projectPoint_smul (inv_ne_zero (diskRoot_pos hx).ne')]
  change (1 : ℝ)⁻¹ • x = x
  rw [inv_one, one_smul]

private theorem unit_future_project {v : LorentzSpace}
    (hv₁ : lorentz v v = 1) (hv : 0 < v.1) :
    projectPoint v ∈ kleinDisk ∧ lorentzLift (projectPoint v) = v := by
  rw [lorentz_apply, real_inner_self_eq_norm_sq] at hv₁
  have hv₂ : ‖v.2‖ < v.1 := (sq_lt_sq₀ (norm_nonneg _) hv.le).1 (by nlinarith)
  have hnorm : ‖projectPoint v‖ = ‖v.2‖ / v.1 := by
    rw [projectPoint, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv),
      div_eq_inv_mul]
  have hp : projectPoint v ∈ kleinDisk := by
    change ‖projectPoint v‖ < 1
    rw [hnorm, div_lt_iff₀ hv, one_mul]
    exact hv₂
  have hs : diskRoot (projectPoint v) ^ 2 = (v.1⁻¹) ^ 2 := by
    rw [diskRoot, Real.sq_sqrt (sub_nonneg.mpr (norm_sq_lt_one hp).le), hnorm]
    field_simp [hv.ne']
    nlinarith
  have hr := (sq_eq_sq₀ (diskRoot_pos hp).le (inv_pos.mpr hv).le).1 hs
  refine ⟨hp, ?_⟩
  rw [lorentzLift, hr, inv_inv]
  apply Prod.ext
  · change v.1 * 1 = v.1
    rw [mul_one]
  · change v.1 • (v.1⁻¹ • v.2) = v.2
    exact smul_inv_smul₀ hv.ne' _

private noncomputable def projective (e : LorentzSpace ≃ₗ[ℝ] LorentzSpace) (x : Plane) :
    Plane := projectPoint (e (1, x))

private theorem projective_lift {e : LorentzSpace ≃ₗ[ℝ] LorentzSpace}
    (he : ∀ v w, lorentz (e v) (e w) = lorentz v w)
    {a b x : Plane} (ha : a ∈ kleinDisk) (hb : b ∈ kleinDisk)
    (hab : e (lorentzLift a) = lorentzLift b) (hx : x ∈ kleinDisk) :
    projective e x ∈ kleinDisk ∧ lorentzLift (projective e x) = e (lorentzLift x) := by
  have hu : lorentz (e (lorentzLift x)) (e (lorentzLift x)) = 1 := by
    rw [he, lorentzLift_self hx]
  have hf : 0 < lorentz (e (lorentzLift x)) (lorentzLift b) := by
    rw [← hab, he, ← cosh_hyperbolicDistance hx ha]
    exact Real.cosh_pos _
  have hpos : 0 < (e (lorentzLift x)).1 := lorentz_future hb (by rw [hu]; norm_num) hf
  have hproj : projectPoint (e (lorentzLift x)) = projective e x := by
    rw [lorentzLift, map_smul, projectPoint_smul (inv_ne_zero (diskRoot_pos hx).ne')]
    rfl
  simpa only [hproj] using unit_future_project hu hpos

private theorem projective_denominator_pos {e : LorentzSpace ≃ₗ[ℝ] LorentzSpace}
    (he : ∀ v w, lorentz (e v) (e w) = lorentz v w)
    {a b x : Plane} (ha : a ∈ kleinDisk) (hb : b ∈ kleinDisk)
    (hab : e (lorentzLift a) = lorentzLift b) (hx : x ∈ kleinDisk) :
    0 < (e (1, x)).1 := by
  have h := (projective_lift he ha hb hab hx).2
  have hfst := congrArg Prod.fst h
  simp only [lorentzLift, map_smul] at hfst
  change (diskRoot (projective e x))⁻¹ * 1 = (diskRoot x)⁻¹ * (e (1,x)).1 at hfst
  have hpos : 0 < (diskRoot (projective e x))⁻¹ * 1 :=
    mul_pos (inv_pos.mpr (diskRoot_pos (projective_lift he ha hb hab hx).1)) zero_lt_one
  rw [hfst] at hpos
  exact pos_of_mul_pos_right hpos (inv_pos.mpr (diskRoot_pos hx)).le

private theorem projective_distance {e : LorentzSpace ≃ₗ[ℝ] LorentzSpace}
    (he : ∀ v w, lorentz (e v) (e w) = lorentz v w)
    {a b x y : Plane} (ha : a ∈ kleinDisk) (hb : b ∈ kleinDisk)
    (hab : e (lorentzLift a) = lorentzLift b) (hx : x ∈ kleinDisk) (hy : y ∈ kleinDisk) :
    hyperbolicDistance (projective e x) (projective e y) = hyperbolicDistance x y := by
  change Real.arcosh ((1 - inner ℝ (projective e x) (projective e y)) /
    (diskRoot (projective e x) * diskRoot (projective e y))) =
    Real.arcosh ((1 - inner ℝ x y) / (diskRoot x * diskRoot y))
  rw [← lorentzLift_apply, ← lorentzLift_apply, (projective_lift he ha hb hab hx).2,
    (projective_lift he ha hb hab hy).2, he]

private theorem projective_injective {e : LorentzSpace ≃ₗ[ℝ] LorentzSpace}
    (he : ∀ v w, lorentz (e v) (e w) = lorentz v w)
    {a b : Plane} (ha : a ∈ kleinDisk) (hb : b ∈ kleinDisk)
    (hab : e (lorentzLift a) = lorentzLift b) :
    InjOn (projective e) kleinDisk := by
  intro x hx y hy hxy
  have h := congrArg lorentzLift hxy
  rw [(projective_lift he ha hb hab hx).2, (projective_lift he ha hb hab hy).2] at h
  simpa only [projectPoint_lift hx, projectPoint_lift hy] using
    congrArg projectPoint (e.injective h)

private theorem projective_homogeneous (e : LorentzSpace ≃ₗ[ℝ] LorentzSpace)
    (x : Plane) (hx : (e (1, x)).1 ≠ 0) :
    (1, projective e x) = (e (1, x)).1⁻¹ • e (1, x) := by
  apply Prod.ext
  · change 1 = (e (1, x)).1⁻¹ * (e (1, x)).1
    rw [inv_mul_cancel₀ hx]
  · rfl

private noncomputable def projectiveTriangle (e : LorentzSpace ≃ₗ[ℝ] LorentzSpace)
    (t : Triangle) (ht : ∀ i, 0 < (e (1, t.points i)).1) : Triangle := by
  refine ⟨projective e ∘ t.points, (homogeneous_independent_iff _).1 ?_⟩
  let w (i : Fin 3) := Units.mk0 ((e (1, t.points i)).1)⁻¹
    (inv_ne_zero (ht i).ne')
  have hind := ((homogeneous_independent t).map' e.toLinearMap e.ker).units_smul w
  have heq : (fun i : Fin 3 => (1, projective e (t.points i))) =
      fun i => w i • e (1, t.points i) := by
    funext i
    exact projective_homogeneous e (t.points i) (ht i).ne'
  change LinearIndependent ℝ (fun i : Fin 3 => (1, projective e (t.points i)))
  rw [heq]
  exact hind

private theorem projective_combination (e : LorentzSpace ≃ₗ[ℝ] LorentzSpace)
    (v : Fin 3 → Plane) (w : Fin 3 → ℝ) (x : Plane)
    (hw : ∑ i, w i = 1) (hx : ∑ i, w i • v i = x)
    (hd : (e (1, x)).1 ≠ 0) (hv : ∀ i, (e (1, v i)).1 ≠ 0) :
    let w' (i : Fin 3) := ((e (1, x)).1)⁻¹ * (w i * (e (1, v i)).1)
    (∑ i, w' i = 1) ∧ ∑ i, w' i • projective e (v i) = projective e x := by
  have hsum : (1, x) = ∑ i, w i • ((1 : ℝ), v i) := by
    apply Prod.ext
    · simpa only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, mul_one] using hw.symm
    · simpa only [Prod.snd_sum, Prod.smul_snd] using hx.symm
  have he (i : Fin 3) : (e (1, v i)).1 • projective e (v i) = (e (1, v i)).2 := by
    change (e (1, v i)).1 • ((e (1, v i)).1⁻¹ • (e (1, v i)).2) = _
    exact smul_inv_smul₀ (hv i) _
  have hmap := congrArg e hsum
  simp only [map_sum, map_smul] at hmap
  have hfst := congrArg Prod.fst hmap
  have hsnd := congrArg Prod.snd hmap
  simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul] at hfst
  simp only [Prod.snd_sum, Prod.smul_snd] at hsnd
  dsimp only
  constructor
  · rw [← Finset.mul_sum, ← hfst, inv_mul_cancel₀ hd]
  · simp_rw [mul_smul, he, ← Finset.smul_sum, ← hsnd]
    rfl

private theorem weights_closure {w : Fin 3 → ℝ} (h : ∑ i, w i = 1)
    (hw : ∀ i, 0 ≤ w i) : ∀ i, w i ∈ Icc 0 1 := by
  intro i
  refine ⟨hw i, ?_⟩
  rw [← h]
  exact Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)

private theorem weights_interior {w : Fin 3 → ℝ} (h : ∑ i, w i = 1)
    (hw : ∀ i, 0 < w i) : ∀ i, w i ∈ Ioo 0 1 := by
  have h₀ := hw 0
  have h₁ := hw 1
  have h₂ := hw 2
  rw [Fin.sum_univ_three] at h
  intro i
  refine ⟨hw i, ?_⟩
  fin_cases i
  · change w 0 < 1; linarith
  · change w 1 < 1; linarith
  · change w 2 < 1; linarith

private structure DiskProjectivity where
  linear : LorentzSpace ≃ₗ[ℝ] LorentzSpace
  preserves : ∀ v w, lorentz (linear v) (linear w) = lorentz v w
  sourcePoint : Plane
  targetPoint : Plane
  source_mem : sourcePoint ∈ kleinDisk
  target_mem : targetPoint ∈ kleinDisk
  sends : linear (lorentzLift sourcePoint) = lorentzLift targetPoint

namespace DiskProjectivity

private noncomputable def apply (E : DiskProjectivity) : Plane → Plane := projective E.linear

private theorem lift (E : DiskProjectivity) {x : Plane} (hx : x ∈ kleinDisk) :
    E.apply x ∈ kleinDisk ∧ lorentzLift (E.apply x) = E.linear (lorentzLift x) :=
  projective_lift E.preserves E.source_mem E.target_mem E.sends hx

private theorem denominator (E : DiskProjectivity) {x : Plane} (hx : x ∈ kleinDisk) :
    0 < (E.linear (1, x)).1 :=
  projective_denominator_pos E.preserves E.source_mem E.target_mem E.sends hx

private theorem distance (E : DiskProjectivity) {x y : Plane}
    (hx : x ∈ kleinDisk) (hy : y ∈ kleinDisk) :
    hyperbolicDistance (E.apply x) (E.apply y) = hyperbolicDistance x y :=
  projective_distance E.preserves E.source_mem E.target_mem E.sends hx hy

private theorem injOn (E : DiskProjectivity) : InjOn E.apply kleinDisk :=
  projective_injective E.preserves E.source_mem E.target_mem E.sends

private def symm (E : DiskProjectivity) : DiskProjectivity where
  linear := E.linear.symm
  preserves v w := by
    rw [← E.preserves (E.linear.symm v) (E.linear.symm w)]
    simp
  sourcePoint := E.targetPoint
  targetPoint := E.sourcePoint
  source_mem := E.target_mem
  target_mem := E.source_mem
  sends := E.linear.symm_apply_eq.mpr E.sends.symm

private theorem symm_apply (E : DiskProjectivity) {x : Plane} (hx : x ∈ kleinDisk) :
    E.symm.apply (E.apply x) = x := by
  have h := (E.symm.lift (E.lift hx).1).2
  rw [(E.lift hx).2] at h
  have hh : lorentzLift (E.symm.apply (E.apply x)) = lorentzLift x := by
    simpa only [symm, LinearEquiv.symm_apply_apply] using h
  simpa only [projectPoint_lift hx, projectPoint_lift (E.symm.lift (E.lift hx).1).1]
    using congrArg projectPoint hh

private theorem apply_symm (E : DiskProjectivity) {x : Plane} (hx : x ∈ kleinDisk) :
    E.apply (E.symm.apply x) = x := by
  have h := (E.lift (E.symm.lift hx).1).2
  rw [(E.symm.lift hx).2] at h
  have hh : lorentzLift (E.apply (E.symm.apply x)) = lorentzLift x := by
    simpa only [symm, LinearEquiv.apply_symm_apply] using h
  simpa only [projectPoint_lift hx, projectPoint_lift (E.lift (E.symm.lift hx).1).1]
    using congrArg projectPoint hh

private noncomputable def mapTriangle (E : DiskProjectivity) (t : Triangle)
    (ht : ∀ i, t.points i ∈ kleinDisk) : Triangle :=
  projectiveTriangle E.linear t (fun i => E.denominator (ht i))

private theorem mapTriangle_points (E : DiskProjectivity) (t : Triangle)
    (ht : ∀ i, t.points i ∈ kleinDisk) (i : Fin 3) :
    (E.mapTriangle t ht).points i = E.apply (t.points i) := rfl

private theorem mapTriangle_disk (E : DiskProjectivity) (t : Triangle)
    (ht : ∀ i, t.points i ∈ kleinDisk) (i : Fin 3) :
    (E.mapTriangle t ht).points i ∈ kleinDisk := (E.lift (ht i)).1

private theorem mapTriangle_congruent (E : DiskProjectivity) (t : Triangle)
    (ht : ∀ i, t.points i ∈ kleinDisk) : TrianglesCongruent t (E.mapTriangle t ht) :=
  ⟨Equiv.refl _, fun i j => (E.distance (ht i) (ht j)).symm⟩

private theorem mapsTo_closed (E : DiskProjectivity) (t : Triangle)
    (ht : ∀ i, t.points i ∈ kleinDisk) :
    MapsTo E.apply t.closedInterior (E.mapTriangle t ht).closedInterior := by
  intro x hx
  have hd := E.denominator (triangle_subset_disk t ht hx)
  obtain ⟨w, hw, hwI, hEq⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hEq
  let w' (i : Fin 3) := ((E.linear (1, x)).1)⁻¹ * (w i * (E.linear (1, t.points i)).1)
  obtain ⟨hw', hEq'⟩ := projective_combination E.linear t.points w x hw hEq hd.ne'
    (fun i => (E.denominator (ht i)).ne')
  have hw'₀ (i : Fin 3) : 0 ≤ w' i :=
    mul_nonneg (inv_nonneg.mpr hd.le) (mul_nonneg (hwI i).1 (E.denominator (ht i)).le)
  refine ⟨w', hw', weights_closure hw' hw'₀, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw']
  exact hEq'

private theorem mapsTo_interior (E : DiskProjectivity) (t : Triangle)
    (ht : ∀ i, t.points i ∈ kleinDisk) :
    MapsTo E.apply t.interior (E.mapTriangle t ht).interior := by
  intro x hx
  have hd := E.denominator (triangle_subset_disk t ht (t.interior_subset_closedInterior hx))
  obtain ⟨w, hw, hwI, hEq⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hEq
  let w' (i : Fin 3) := ((E.linear (1, x)).1)⁻¹ * (w i * (E.linear (1, t.points i)).1)
  obtain ⟨hw', hEq'⟩ := projective_combination E.linear t.points w x hw hEq hd.ne'
    (fun i => (E.denominator (ht i)).ne')
  have hw'₀ (i : Fin 3) : 0 < w' i :=
    mul_pos (inv_pos.mpr hd) (mul_pos (hwI i).1 (E.denominator (ht i)))
  refine ⟨w', hw', weights_interior hw' hw'₀, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw']
  exact hEq'

private theorem symm_mapTriangle (E : DiskProjectivity) (t : Triangle)
    (ht : ∀ i, t.points i ∈ kleinDisk) :
    E.symm.mapTriangle (E.mapTriangle t ht) (E.mapTriangle_disk t ht) = t := by
  apply Affine.Simplex.ext
  intro i
  exact E.symm_apply (ht i)

private theorem image_closed (E : DiskProjectivity) (t : Triangle)
    (ht : ∀ i, t.points i ∈ kleinDisk) :
    E.apply '' t.closedInterior = (E.mapTriangle t ht).closedInterior := by
  refine Subset.antisymm (E.mapsTo_closed t ht).image_subset ?_
  intro y hy
  have hyDisk := triangle_subset_disk _ (E.mapTriangle_disk t ht) hy
  have hx := E.symm.mapsTo_closed (E.mapTriangle t ht) (E.mapTriangle_disk t ht) hy
  rw [E.symm_mapTriangle t ht] at hx
  exact ⟨_, hx, E.apply_symm hyDisk⟩

private theorem image_interior (E : DiskProjectivity) (t : Triangle)
    (ht : ∀ i, t.points i ∈ kleinDisk) :
    E.apply '' t.interior = (E.mapTriangle t ht).interior := by
  refine Subset.antisymm (E.mapsTo_interior t ht).image_subset ?_
  intro y hy
  have hyDisk := triangle_subset_disk _ (E.mapTriangle_disk t ht)
    ((E.mapTriangle t ht).interior_subset_closedInterior hy)
  have hx := E.symm.mapsTo_interior (E.mapTriangle t ht) (E.mapTriangle_disk t ht) hy
  rw [E.symm_mapTriangle t ht] at hx
  exact ⟨_, hx, E.apply_symm hyDisk⟩

end DiskProjectivity

private theorem congruent_projectivity (t u : Triangle)
    (ht : ∀ i, t.points i ∈ kleinDisk) (hu : ∀ i, u.points i ∈ kleinDisk)
    (h : TrianglesCongruent t u) :
    ∃ E : DiskProjectivity, E.apply '' t.closedInterior = u.closedInterior := by
  obtain ⟨e, σ, hf, hσ⟩ := congruent_lorentz t u ht hu h
  let E : DiskProjectivity := ⟨e, hf, t.points 0, u.points (σ 0), ht 0, hu _, hσ 0⟩
  refine ⟨E, (E.image_closed t ht).trans ?_⟩
  have hEq : E.mapTriangle t ht = u.reindex σ.symm := by
    apply Affine.Simplex.ext
    intro i
    change E.apply (t.points i) = u.points (σ i)
    have hh := (E.lift (ht i)).2.trans (hσ i)
    simpa only [projectPoint_lift (E.lift (ht i)).1, projectPoint_lift (hu (σ i))]
      using congrArg projectPoint hh
  rw [hEq, Affine.Simplex.closedInterior_reindex]

private theorem triangle_closure_interior (t : Triangle) :
    closure t.interior = t.closedInterior := by
  have hconv : Convex ℝ t.closedInterior := by
    rw [← t.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  have hx : t.interior.Nonempty := by
    let w : Fin 3 → ℝ := fun _ => 1 / 3
    refine ⟨Finset.univ.affineCombination ℝ t.points w, w, ?_, ?_, rfl⟩
    · norm_num [w, Fin.sum_univ_three]
    · intro i; norm_num [w, Set.mem_Ioo]
  rw [← triangle_topological_interior] at hx
  rw [← triangle_topological_interior,
    hconv.closure_interior_eq_closure_of_nonempty_interior hx,
    t.isClosed_closedInterior.closure_eq]

private theorem triangle_interior_mono {t u : Triangle}
    (h : t.closedInterior ⊆ u.closedInterior) : t.interior ⊆ u.interior := by
  rw [← triangle_topological_interior, ← triangle_topological_interior]
  exact interior_mono h

private theorem triangle_disjoint_closed {t u : Triangle} (h : Disjoint t.interior u.interior) :
    Disjoint t.interior u.closedInterior := by
  have hclosed : IsClosed t.interiorᶜ := by
    rw [← triangle_topological_interior]
    exact isOpen_interior.isClosed_compl
  have hh : u.interior ⊆ t.interiorᶜ := by
    intro x hx hu
    exact Set.disjoint_left.mp h hu hx
  have hs := closure_minimal hh hclosed
  rw [triangle_closure_interior u] at hs
  exact Set.disjoint_left.mpr fun x hx hy => hs hy hx

private structure Mesh (s : Set Plane) where
  Index : Type
  finite : Finite Index
  piece : Index → Triangle
  disk : ∀ i j, (piece i).points j ∈ kleinDisk
  cover : s = ⋃ i, (piece i).closedInterior
  disjoint : Pairwise fun i j => Disjoint (piece i).interior (piece j).interior

namespace Mesh

private theorem subset {s : Set Plane} (M : Mesh s) (i : M.Index) :
    (M.piece i).closedInterior ⊆ s := by
  exact (subset_iUnion (fun j => (M.piece j).closedInterior) i).trans M.cover.ge

private def ofDissection {s : Set Plane} {n : ℕ} {ts : Fin n → Triangle}
    (h : IsDissection s ts) : Mesh s :=
  ⟨Fin n, inferInstance, ts, h.1, h.2.1, h.2.2⟩

private def single (t : Triangle) (ht : ∀ i, t.points i ∈ kleinDisk) :
    Mesh t.closedInterior where
  Index := Unit
  finite := inferInstance
  piece := fun _ => t
  disk := fun _ => ht
  cover := by
    ext x
    exact ⟨fun hx => mem_iUnion.mpr ⟨(), hx⟩, fun hx => by
      obtain ⟨_, hx⟩ := mem_iUnion.mp hx
      exact hx⟩
  disjoint := fun i j hij => (hij (Subsingleton.elim i j)).elim

private def retarget {s t : Set Plane} (M : Mesh s) (h : t = s) : Mesh t :=
  ⟨M.Index, M.finite, M.piece, M.disk, h.trans M.cover, M.disjoint⟩

private def refinePieces {s : Set Plane} (M : Mesh s)
    (N : ∀ i, Mesh (M.piece i).closedInterior) : Mesh s where
  Index := Σ i, (N i).Index
  finite := by
    letI : Finite M.Index := M.finite
    letI (i : M.Index) : Finite (N i).Index := (N i).finite
    infer_instance
  piece := fun ij => (N ij.1).piece ij.2
  disk := fun ij => (N ij.1).disk ij.2
  cover := M.cover.trans (by
    rw [iUnion_sigma]
    exact iUnion_congr fun i => (N i).cover)
  disjoint := by
    rintro ⟨i, j⟩ ⟨k, l⟩ h
    by_cases hik : i = k
    · subst k
      exact (N i).disjoint (fun e => h (by cases e; rfl))
    · exact (M.disjoint hik).mono (triangle_interior_mono ((N i).subset j))
        (triangle_interior_mono ((N k).subset l))

private noncomputable def map {s : Set Plane} (M : Mesh s) (E : DiskProjectivity) :
    Mesh (E.apply '' s) where
  Index := M.Index
  finite := M.finite
  piece := fun i => E.mapTriangle (M.piece i) (M.disk i)
  disk := fun i => E.mapTriangle_disk (M.piece i) (M.disk i)
  cover := (congrArg (Set.image E.apply) M.cover).trans (by
    rw [image_iUnion]
    exact iUnion_congr fun i => E.image_closed _ _)
  disjoint := by
    intro i j hij
    rw [← E.image_interior (M.piece i) (M.disk i), ← E.image_interior (M.piece j) (M.disk j)]
    have hi := (M.piece i).interior_subset_closedInterior.trans (triangle_subset_disk _ (M.disk i))
    have hj := (M.piece j).interior_subset_closedInterior.trans (triangle_subset_disk _ (M.disk j))
    rw [Set.disjoint_iff_inter_eq_empty, ← E.injOn.image_inter hi hj,
      Set.disjoint_iff_inter_eq_empty.mp (M.disjoint hij), image_empty]

private theorem equidecomposable {s t : Set Plane} (M : Mesh s) (N : Mesh t)
    (e : M.Index ≃ N.Index) (h : ∀ i, TrianglesCongruent (M.piece i) (N.piece (e i))) :
    Equidecomposable s t := by
  classical
  letI : Finite M.Index := M.finite
  letI := Fintype.ofFinite M.Index
  let f := (Fintype.equivFin M.Index).symm
  refine ⟨_, M.piece ∘ f, N.piece ∘ (f.trans e), ⟨fun i => M.disk (f i), ?_, ?_⟩,
    ⟨fun i => N.disk (e (f i)), ?_, ?_⟩, fun i => h (f i)⟩
  · exact M.cover.trans (f.surjective.iUnion_comp (fun i => (M.piece i).closedInterior)).symm
  · exact fun i j hij => M.disjoint (f.injective.ne hij)
  · exact N.cover.trans ((f.trans e).surjective.iUnion_comp (fun i => (N.piece i).closedInterior)).symm
  · exact fun i j hij => N.disjoint ((f.trans e).injective.ne hij)

end Mesh

private noncomputable def orientAffine (a b : Plane) : Plane →ᵃ[ℝ] ℝ :=
  AffineMap.mk' (orient a b)
    ((b 0 - a 0) • EuclideanSpace.projₗ 1 - (b 1 - a 1) • EuclideanSpace.projₗ 0) a
    (by
      intro x
      change orient a b x =
        (((b 0 - a 0) • EuclideanSpace.projₗ 1 - (b 1 - a 1) •
          EuclideanSpace.projₗ 0 : Plane →ₗ[ℝ] ℝ) : Plane → ℝ) (x - a) +
          orient a b a
      rw [orient_self_left, add_zero]
      rfl)

private theorem orientAffine_apply (a b x : Plane) : orientAffine a b x = orient a b x := rfl

private theorem affine_value_of_weights (f : Plane →ᵃ[ℝ] ℝ) (t : Triangle) (w : Fin 3 → ℝ)
    (hw : ∑ i, w i = 1) :
    f (Finset.univ.affineCombination ℝ t.points w) = ∑ i, w i * f (t.points i) := by
  rw [Finset.map_affineCombination _ _ _ hw, Finset.affineCombination_eq_linear_combination _ _ _ hw]
  rfl

private theorem affine_nonneg_on_triangle (f : Plane →ᵃ[ℝ] ℝ) (t : Triangle)
    (h : ∀ i, 0 ≤ f (t.points i)) :
    ∀ ⦃x⦄, x ∈ t.closedInterior → 0 ≤ f x := by
  rintro x ⟨w, hw, hwI, rfl⟩
  rw [affine_value_of_weights f t w hw]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hwI i).1 (h i)

private theorem affine_pos_on_triangle (f : Plane →ᵃ[ℝ] ℝ) (t : Triangle)
    (h : ∀ i, 0 ≤ f (t.points i)) (hpos : ∃ i, 0 < f (t.points i)) :
    ∀ ⦃x⦄, x ∈ t.interior → 0 < f x := by
  rintro x ⟨w, hw, hwI, rfl⟩
  rw [affine_value_of_weights f t w hw]
  obtain ⟨i, hi⟩ := hpos
  exact (mul_pos (hwI i).1 hi).trans_le
    (Finset.single_le_sum (fun j _ => mul_nonneg (hwI j).1.le (h j)) (Finset.mem_univ i))

private theorem triangle_orient_ne_zero (t : Triangle) :
    orient (t.points 0) (t.points 1) (t.points 2) ≠ 0 := by
  let a := t.points 0
  let b := t.points 1
  let c := t.points 2
  have hab : a ≠ b := t.independent.injective.ne (by decide)
  intro h
  have hline : ∃ r : ℝ, AffineMap.lineMap a b r = c := by
    by_cases h₀ : b 0 - a 0 = 0
    · have h₁ : b 1 - a 1 ≠ 0 := by
        intro h₁
        exact hab (vector_coord (by linarith) (by linarith))
      refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      apply vector_coord
      · simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul, h₀, mul_zero, zero_add]
        change (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 at h
        rw [h₀, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
        linarith [h.resolve_left h₁]
      · simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul, div_mul_cancel₀ _ h₁]
        ring
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      apply vector_coord
      · simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul, div_mul_cancel₀ _ h₀]
        ring
      · simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        change (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 at h
        field_simp [h₀]
        linarith
  obtain ⟨r, hr⟩ := hline
  have hspan : c ∈ affineSpan ℝ ({a,b} : Set Plane) := hr ▸ AffineMap.lineMap_mem_affineSpan_pair r a b
  apply t.independent.notMem_affineSpan_sdiff 2 univ
  apply affineSpan_mono ℝ _ hspan
  intro x hx
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact ⟨0, ⟨mem_univ _, by decide⟩, rfl⟩
  · exact ⟨1, ⟨mem_univ _, by decide⟩, rfl⟩

private theorem triangle_from_points (t : Triangle) :
    triangle (t.points 0) (t.points 1) (t.points 2) (triangle_orient_ne_zero t) = t := by
  apply Affine.Simplex.ext
  intro i
  fin_cases i <;> rfl

private theorem orient_lineMap_right (a b c : Plane) (r : ℝ) :
    orient a b (AffineMap.lineMap b c r) = r * orient a b c := by
  rw [← orientAffine_apply, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
    orientAffine_apply, orientAffine_apply, orient_self_right, mul_zero, zero_add]

private theorem orient_lineMap_middle (a b c : Plane) (r : ℝ) :
    orient a (AffineMap.lineMap b c r) c = (1 - r) * orient a b c := by
  rw [orient_rev, ← AffineMap.lineMap_apply_one_sub c b r, orient_lineMap_right, orient_rev]
  ring

private theorem split_triangle_edge (a b c : Plane) (r : ℝ) (hr : r ∈ Ioo 0 1)
    (h : orient a b c ≠ 0) (ha : a ∈ kleinDisk) (hb : b ∈ kleinDisk) (hc : c ∈ kleinDisk) :
    ∃ l u : Triangle,
      l.points = ![a,b,AffineMap.lineMap b c r] ∧
      u.points = ![a,AffineMap.lineMap b c r,c] ∧
      IsDissection (triangle a b c h).closedInterior ![l,u] := by
  let x := AffineMap.lineMap b c r
  have hx : x ∈ segment ℝ b c := by
    rw [segment_eq_image_lineMap]
    exact ⟨r, ⟨hr.1.le, hr.2.le⟩, rfl⟩
  have hxD := kleinDisk_convex.segment_subset hb hc hx
  have hl : orient a b x ≠ 0 := by
    dsimp only [x]
    rw [orient_lineMap_right]
    exact mul_ne_zero hr.1.ne' h
  have hu : orient a x c ≠ 0 := by
    dsimp only [x]
    rw [orient_lineMap_middle]
    exact mul_ne_zero (sub_pos.mpr hr.2).ne' h
  let l := triangle a b x hl
  let u := triangle a x c hu
  have hdis : Disjoint l.interior u.interior := by
    let f := orient a b c • orientAffine a x
    have hf (y : Plane) : f y = orient a b c * orient a x y := rfl
    have hfa : f a = 0 := by rw [hf, orient_self_left, mul_zero]
    have hfx : f x = 0 := by rw [hf, orient_self_right, mul_zero]
    have hfb : f b < 0 := by
      rw [hf, orient_rev a b x, show orient a b x = r * orient a b c from orient_lineMap_right a b c r]
      nlinarith [mul_pos hr.1 (sq_pos_of_ne_zero h)]
    have hfc : 0 < f c := by
      rw [hf, show orient a x c = (1 - r) * orient a b c from orient_lineMap_middle a b c r]
      nlinarith [mul_pos (sub_pos.mpr hr.2) (sq_pos_of_ne_zero h)]
    have hl' : ∀ i, 0 ≤ (-f) (l.points i) := by
      intro i
      fin_cases i
      · change 0 ≤ -f a; rw [hfa, neg_zero]
      · change 0 ≤ -f b; exact neg_nonneg.mpr hfb.le
      · change 0 ≤ -f x; rw [hfx, neg_zero]
    have hu' : ∀ i, 0 ≤ f (u.points i) := by
      intro i
      fin_cases i
      · change 0 ≤ f a; rw [hfa]
      · change 0 ≤ f x; rw [hfx]
      · exact hfc.le
    rw [Set.disjoint_left]
    intro z hz hz'
    have hz₀ : 0 < -f z := affine_pos_on_triangle (-f) l hl' ⟨1, neg_pos.mpr hfb⟩ hz
    have hz₁ : 0 < f z := affine_pos_on_triangle f u hu' ⟨2, hfc⟩ hz'
    linarith
  refine ⟨l, u, rfl, rfl, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact triangle_vertices_disk (h := hl) ha hb hxD
    · exact triangle_vertices_disk (h := hu) ha hxD hc
  · rw [triangle_closed, convexHull_triangle_split hx, ← triangle_closed _ _ _ hl,
      ← triangle_closed _ _ _ hu]
    change l.closedInterior ∪ u.closedInterior =
      ⋃ i : Fin 2, ((![l,u] : Fin 2 → Triangle) i).closedInterior
    ext y
    simp [Fin.exists_fin_succ]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hdis
    · exact hdis.symm
    · exact (hij rfl).elim

private def Mesh.join {s t : Set Plane} (M : Mesh s) (N : Mesh t)
    (h : Disjoint (interior s) (interior t)) : Mesh (s ∪ t) where
  Index := M.Index ⊕ N.Index
  finite := by
    letI : Finite M.Index := M.finite
    letI : Finite N.Index := N.finite
    infer_instance
  piece := Sum.elim M.piece N.piece
  disk := fun i => Sum.casesOn i M.disk N.disk
  cover := by
    ext x
    constructor
    · rintro (hx | hx)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (M.cover.le hx)
        exact mem_iUnion.mpr ⟨Sum.inl i, hi⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (N.cover.le hx)
        exact mem_iUnion.mpr ⟨Sum.inr i, hi⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      cases i with
      | inl i => exact Or.inl (M.subset i hi)
      | inr i => exact Or.inr (N.subset i hi)
  disjoint := by
    have hM (i : M.Index) : (M.piece i).interior ⊆ interior s := by
      rw [← triangle_topological_interior]; exact interior_mono (M.subset i)
    have hN (i : N.Index) : (N.piece i).interior ⊆ interior t := by
      rw [← triangle_topological_interior]; exact interior_mono (N.subset i)
    rintro (i | i) (j | j) hij
    · exact M.disjoint (fun e => hij (congrArg Sum.inl e))
    · exact h.mono (hM i) (hN j)
    · exact h.symm.mono (hN i) (hM j)
    · exact N.disjoint (fun e => hij (congrArg Sum.inr e))

private theorem split_pair_cover {s : Set Plane} {l u : Triangle}
    (h : IsDissection s ![l,u]) : s = l.closedInterior ∪ u.closedInterior := by
  rw [h.2.1]
  ext x
  simp [Fin.exists_fin_succ]

private theorem split_pair_disjoint {s : Set Plane} {l u : Triangle}
    (h : IsDissection s ![l,u]) : Disjoint (interior l.closedInterior) (interior u.closedInterior) := by
  rw [triangle_topological_interior, triangle_topological_interior]
  have hh := h.2.2 (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hh

private def SignOn (f : Plane →ᵃ[ℝ] ℝ) (s : Set Plane) : Prop :=
  (∀ ⦃x⦄, x ∈ s → 0 ≤ f x) ∨ (∀ ⦃x⦄, x ∈ s → f x ≤ 0)

private theorem signOn_neg {f : Plane →ᵃ[ℝ] ℝ} {s : Set Plane} (h : SignOn (-f) s) :
    SignOn f s := by
  rcases h with h | h
  · exact Or.inr fun x hx => neg_nonneg.mp (h hx)
  · exact Or.inl fun x hx => neg_nonpos.mp (h hx)

private theorem signOn_mono {f : Plane →ᵃ[ℝ] ℝ} {s t : Set Plane}
    (h : SignOn f t) (hst : s ⊆ t) : SignOn f s :=
  h.imp (fun hh _ hx => hh (hst hx)) (fun hh _ hx => hh (hst hx))

private theorem affine_nonneg_at_points (f : Plane →ᵃ[ℝ] ℝ) {t : Triangle} {a b c : Plane}
    (ht : t.points = ![a,b,c]) (ha : 0 ≤ f a) (hb : 0 ≤ f b) (hc : 0 ≤ f c) :
    ∀ ⦃x⦄, x ∈ t.closedInterior → 0 ≤ f x := by
  apply affine_nonneg_on_triangle f t
  rw [ht]
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

private theorem affine_nonpos_at_points (f : Plane →ᵃ[ℝ] ℝ) {t : Triangle} {a b c : Plane}
    (ht : t.points = ![a,b,c]) (ha : f a ≤ 0) (hb : f b ≤ 0) (hc : f c ≤ 0) :
    ∀ ⦃x⦄, x ∈ t.closedInterior → f x ≤ 0 :=
  fun _ hx => neg_nonneg.mp (affine_nonneg_at_points (-f) ht
    (neg_nonneg.mpr ha) (neg_nonneg.mpr hb) (neg_nonneg.mpr hc) hx)

private theorem affine_zero_between (f : Plane →ᵃ[ℝ] ℝ) {b c : Plane}
    (hb : 0 < f b) (hc : f c < 0) :
    ∃ r ∈ Ioo (0 : ℝ) 1, f (AffineMap.lineMap b c r) = 0 := by
  have hd : 0 < f b - f c := by linarith
  refine ⟨f b / (f b - f c), ⟨div_pos hb hd, (div_lt_one hd).2 (by linarith)⟩, ?_⟩
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
  field_simp [hd.ne']
  ring

private theorem triangle_cut_positive (f : Plane →ᵃ[ℝ] ℝ) (a b c : Plane)
    (ha : 0 ≤ f a) (hb : 0 < f b) (hc : f c < 0)
    (h : orient a b c ≠ 0) (haD : a ∈ kleinDisk) (hbD : b ∈ kleinDisk) (hcD : c ∈ kleinDisk) :
    ∃ M : Mesh (triangle a b c h).closedInterior,
      ∀ i, SignOn f (M.piece i).closedInterior := by
  obtain ⟨r, hr, hz⟩ := affine_zero_between f hb hc
  let n := AffineMap.lineMap b c r
  have hn : f n = 0 := hz
  obtain ⟨l, u, hl, hu, hsplit⟩ := split_triangle_edge a b c r hr h haD hbD hcD
  change l.points = ![a,b,n] at hl
  change u.points = ![a,n,c] at hu
  have hlD : ∀ i, l.points i ∈ kleinDisk := hsplit.1 0
  have huD : ∀ i, u.points i ∈ kleinDisk := hsplit.1 1
  let L := Mesh.single l hlD
  have hL : ∀ i : L.Index, SignOn f (L.piece i).closedInterior := fun _ =>
    Or.inl (affine_nonneg_at_points f hl ha hb.le (by rw [hn]))
  suffices ∃ U : Mesh u.closedInterior, ∀ i, SignOn f (U.piece i).closedInterior by
    obtain ⟨U, hU⟩ := this
    refine ⟨(L.join U (split_pair_disjoint hsplit)).retarget (split_pair_cover hsplit), ?_⟩
    rintro (i | i)
    · exact hL i
    · exact hU i
  rcases eq_or_lt_of_le ha with ha₀ | haPos
  · refine ⟨Mesh.single u huD, fun _ => Or.inr ?_⟩
    exact affine_nonpos_at_points f hu ha₀.ge hn.le hc.le
  · obtain ⟨r', hr', hn'⟩ := affine_zero_between f haPos hc
    let z := AffineMap.lineMap a c r'
    have hz' : f z = 0 := hn'
    let v := u.reindex (Equiv.swap (0 : Fin 3) 1)
    have hv (i : Fin 3) : v.points i = (![n,a,c] : Fin 3 → Plane) i := by
      change u.points ((Equiv.swap (0 : Fin 3) 1).symm i) = _
      rw [hu, Equiv.symm_swap]
      fin_cases i <;> simp [Equiv.swap_apply_def]
    have hvD : n ∈ kleinDisk := by
      have hh := huD 1
      rw [hu] at hh
      exact hh
    have hv₀ : orient n a c ≠ 0 := by
      have hh := triangle_orient_ne_zero v
      rw [hv 0, hv 1, hv 2] at hh
      exact hh
    have hvEq : (triangle n a c hv₀).closedInterior = u.closedInterior := by
      have hh : triangle n a c hv₀ = v := by
        apply Affine.Simplex.ext
        exact fun i => (hv i).symm
      rw [hh, Affine.Simplex.closedInterior_reindex]
    obtain ⟨l', u', hl', hu', hsplit'⟩ :=
      split_triangle_edge n a c r' hr' hv₀ hvD haD hcD
    let U := Mesh.ofDissection hsplit'
    refine ⟨U.retarget hvEq.symm, ?_⟩
    intro i
    change Fin 2 at i
    change SignOn f (((![l',u'] : Fin 2 → Triangle) i).closedInterior)
    fin_cases i
    · exact Or.inl (affine_nonneg_at_points f hl' (by rw [hn]) ha (by rw [hz']))
    · exact Or.inr (affine_nonpos_at_points f hu' hn.le hz'.le hc.le)

private theorem perm_two (i j : Fin 3) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 3), σ 1 = i ∧ σ 2 = j := by
  let τ := Equiv.swap (1 : Fin 3) i
  have hτ : τ 1 = i := Equiv.swap_apply_left _ _
  have hτ₂ : τ 2 ≠ i := by rw [← hτ]; exact τ.injective.ne (by decide)
  refine ⟨τ.trans (Equiv.swap (τ 2) j), ?_, ?_⟩
  · change Equiv.swap (τ 2) j (τ 1) = i
    rw [hτ, Equiv.swap_apply_of_ne_of_ne hτ₂.symm hij]
  · exact Equiv.swap_apply_left _ _

private theorem triangle_cut (f : Plane →ᵃ[ℝ] ℝ) (t : Triangle)
    (ht : ∀ i, t.points i ∈ kleinDisk) :
    ∃ M : Mesh t.closedInterior, ∀ i, SignOn f (M.piece i).closedInterior := by
  by_cases hplus : ∃ i, 0 < f (t.points i)
  · by_cases hminus : ∃ i, f (t.points i) < 0
    · obtain ⟨i, hi⟩ := hplus
      obtain ⟨j, hj⟩ := hminus
      have hij : i ≠ j := by rintro rfl; linarith
      obtain ⟨σ, hσ₁, hσ₂⟩ := perm_two i j hij
      let u := t.reindex σ.symm
      have hD (k : Fin 3) : u.points k ∈ kleinDisk := ht (σ k)
      have h₁ : 0 < f (u.points 1) := by
        change 0 < f (t.points (σ 1)); rwa [hσ₁]
      have h₂ : f (u.points 2) < 0 := by
        change f (t.points (σ 2)) < 0; rwa [hσ₂]
      by_cases h₀ : 0 ≤ f (u.points 0)
      · obtain ⟨M, hM⟩ := triangle_cut_positive f _ _ _ h₀ h₁ h₂
          (triangle_orient_ne_zero u) (hD 0) (hD 1) (hD 2)
        have hEq : t.closedInterior = (triangle (u.points 0) (u.points 1) (u.points 2)
            (triangle_orient_ne_zero u)).closedInterior := by
          rw [triangle_from_points, Affine.Simplex.closedInterior_reindex]
        exact ⟨M.retarget hEq, hM⟩
      · let τ := Equiv.swap (1 : Fin 3) 2
        let v := u.reindex τ
        have hv (k : Fin 3) : v.points k = u.points (τ k) := by
          change u.points (τ.symm k) = u.points (τ k)
          rw [Equiv.symm_swap]
        have hv₀ : 0 ≤ (-f) (v.points 0) := by
          rw [hv, show τ 0 = 0 by decide]
          exact neg_nonneg.mpr (le_of_not_ge h₀)
        have hv₁ : 0 < (-f) (v.points 1) := by
          rw [hv, show τ 1 = 2 by decide]
          exact neg_pos.mpr h₂
        have hv₂ : (-f) (v.points 2) < 0 := by
          rw [hv, show τ 2 = 1 by decide]
          exact neg_neg_of_pos h₁
        have hvD (k : Fin 3) : v.points k ∈ kleinDisk := hv k ▸ hD (τ k)
        obtain ⟨M, hM⟩ := triangle_cut_positive (-f) _ _ _ hv₀ hv₁ hv₂
          (triangle_orient_ne_zero v) (hvD 0) (hvD 1) (hvD 2)
        have hEq : t.closedInterior = (triangle (v.points 0) (v.points 1) (v.points 2)
            (triangle_orient_ne_zero v)).closedInterior := by
          rw [triangle_from_points, Affine.Simplex.closedInterior_reindex,
            Affine.Simplex.closedInterior_reindex]
        exact ⟨M.retarget hEq, fun i => signOn_neg (hM i)⟩
    · have hh : ∀ i, 0 ≤ f (t.points i) := fun i => le_of_not_gt (fun h => hminus ⟨i, h⟩)
      exact ⟨Mesh.single t ht, fun _ => Or.inl (affine_nonneg_on_triangle f t hh)⟩
  · have hh : ∀ i, 0 ≤ (-f) (t.points i) := fun i =>
      neg_nonneg.mpr (le_of_not_gt (fun h => hplus ⟨i, h⟩))
    exact ⟨Mesh.single t ht, fun _ => Or.inr (fun _ hx =>
      neg_nonneg.mp (affine_nonneg_on_triangle (-f) t hh hx))⟩

private theorem mesh_cut_all {s : Set Plane} (M : Mesh s)
    (F : Finset (Plane →ᵃ[ℝ] ℝ)) :
    ∃ N : Mesh s, ∀ i, ∀ f ∈ F, SignOn f (N.piece i).closedInterior := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨M, by simp⟩
  | @insert f F hf ih =>
    obtain ⟨N, hN⟩ := ih
    choose P hP using fun i : N.Index => triangle_cut f (N.piece i) (N.disk i)
    refine ⟨N.refinePieces P, ?_⟩
    rintro ⟨i,j⟩ g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact hP i j
    · exact signOn_mono (hN i g hg) ((P i).subset j)

private noncomputable def triangleBasis (t : Triangle) : AffineBasis (Fin 3) ℝ Plane :=
  ⟨t.points, t.independent, t.span_eq_top finrank_euclideanSpace_fin⟩

private theorem triangle_closed_iff_coord (t : Triangle) (x : Plane) :
    x ∈ t.closedInterior ↔ ∀ i, 0 ≤ (triangleBasis t).coord i x := by
  let B := triangleBasis t
  constructor
  · rintro ⟨w, hw, hp, rfl⟩ i
    change 0 ≤ B.coord i (Finset.univ.affineCombination ℝ B w)
    rw [B.coord_apply_combination_of_mem (Finset.mem_univ i) hw]
    exact (hp i).1
  · intro h
    have hw := B.sum_coord_apply_eq_one x
    exact ⟨fun i => B.coord i x, hw, weights_closure hw h, B.affineCombination_coord_eq_self x⟩

private theorem triangle_interior_nonempty (t : Triangle) : t.interior.Nonempty := by
  let w : Fin 3 → ℝ := fun _ => 1 / 3
  have h : ∑ i, w i = 1 := by norm_num [w, Fin.sum_univ_three]
  exact ⟨_, w, h, weights_interior h (fun _ => by norm_num [w]), rfl⟩

private theorem triangle_contained_of_signs (t u : Triangle)
    (h : ∀ i, SignOn ((triangleBasis u).coord i) t.closedInterior)
    {z : Plane} (hz : z ∈ t.interior) (hzu : z ∈ u.closedInterior) :
    t.closedInterior ⊆ u.closedInterior := by
  intro x hx
  rw [triangle_closed_iff_coord] at hzu ⊢
  intro i
  rcases h i with hpos | hneg
  · exact hpos hx
  · let f := (triangleBasis u).coord i
    have hnonneg (j : Fin 3) : 0 ≤ (-f) (t.points j) :=
      neg_nonneg.mpr (hneg (t.point_mem_closedInterior j))
    have hex : ∃ j, 0 < (-f) (t.points j) := by
      by_contra! hh
      have heq (j : Fin 3) : f (t.points j) = 0 := by
        have hz' : (-f) (t.points j) = 0 := le_antisymm (hh j) (hnonneg j)
        exact neg_eq_zero.mp hz'
      let B := triangleBasis t
      let y := u.points i
      have hy : f y = 1 := (triangleBasis u).coord_apply_eq i
      have hEq : Finset.univ.affineCombination ℝ t.points (fun j => B.coord j y) = y :=
        B.affineCombination_coord_eq_self y
      have hz' := affine_value_of_weights f t (fun j => B.coord j y) (B.sum_coord_apply_eq_one y)
      rw [hEq, hy] at hz'
      simp [heq] at hz'
    have hz' : 0 < -f z := affine_pos_on_triangle (-f) t hnonneg hex hz
    exact ((not_lt_of_ge (hzu i)) (neg_pos.mp hz')).elim

private theorem mesh_refine_against {s : Set Plane} (N : Mesh s) (t : Triangle)
    (ht : ∀ i, t.points i ∈ kleinDisk) (hs : t.closedInterior ⊆ s) :
    ∃ M : Mesh t.closedInterior, ∀ i, ∃ j : N.Index,
      (M.piece i).closedInterior ⊆ (N.piece j).closedInterior := by
  classical
  letI : Finite N.Index := N.finite
  letI := Fintype.ofFinite N.Index
  let F : Finset (Plane →ᵃ[ℝ] ℝ) :=
    Finset.univ.image (fun p : N.Index × Fin 3 => (triangleBasis (N.piece p.1)).coord p.2)
  obtain ⟨M, hM⟩ := mesh_cut_all (Mesh.single t ht) F
  refine ⟨M, fun i => ?_⟩
  obtain ⟨z, hz⟩ := triangle_interior_nonempty (M.piece i)
  have hzS := hs (M.subset i ((M.piece i).interior_subset_closedInterior hz))
  obtain ⟨j, hj⟩ := mem_iUnion.mp (N.cover.le hzS)
  refine ⟨j, triangle_contained_of_signs _ _ (fun k => hM i _ ?_) hz hj⟩
  exact Finset.mem_image.mpr ⟨(j,k), Finset.mem_univ _, rfl⟩

private def Mesh.fiber {s : Set Plane} (M N : Mesh s) (f : M.Index → N.Index)
    (h : ∀ i, (M.piece i).closedInterior ⊆ (N.piece (f i)).closedInterior)
    (j : N.Index) : Mesh (N.piece j).closedInterior where
  Index := {i : M.Index // f i = j}
  finite := by
    letI : Finite M.Index := M.finite
    infer_instance
  piece := fun i => M.piece i.1
  disk := fun i => M.disk i.1
  cover := by
    apply Subset.antisymm
    · have hclosed : IsClosed (⋃ i : {i : M.Index // f i = j}, (M.piece i.1).closedInterior) := by
        letI : Finite M.Index := M.finite
        exact isClosed_iUnion_of_finite fun i => (M.piece i.1).isClosed_closedInterior
      rw [← triangle_closure_interior]
      refine closure_minimal ?_ hclosed
      intro x hx
      have hxS := N.subset j ((N.piece j).interior_subset_closedInterior hx)
      obtain ⟨i, hi⟩ := mem_iUnion.mp (M.cover.le hxS)
      have hij : f i = j := by
        by_contra hij
        exact Set.disjoint_left.mp (triangle_disjoint_closed (N.disjoint (fun e => hij e.symm))) hx (h i hi)
      exact mem_iUnion.mpr ⟨⟨i, hij⟩, hi⟩
    · apply iUnion_subset
      intro i
      simpa only [i.property] using h i.1
  disjoint := fun i j hij => M.disjoint (fun hh => hij (Subtype.ext hh))

private theorem trianglesCongruent_symm {a b : Triangle} (h : TrianglesCongruent a b) :
    TrianglesCongruent b a := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ.symm, fun i j => ?_⟩
  simpa only [Equiv.apply_symm_apply] using (hσ (σ.symm i) (σ.symm j)).symm

private theorem trianglesCongruent_trans {a b c : Triangle}
    (h₁ : TrianglesCongruent a b) (h₂ : TrianglesCongruent b c) :
    TrianglesCongruent a c := by
  obtain ⟨σ, hσ⟩ := h₁
  obtain ⟨τ, hτ⟩ := h₂
  exact ⟨σ.trans τ, fun i j => (hσ i j).trans (hτ (σ i) (σ j))⟩

private theorem equidecomposable_trans {s t u : Set Plane}
    (h₁ : Equidecomposable s t) (h₂ : Equidecomposable t u) : Equidecomposable s u := by
  obtain ⟨_, ps, pt, hs, ht, hp⟩ := h₁
  obtain ⟨_, qt, qu, ht', hu, hq⟩ := h₂
  let S := Mesh.ofDissection hs
  let P := Mesh.ofDissection ht
  let Q := Mesh.ofDissection ht'
  let U := Mesh.ofDissection hu
  choose E hE using fun i : P.Index => congruent_projectivity (P.piece i) (S.piece i)
    (P.disk i) (S.disk i) (trianglesCongruent_symm (hp i))
  choose F hF using fun j : Q.Index => congruent_projectivity (Q.piece j) (U.piece j)
    (Q.disk j) (U.disk j) (hq j)
  choose A hA using fun i : P.Index => mesh_refine_against Q (P.piece i) (P.disk i) (P.subset i)
  let C := P.refinePieces A
  have hC (i : C.Index) : ∃ j : Q.Index,
      (C.piece i).closedInterior ⊆ (Q.piece j).closedInterior := hA i.1 i.2
  choose f hf using hC
  let B := fun j => C.fiber Q f hf j
  let S' := S.refinePieces fun i => ((A i).map (E i)).retarget (hE i).symm
  let U' := U.refinePieces fun j => ((B j).map (F j)).retarget (hF j).symm
  let e : S'.Index ≃ U'.Index := (Equiv.sigmaFiberEquiv f).symm
  refine S'.equidecomposable U' e ?_
  rintro ⟨i,j⟩
  have hLeft := (E i).mapTriangle_congruent ((A i).piece j) ((A i).disk j)
  have hRight := (F (f ⟨i,j⟩)).mapTriangle_congruent ((A i).piece j) ((A i).disk j)
  exact trianglesCongruent_trans (trianglesCongruent_symm hLeft) hRight

private theorem fermiQuad_shift {h L p q : ℝ} (hh : 0 < h) (hh₁ : h < 1) (hL : 0 < L) :
    Equidecomposable (fermiQuad h L p) (fermiQuad h L q) :=
  fermiQuad_shift_of_trans equidecomposable_trans hh hh₁ hL

private noncomputable def planeBasis : Module.Basis (Fin 2) ℝ Plane :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

private noncomputable def lorentzBasis : Module.Basis (Unit ⊕ Fin 2) ℝ LorentzSpace :=
  (Module.Basis.singleton Unit ℝ).prod planeBasis

private theorem lorentz_nondegenerate : lorentz.Nondegenerate := by
  have hzero (v : LorentzSpace) (hv : ∀ w, lorentz v w = 0) : v = 0 := by
    have ht : v.1 = 0 := by simpa [lorentz_apply] using hv (1, 0)
    have hs := hv (0, v.2)
    rw [lorentz_apply] at hs
    have hn : ‖v.2‖ ^ 2 = 0 := by
      simpa [real_inner_self_eq_norm_sq] using hs
    exact Prod.ext ht (norm_eq_zero.mp (by nlinarith))
  refine ⟨hzero, fun v hv => hzero v ?_⟩
  intro w
  simpa only [lorentz_apply, mul_comm v.1 w.1, real_inner_comm v.2 w.2] using hv w

private theorem DiskProjectivity.abs_det (E : DiskProjectivity) : |E.linear.toLinearMap.det| = 1 := by
  have h := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero lorentzBasis).mp lorentz_nondegenerate
  have hp : lorentz.comp E.linear.toLinearMap E.linear.toLinearMap = lorentz :=
    LinearMap.ext fun v => LinearMap.ext fun w => E.preserves v w
  have hh := congrArg Matrix.det
    (LinearMap.BilinForm.toMatrix_comp lorentzBasis lorentzBasis lorentz
      E.linear.toLinearMap E.linear.toLinearMap)
  rw [hp, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix] at hh
  have hsq : (E.linear.toLinearMap.det) ^ 2 = 1 := by
    apply mul_right_cancel₀ h
    calc
      _ = E.linear.toLinearMap.det * (LinearMap.BilinForm.toMatrix lorentzBasis lorentz).det *
          E.linear.toLinearMap.det := by ring
      _ = _ := by simpa using hh.symm
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, hsq, one_pow])

private noncomputable def shear (x : Plane) : LorentzSpace →ₗ[ℝ] LorentzSpace :=
  (LinearMap.fst ℝ ℝ Plane).prod
    (LinearMap.snd ℝ ℝ Plane + (LinearMap.fst ℝ ℝ Plane).smulRight x)

private theorem shear_apply (x : Plane) (v : LorentzSpace) :
    shear x v = (v.1, v.2 + v.1 • x) := rfl

private theorem shear_det (x : Plane) : (shear x).det = 1 := by
  let B : Matrix (Fin 2) Unit ℝ := fun i _ => planeBasis.repr x i
  have hmat : LinearMap.toMatrix lorentzBasis lorentzBasis (shear x) =
      Matrix.fromBlocks 1 0 B 1 := by
    ext (i | i) (j | j)
    · simp [lorentzBasis, LinearMap.toMatrix_apply, shear_apply, Subsingleton.elim i j]
    · simp [lorentzBasis, LinearMap.toMatrix_apply, shear_apply]
    · simp [B, lorentzBasis, LinearMap.toMatrix_apply, shear_apply, Matrix.fromBlocks]
    · simp [lorentzBasis, LinearMap.toMatrix_apply, shear_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [← LinearMap.det_toMatrix lorentzBasis, hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    Matrix.det_one, mul_one]

private noncomputable def timeLinear (E : DiskProjectivity) : Plane →ₗ[ℝ] ℝ :=
  (LinearMap.fst ℝ ℝ Plane).comp (E.linear.toLinearMap.comp (LinearMap.inr ℝ ℝ Plane))

private noncomputable def spaceLinear (E : DiskProjectivity) : Plane →ₗ[ℝ] Plane :=
  (LinearMap.snd ℝ ℝ Plane).comp (E.linear.toLinearMap.comp (LinearMap.inr ℝ ℝ Plane))

private noncomputable def projectiveNumeratorDeriv (E : DiskProjectivity) (x : Plane) :
    Plane →ₗ[ℝ] Plane :=
  spaceLinear E - (timeLinear E).smulRight (E.apply x)

private theorem projectiveNumeratorDeriv_det (E : DiskProjectivity) {x : Plane}
    (hx : x ∈ kleinDisk) :
    E.linear.toLinearMap.det = (E.linear (1, x)).1 * (projectiveNumeratorDeriv E x).det := by
  let y := E.apply x
  let d := (E.linear (1, x)).1
  let g := (shear (-y)).comp (E.linear.toLinearMap.comp (shear x))
  have hd : d ≠ 0 := (E.denominator hx).ne'
  have h₁ : g (1, 0) = (d, 0) := by
    have hxy : d • y = (E.linear (1, x)).2 := by
      change d • (d⁻¹ • (E.linear (1, x)).2) = _
      rw [smul_smul, mul_inv_cancel₀ hd, one_smul]
    have hinput : shear x (1, 0) = (1, x) := by simp [shear_apply]
    change shear (-y) (E.linear (shear x (1, 0))) = _
    rw [hinput, shear_apply, smul_neg, hxy, add_neg_cancel]
  have h₂ (v : Plane) : g (0, v) = (timeLinear E v, projectiveNumeratorDeriv E x v) := by
    simp [g, shear_apply, timeLinear, projectiveNumeratorDeriv, spaceLinear, y, sub_eq_add_neg]
  let A : Matrix Unit Unit ℝ := fun _ _ => d
  let B : Matrix Unit (Fin 2) ℝ := fun _ j => timeLinear E (planeBasis j)
  have hmat : LinearMap.toMatrix lorentzBasis lorentzBasis g = Matrix.fromBlocks A B 0
      (LinearMap.toMatrix planeBasis planeBasis (projectiveNumeratorDeriv E x)) := by
    ext (i | i) (j | j) <;> simp [A, B, lorentzBasis, LinearMap.toMatrix_apply,
      h₁, h₂, Matrix.fromBlocks]
  have hg : g.det = d * (projectiveNumeratorDeriv E x).det := by
    rw [← LinearMap.det_toMatrix lorentzBasis, hmat, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_unique, LinearMap.det_toMatrix]
  simpa only [g, LinearMap.det_comp, shear_det, mul_one, one_mul] using hg

private noncomputable def projectiveDeriv (E : DiskProjectivity) (x : Plane) :
    Plane →L[ℝ] Plane :=
  (E.linear (1, x)).1⁻¹ • (projectiveNumeratorDeriv E x).toContinuousLinearMap

private theorem projective_hasFDerivAt (E : DiskProjectivity) {x : Plane} (hx : x ∈ kleinDisk) :
    HasFDerivAt E.apply (projectiveDeriv E x) x := by
  let t : Plane → ℝ := fun z => (E.linear (1, z)).1
  let v : Plane → Plane := fun z => (E.linear (1, z)).2
  let T := (timeLinear E).toContinuousLinearMap
  let V := (spaceLinear E).toContinuousLinearMap
  have he (z : Plane) : E.linear (1, z) = E.linear (1, 0) + E.linear (0, z) := by
    rw [← map_add]
    congr 1
    simp
  have ht : HasFDerivAt t T x := by
    have hfun : t = fun z => (E.linear (1, 0)).1 + T z := funext fun z => by rw [show t z = _ from he z |> congrArg Prod.fst]; rfl
    rw [hfun]
    exact T.hasFDerivAt.const_add _
  have hv : HasFDerivAt v V x := by
    have hfun : v = fun z => (E.linear (1, 0)).2 + V z := funext fun z => by rw [show v z = _ from he z |> congrArg Prod.snd]; rfl
    rw [hfun]
    exact V.hasFDerivAt.const_add _
  have hd : t x ≠ 0 := (E.denominator hx).ne'
  have hInv : HasFDerivAt (fun z => (t z)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((t x) ^ 2)⁻¹)).comp T) x :=
    (hasFDerivAt_inv hd).comp x ht
  have hderiv : (t x)⁻¹ • V +
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((t x) ^ 2)⁻¹)).comp T).smulRight (v x) =
        projectiveDeriv E x := by
    ext1 z
    change (t x)⁻¹ • V z + (T z * -((t x) ^ 2)⁻¹) • v x =
      (t x)⁻¹ • (V z - T z • ((t x)⁻¹ • v x))
    rw [smul_sub, sub_eq_add_neg, smul_smul, smul_smul, ← neg_smul]
    have hscalar : T z * -((t x) ^ 2)⁻¹ = -((t x)⁻¹ * T z * (t x)⁻¹) := by
      field_simp
    rw [hscalar]
  rw [← hderiv]
  exact hInv.smul hv

private theorem projective_abs_det (E : DiskProjectivity) {x : Plane}
    (hx : x ∈ kleinDisk) : |(projectiveDeriv E x).det| = ((E.linear (1, x)).1 ^ 3)⁻¹ := by
  have hd := E.denominator hx
  have h := E.abs_det
  rw [projectiveNumeratorDeriv_det E hx, abs_mul, abs_of_pos hd] at h
  have heq : |(projectiveNumeratorDeriv E x).det| = (E.linear (1, x)).1⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff hd.ne').2 ((mul_comm _ _).trans h)
  change |((E.linear (1, x)).1⁻¹ • projectiveNumeratorDeriv E x).det| = _
  rw [LinearMap.det_smul, finrank_euclideanSpace_fin, abs_mul, heq,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hd.le) _)]
  rw [← pow_succ, inv_pow]

private theorem projective_diskRoot (E : DiskProjectivity) {x : Plane}
    (hx : x ∈ kleinDisk) : diskRoot (E.apply x) = diskRoot x / (E.linear (1, x)).1 := by
  have hh := congrArg Prod.fst (E.lift hx).2
  rw [lorentzLift, lorentzLift, map_smul] at hh
  change (diskRoot (E.apply x))⁻¹ * 1 = (diskRoot x)⁻¹ * (E.linear (1, x)).1 at hh
  rw [mul_one] at hh
  have hd := E.denominator hx
  have h₁ := diskRoot_pos hx
  have h₂ := diskRoot_pos (E.lift hx).1
  apply (eq_div_iff hd.ne').2
  field_simp [h₁.ne', h₂.ne'] at hh
  linarith

private theorem DiskProjectivity.area (E : DiskProjectivity) {s : Set Plane}
    (hs : MeasurableSet s) (hsub : s ⊆ kleinDisk) :
    hyperbolicArea (E.apply '' s) = hyperbolicArea s := by
  unfold hyperbolicArea
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun x hx => (projective_hasFDerivAt E (hsub hx)).hasFDerivWithinAt)
    (E.injOn.mono hsub)]
  apply setIntegral_congr_fun hs
  intro x hx
  have hd := E.denominator (hsub hx)
  have hr := diskRoot_pos (hsub hx)
  have hsq (z : Plane) (hz : z ∈ kleinDisk) : diskRoot z ^ 2 = 1 - ‖z‖ ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (norm_sq_lt_one hz).le)
  change |(projectiveDeriv E x).det| * ((1 - ‖E.apply x‖ ^ 2) * diskRoot (E.apply x))⁻¹ =
    ((1 - ‖x‖ ^ 2) * diskRoot x)⁻¹
  rw [projective_abs_det E (hsub hx), ← hsq x (hsub hx), ← hsq _ (E.lift (hsub hx)).1]
  change ((E.linear (1, x)).1 ^ 3)⁻¹ * (diskRoot (E.apply x) ^ 2 * diskRoot (E.apply x))⁻¹ =
    (diskRoot x ^ 2 * diskRoot x)⁻¹
  rw [projective_diskRoot E (hsub hx)]
  field_simp [hd.ne', hr.ne']

private theorem congruent_area {a b : Triangle}
    (ha : ∀ i, a.points i ∈ kleinDisk) (hb : ∀ i, b.points i ∈ kleinDisk)
    (hab : TrianglesCongruent a b) :
    hyperbolicArea a.closedInterior = hyperbolicArea b.closedInterior := by
  obtain ⟨E, hE⟩ := congruent_projectivity a b ha hb hab
  rw [← hE]
  exact (E.area a.isClosed_closedInterior.measurableSet (triangle_subset_disk _ ha)).symm

theorem equidecomposable_area {s t : Set Plane} (h : Equidecomposable s t) :
    hyperbolicArea s = hyperbolicArea t := by
  obtain ⟨n, a, b, ha, hb, hab⟩ := h
  rw [area_dissection ha, area_dissection hb]
  exact Finset.sum_congr rfl fun i _ => congruent_area (ha.1 i) (hb.1 i) (hab i)

private noncomputable def cutFunction (t : Triangle) (r : ℝ) : Plane →ᵃ[ℝ] ℝ :=
  r • ((triangleBasis t).coord 1 + (triangleBasis t).coord 2) - (triangleBasis t).coord 2

private theorem cutFunction_apply (t : Triangle) (r : ℝ) (x : Plane) :
    cutFunction t r x =
      r * ((triangleBasis t).coord 1 x + (triangleBasis t).coord 2 x) -
        (triangleBasis t).coord 2 x := rfl

private theorem triangleBasis_eval (t : Triangle) (i j : Fin 3) :
    (triangleBasis t).coord i (t.points j) = if i = j then 1 else 0 :=
  (triangleBasis t).coord_apply i j

private theorem cutFunction_vertex (t : Triangle) (r : ℝ) :
    cutFunction t r (t.points 0) = 0 ∧ cutFunction t r (t.points 1) = r ∧
      cutFunction t r (t.points 2) = r - 1 := by
  have a : (2 : Fin 3) ≠ 0 := by decide
  have b : (2 : Fin 3) ≠ 1 := by decide
  have c : (1 : Fin 3) ≠ 2 := by decide
  norm_num [cutFunction_apply, triangleBasis_eval, a, b, c]

private theorem ae_affine_ne_zero (f : Plane →ᵃ[ℝ] ℝ) (hf : ∃ x, f x ≠ 0) :
    ∀ᵐ x ∂(volume : Measure Plane), f x ≠ 0 := by
  let Z := (affineSpan ℝ ({0} : Set ℝ)).comap f
  have hZ (x : Plane) : x ∈ Z ↔ f x = 0 := by
    simp [Z, AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton]
  rw [ae_iff]
  change volume {x : Plane | ¬ f x ≠ 0} = 0
  have hset : {x : Plane | ¬ f x ≠ 0} = (Z : Set Plane) := by
    ext x
    simp [hZ]
  rw [hset]
  apply Measure.addHaar_affineSubspace
  obtain ⟨x, hx⟩ := hf
  intro e
  exact hx ((hZ x).mp (show x ∈ Z by rw [e]; exact AffineSubspace.mem_top ℝ Plane x))

private theorem cutFunction_ae (t : Triangle) (r : ℝ) :
    ∀ᵐ x ∂(volume : Measure Plane), cutFunction t r x ≠ 0 := by
  obtain ⟨_, hb, hc⟩ := cutFunction_vertex t r
  apply ae_affine_ne_zero
  by_cases h : r = 0
  · exact ⟨t.points 2, by rw [hc, h]; norm_num⟩
  · exact ⟨t.points 1, hb.trans_ne h⟩

private noncomputable def areaCutSet (t : Triangle) (r : ℝ) : Set Plane :=
  {x ∈ t.closedInterior | 0 ≤ cutFunction t r x}

private theorem areaCut_continuous (t : Triangle) (ht : ∀ i, t.points i ∈ kleinDisk) :
    Continuous (fun r : ℝ => hyperbolicArea (areaCutSet t r)) := by
  let μ := (volume : Measure Plane).restrict t.closedInterior
  let density := fun x : Plane => ((1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖x‖ ^ 2))⁻¹
  let S := fun r : ℝ => {x : Plane | 0 ≤ cutFunction t r x}
  have hS (r : ℝ) : MeasurableSet (S r) :=
    (isClosed_le continuous_const (cutFunction t r).continuous_of_finiteDimensional).measurableSet
  have hInt : Integrable density μ :=
    (density_continuous.mono (triangle_subset_disk t ht)).integrableOn_compact t.isCompact_closedInterior
  have hEq (r : ℝ) : hyperbolicArea (areaCutSet t r) = ∫ x, (S r).indicator density x ∂μ := by
    unfold hyperbolicArea
    rw [integral_indicator (hS r)]
    change ∫ x in areaCutSet t r, density x ∂volume =
      ∫ x, density x ∂((volume : Measure Plane).restrict t.closedInterior).restrict (S r)
    rw [Measure.restrict_restrict (hS r)]
    congr 2
    exact inter_comm _ _
  simp_rw [hEq]
  apply continuous_iff_continuousAt.mpr
  intro r
  refine continuousAt_of_dominated (bound := fun x => ‖density x‖) ?_ ?_ hInt.norm ?_
  · exact Filter.Eventually.of_forall fun s => (hInt.aestronglyMeasurable.indicator (hS s))
  · refine Filter.Eventually.of_forall fun s => Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ S s <;> simp [hx]
  · have hae : ∀ᵐ x ∂μ, cutFunction t r x ≠ 0 :=
      ae_restrict_of_ae (cutFunction_ae t r)
    filter_upwards [hae] with x hx
    have hc : Continuous (fun s : ℝ => cutFunction t s x) := by
      simp only [cutFunction_apply]
      fun_prop
    rcases lt_or_gt_of_ne hx with hn | hp
    · have hn' : ∀ᶠ s in nhds r, cutFunction t s x < 0 :=
        (isOpen_lt hc continuous_const).eventually_mem hn
      apply continuousAt_const.congr
      filter_upwards [hn'] with s h
      exact (Set.indicator_of_notMem (show x ∉ S s from not_le.mpr h) _).symm
    · have hp' : ∀ᶠ s in nhds r, 0 < cutFunction t s x :=
        (isOpen_lt continuous_const hc).eventually_mem hp
      apply continuousAt_const.congr
      filter_upwards [hp'] with s h
      exact (Set.indicator_of_mem (show x ∈ S s from h.le) _).symm

private theorem areaCut_zero (t : Triangle) : hyperbolicArea (areaCutSet t 0) = 0 := by
  have h : areaCutSet t 0 =ᵐ[(volume : Measure Plane)] (∅ : Set Plane) := by
    filter_upwards [cutFunction_ae t 0] with x hx
    change (x ∈ areaCutSet t 0) = (x ∈ (∅ : Set Plane))
    rw [eq_iff_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hxt, h⟩
    have h₂ := (triangle_closed_iff_coord t x).mp hxt 2
    apply hx
    rw [cutFunction_apply] at h ⊢
    linarith
  unfold hyperbolicArea
  rw [setIntegral_congr_set h, setIntegral_empty]

private theorem areaCut_one (t : Triangle) : hyperbolicArea (areaCutSet t 1) =
    hyperbolicArea t.closedInterior := by
  congr 1
  ext x
  constructor
  · exact And.left
  · intro hx
    refine ⟨hx, ?_⟩
    have h := (triangle_closed_iff_coord t x).mp hx 1
    simpa [cutFunction_apply] using h

private theorem triangle_split_area (t : Triangle) (ht : ∀ i, t.points i ∈ kleinDisk)
    {a : ℝ} (ha : 0 < a) (ha' : a < hyperbolicArea t.closedInterior) :
    ∃ l u : Triangle, IsDissection t.closedInterior ![l,u] ∧
      hyperbolicArea l.closedInterior = a ∧
      hyperbolicArea u.closedInterior = hyperbolicArea t.closedInterior - a := by
  have hm : a ∈ Icc (hyperbolicArea (areaCutSet t 0)) (hyperbolicArea (areaCutSet t 1)) := by
    rw [areaCut_zero, areaCut_one]
    exact ⟨ha.le, ha'.le⟩
  obtain ⟨r, hr, hra⟩ := intermediate_value_Icc zero_le_one (areaCut_continuous t ht).continuousOn hm
  change hyperbolicArea (areaCutSet t r) = a at hra
  have hr' : r ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩
    · intro e
      rw [← e, areaCut_zero] at hra
      exact ha.ne' hra.symm
    · intro e
      rw [e, areaCut_one] at hra
      exact ha'.ne hra.symm
  let f := cutFunction t r
  let v := fun i => t.points i
  let z := AffineMap.lineMap (v 1) (v 2) r
  obtain ⟨l, u, hl, hu, hd⟩ :=
    split_triangle_edge (v 0) (v 1) (v 2) r hr' (triangle_orient_ne_zero t) (ht 0) (ht 1) (ht 2)
  have hd' : IsDissection t.closedInterior ![l,u] :=
    (congrArg (fun x : Triangle => IsDissection x.closedInterior ![l,u])
      (triangle_from_points t)).mp hd
  clear hd
  obtain ⟨hf0, hf1, hf2⟩ := cutFunction_vertex t r
  have hfz : f z = 0 := by
    change f (AffineMap.lineMap (t.points 1) (t.points 2) r) = 0
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, hf1, hf2]
    ring
  have hpos := affine_nonneg_at_points f hl hf0.ge (show 0 ≤ f (v 1) by rw [hf1]; exact hr'.1.le) hfz.ge
  have hneg := affine_nonpos_at_points f hu hf0.le hfz.le (show f (v 2) ≤ 0 by rw [hf2]; linarith [hr'.2])
  have hae : l.closedInterior =ᵐ[(volume : Measure Plane)] areaCutSet t r := by
    filter_upwards [cutFunction_ae t r] with x hx
    rw [eq_iff_iff]
    constructor
    · intro hxl
      exact ⟨(split_pair_cover hd').ge (Or.inl hxl), hpos hxl⟩
    · rintro ⟨hxt, hx₀⟩
      rcases (split_pair_cover hd').le hxt with hxl | hxu
      · exact hxl
      · exact False.elim (hx (le_antisymm (hneg hxu) hx₀))
  have hla : hyperbolicArea l.closedInterior = a := by
    exact (setIntegral_congr_set hae).trans hra
  refine ⟨l, u, hd', hla, ?_⟩
  have hsum := area_dissection hd'
  rw [Fin.sum_univ_two] at hsum
  change hyperbolicArea t.closedInterior = hyperbolicArea l.closedInterior + hyperbolicArea u.closedInterior at hsum
  linarith

private theorem lorentz_comm (u v : LorentzSpace) : lorentz u v = lorentz v u := by
  simp only [lorentz_apply, mul_comm u.1 v.1, real_inner_comm u.2 v.2]

private noncomputable def lorentzCoroot (u : LorentzSpace) : LorentzSpace →ₗ[ℝ] ℝ :=
  (2 / lorentz u u) • lorentz u

private noncomputable def lorentzReflect (u : LorentzSpace) (hu : lorentz u u ≠ 0) :
    LorentzSpace ≃ₗ[ℝ] LorentzSpace :=
  Module.reflection (x := u) (f := lorentzCoroot u) (by
    change (2 / lorentz u u) * lorentz u u = 2
    exact div_mul_cancel₀ 2 hu)

private theorem lorentzReflect_apply (u : LorentzSpace) (hu : lorentz u u ≠ 0) (x : LorentzSpace) :
    lorentzReflect u hu x = x - ((2 / lorentz u u) * lorentz u x) • u := rfl

private theorem lorentzReflect_preserves (u : LorentzSpace) (hu : lorentz u u ≠ 0)
    (x y : LorentzSpace) :
    lorentz (lorentzReflect u hu x) (lorentzReflect u hu y) = lorentz x y := by
  simp only [lorentzReflect_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, lorentz_comm x u]
  field_simp
  <;> ring

private theorem lorentzReflect_sends {x y : LorentzSpace}
    (heq : lorentz x x = lorentz y y) (h : lorentz (x - y) (x - y) ≠ 0) :
    lorentzReflect (x - y) h x = y := by
  have hh : lorentz (x - y) (x - y) = 2 * lorentz (x - y) x := by
    simp only [map_sub, LinearMap.sub_apply, heq, lorentz_comm x y]
    ring
  rw [lorentzReflect_apply, ← mul_div_right_comm, ← hh, div_self h, one_smul, sub_sub_cancel]

private theorem zero_disk : (0 : Plane) ∈ kleinDisk := by simp [kleinDisk]

private theorem zero_lorentzLift : lorentzLift (0 : Plane) = (1, 0) := by
  simp [lorentzLift, diskRoot]

private theorem DiskProjectivity.apply_eq_of_lifts (E : DiskProjectivity) {x y : Plane}
    (hx : x ∈ kleinDisk) (hy : y ∈ kleinDisk) (h : E.linear (lorentzLift x) = lorentzLift y) :
    E.apply x = y := by
  rw [← projectPoint_lift (E.lift hx).1, (E.lift hx).2, h, projectPoint_lift hy]

private theorem normalize_disk_origin (x : Plane) (hx : x ∈ kleinDisk) :
    ∃ E : DiskProjectivity, E.apply x = 0 := by
  by_cases h : x = 0
  · subst x
    let E : DiskProjectivity := ⟨LinearEquiv.refl ℝ LorentzSpace, fun _ _ => rfl,
      0, 0, zero_disk, zero_disk, rfl⟩
    exact ⟨E, E.apply_eq_of_lifts zero_disk zero_disk rfl⟩
  · let u := lorentzLift x - lorentzLift 0
    have hu : lorentz u u ≠ 0 := by
      have hr : diskRoot x < 1 := by
        have hs : diskRoot x ^ 2 = 1 - ‖x‖ ^ 2 :=
          Real.sq_sqrt (sub_nonneg.mpr (norm_sq_lt_one hx).le)
        have hn : 0 < ‖x‖ := norm_pos_iff.mpr h
        nlinarith [diskRoot_pos hx]
      have hi : 1 < (diskRoot x)⁻¹ := (one_lt_inv₀ (diskRoot_pos hx)).mpr hr
      have hp : lorentz (lorentzLift x) (lorentzLift 0) = (diskRoot x)⁻¹ := by
        rw [zero_lorentzLift, lorentz_apply]
        change ((diskRoot x)⁻¹ * 1) * 1 - inner ℝ ((diskRoot x)⁻¹ • x) 0 = _
        simp
      have hv : lorentz u u = 2 - 2 * (diskRoot x)⁻¹ := by
        simp only [u, map_sub, LinearMap.sub_apply, lorentzLift_self hx,
          lorentzLift_self zero_disk, lorentz_comm (lorentzLift 0) (lorentzLift x), hp]
        ring
      rw [hv]
      linarith
    let e := lorentzReflect u hu
    have he : e (lorentzLift x) = lorentzLift 0 :=
      lorentzReflect_sends ((lorentzLift_self hx).trans (lorentzLift_self zero_disk).symm) hu
    let E : DiskProjectivity :=
      ⟨e, lorentzReflect_preserves u hu, x, 0, hx, zero_disk, he⟩
    exact ⟨E, E.apply_eq_of_lifts hx zero_disk he⟩

private theorem normalize_disk_axis (x : Plane) (hx : x ∈ kleinDisk) :
    ∃ E : DiskProjectivity, E.apply 0 = 0 ∧ E.apply x = !₂[‖x‖, 0] := by
  let y : Plane := !₂[‖x‖, 0]
  have hyNorm : ‖y‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [y, abs_of_nonneg (norm_nonneg x)]
  have hy : y ∈ kleinDisk := by rwa [kleinDisk, mem_setOf_eq, hyNorm]
  by_cases hxy : x = y
  · let E : DiskProjectivity := ⟨LinearEquiv.refl ℝ LorentzSpace, fun _ _ => rfl,
      0, 0, zero_disk, zero_disk, rfl⟩
    exact ⟨E, E.apply_eq_of_lifts zero_disk zero_disk rfl,
      E.apply_eq_of_lifts hx hy (congrArg lorentzLift hxy)⟩
  · let u := lorentzLift x - lorentzLift y
    have hroot : diskRoot x = diskRoot y := by rw [diskRoot, diskRoot, hyNorm]
    have htime : u.1 = 0 := by
      change (diskRoot x)⁻¹ * 1 - (diskRoot y)⁻¹ * 1 = 0
      rw [hroot, sub_self]
    have hu₂ : u.2 ≠ 0 := by
      intro h
      have he : lorentzLift x = lorentzLift y := sub_eq_zero.mp (Prod.ext htime h)
      exact hxy (by simpa only [projectPoint_lift hx, projectPoint_lift hy] using congrArg projectPoint he)
    have hu : lorentz u u ≠ 0 := by
      rw [lorentz_apply, htime, real_inner_self_eq_norm_sq, zero_mul, zero_sub]
      exact neg_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hu₂))
    let e := lorentzReflect u hu
    have he : e (lorentzLift x) = lorentzLift y :=
      lorentzReflect_sends ((lorentzLift_self hx).trans (lorentzLift_self hy).symm) hu
    have hL₀ : lorentz u (1, 0) = 0 := by rw [lorentz_apply, htime]; simp
    have h0 : e (lorentzLift 0) = lorentzLift 0 := by
      rw [zero_lorentzLift, show e (1, 0) = _ from lorentzReflect_apply u hu (1, 0), hL₀]
      simp
    let E : DiskProjectivity := ⟨e, lorentzReflect_preserves u hu, 0, 0, zero_disk, zero_disk, h0⟩
    exact ⟨E, E.apply_eq_of_lifts zero_disk zero_disk h0, E.apply_eq_of_lifts hx hy he⟩

private noncomputable def DiskProjectivity.trans (E F : DiskProjectivity) : DiskProjectivity where
  linear := E.linear.trans F.linear
  preserves := fun v w => (F.preserves (E.linear v) (E.linear w)).trans (E.preserves v w)
  sourcePoint := E.sourcePoint
  targetPoint := F.apply E.targetPoint
  source_mem := E.source_mem
  target_mem := (F.lift E.target_mem).1
  sends := by change F.linear (E.linear (lorentzLift E.sourcePoint)) = _; rw [E.sends]; exact (F.lift E.target_mem).2.symm

private theorem DiskProjectivity.apply_trans (E F : DiskProjectivity) {x : Plane}
    (hx : x ∈ kleinDisk) : (E.trans F).apply x = F.apply (E.apply x) :=
  (E.trans F).apply_eq_of_lifts hx (F.lift (E.lift hx).1).1 (by
    change F.linear (E.linear (lorentzLift x)) = _
    rw [← (E.lift hx).2, (F.lift (E.lift hx).1).2])

private theorem fermi_zero : fermi 0 0 = 0 := by
  apply vector_coord <;> simp [fermi]

private theorem fermi_chart {x : Plane} (hx : x ∈ kleinDisk) :
    ∃ t k : ℝ, k ^ 2 < 1 ∧ x = fermi t k ∧ (0 < x 0 → 0 < t) := by
  have hn := norm_sq_lt_one hx
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hn
  change (x 0) ^ 2 + (x 1) ^ 2 < 1 at hn
  let d := Real.sqrt (1 - (x 0) ^ 2)
  have hd' : 0 < 1 - (x 0) ^ 2 := by nlinarith [sq_nonneg (x 1)]
  have hd : 0 < d := Real.sqrt_pos.mpr hd'
  have hd₂ : d ^ 2 = 1 - (x 0) ^ 2 := Real.sq_sqrt hd'.le
  let t := Real.arsinh (x 0 / d)
  let k := x 1 / d
  have hs : Real.sinh t = x 0 / d := Real.sinh_arsinh _
  have hc : Real.cosh t = d⁻¹ := by
    apply (sq_eq_sq₀ (Real.cosh_pos _).le (inv_pos.mpr hd).le).mp
    have hp := Real.cosh_sq_sub_sinh_sq t
    rw [hs] at hp
    rw [inv_pow]
    field_simp [hd.ne'] at hp ⊢
    nlinarith
  refine ⟨t, k, ?_, ?_, fun h => Real.arsinh_pos_iff.mpr (div_pos h hd)⟩
  · change (x 1 / d) ^ 2 < 1
    rw [div_pow, div_lt_one (pow_pos hd _), hd₂]
    linarith
  · apply vector_coord
    · change x 0 = Real.sinh t / Real.cosh t
      rw [hs, hc, div_inv_eq_mul, div_mul_cancel₀ _ hd.ne']
    · change x 1 = k / Real.cosh t
      rw [hc, div_inv_eq_mul, div_mul_cancel₀ _ hd.ne']

private theorem normalize_two_disk {a b : Plane} (ha : a ∈ kleinDisk) (hb : b ∈ kleinDisk)
    (hab : a ≠ b) :
    ∃ (E : DiskProjectivity) (L : ℝ), 0 < L ∧ E.apply a = fermi 0 0 ∧ E.apply b = fermi L 0 := by
  obtain ⟨E, hE⟩ := normalize_disk_origin a ha
  obtain ⟨F, hF₀, hF⟩ := normalize_disk_axis (E.apply b) (E.lift hb).1
  let G := E.trans F
  have hG : G.apply b = !₂[‖E.apply b‖, 0] := (E.apply_trans F hb).trans hF
  obtain ⟨L, k, _, hk, hL⟩ := fermi_chart (G.lift hb).1
  have hk₀ : k = 0 := by
    have heq := congrArg (fun x : Plane => x 1) (hG.symm.trans hk)
    change 0 = k / Real.cosh L at heq
    exact (div_eq_zero_iff.mp heq.symm).resolve_right (Real.cosh_pos _).ne'
  have hpos : 0 < (G.apply b) 0 := by
    rw [hG]
    change 0 < ‖E.apply b‖
    exact norm_pos_iff.mpr (fun h => hab (E.injOn ha hb (hE.trans h.symm)))
  exact ⟨G, L, hL hpos, by rw [fermi_zero, E.apply_trans F ha, hE, hF₀], hk.trans (by rw [hk₀])⟩

private noncomputable def diskMidpoint (a b : Plane) : Plane :=
  projectPoint (lorentzLift a + lorentzLift b)

private theorem diskMidpoint_openSegment {a b : Plane} (ha : a ∈ kleinDisk) (hb : b ∈ kleinDisk) :
    diskMidpoint a b ∈ openSegment ℝ a b := by
  let x := (diskRoot a)⁻¹
  let y := (diskRoot b)⁻¹
  have hx : 0 < x := inv_pos.mpr (diskRoot_pos ha)
  have hy : 0 < y := inv_pos.mpr (diskRoot_pos hb)
  have hs := add_pos hx hy
  refine ⟨x / (x + y), y / (x + y), div_pos hx hs, div_pos hy hs, ?_, ?_⟩
  · rw [← add_div, div_self hs.ne']
  · change (x / (x + y)) • a + (y / (x + y)) • b =
      (x * 1 + y * 1)⁻¹ • (x • a + y • b)
    rw [mul_one, mul_one, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]

private theorem diskMidpoint_mem {a b : Plane} (ha : a ∈ kleinDisk) (hb : b ∈ kleinDisk) :
    diskMidpoint a b ∈ kleinDisk :=
  kleinDisk_convex.segment_subset ha hb (openSegment_subset_segment ℝ _ _ (diskMidpoint_openSegment ha hb))

private theorem diskMidpoint_lift {a b : Plane} (ha : a ∈ kleinDisk) (hb : b ∈ kleinDisk) :
    ∃ r : ℝ, r ≠ 0 ∧ lorentzLift (diskMidpoint a b) = r • (lorentzLift a + lorentzLift b) := by
  let v := lorentzLift a + lorentzLift b
  have hv : v.1 ≠ 0 := by
    change (diskRoot a)⁻¹ * 1 + (diskRoot b)⁻¹ * 1 ≠ 0
    simp only [mul_one]
    exact (add_pos (inv_pos.mpr (diskRoot_pos ha)) (inv_pos.mpr (diskRoot_pos hb))).ne'
  refine ⟨(diskRoot (diskMidpoint a b))⁻¹ * v.1⁻¹,
    mul_ne_zero (inv_ne_zero (diskRoot_pos (diskMidpoint_mem ha hb)).ne') (inv_ne_zero hv), ?_⟩
  rw [lorentzLift, ← smul_smul]
  congr 1
  apply Prod.ext
  · change 1 = v.1⁻¹ * v.1
    rw [inv_mul_cancel₀ hv]
  · rfl

private theorem DiskProjectivity.apply_midpoint (E : DiskProjectivity) {a b : Plane}
    (ha : a ∈ kleinDisk) (hb : b ∈ kleinDisk) :
    E.apply (diskMidpoint a b) = diskMidpoint (E.apply a) (E.apply b) := by
  obtain ⟨r, hr, he⟩ := diskMidpoint_lift ha hb
  rw [← projectPoint_lift (E.lift (diskMidpoint_mem ha hb)).1, (E.lift (diskMidpoint_mem ha hb)).2,
    he, map_smul, projectPoint_smul hr, map_add, ← (E.lift ha).2, ← (E.lift hb).2]
  rfl

private theorem fermi_lift (t k : ℝ) (hk : k ^ 2 < 1) :
    lorentzLift (fermi t k) = (Real.sqrt (1 - k ^ 2))⁻¹ • (Real.cosh t, !₂[Real.sinh t,k]) := by
  have hr := (Real.sqrt_pos.mpr (sub_pos.mpr hk)).ne'
  have hc := (Real.cosh_pos t).ne'
  unfold lorentzLift
  rw [show diskRoot (fermi t k) = _ from fermi_sqrt t k hk]
  apply Prod.ext
  · change (Real.sqrt (1 - k ^ 2) / Real.cosh t)⁻¹ * 1 =
      (Real.sqrt (1 - k ^ 2))⁻¹ * Real.cosh t
    field_simp
  · apply vector_coord
    · change (Real.sqrt (1 - k ^ 2) / Real.cosh t)⁻¹ * (Real.sinh t / Real.cosh t) =
        (Real.sqrt (1 - k ^ 2))⁻¹ * Real.sinh t
      field_simp
    · change (Real.sqrt (1 - k ^ 2) / Real.cosh t)⁻¹ * (k / Real.cosh t) =
        (Real.sqrt (1 - k ^ 2))⁻¹ * k
      field_simp

private theorem diskMidpoint_fermi (s t k : ℝ) (hk : k ^ 2 < 1) :
    diskMidpoint (fermi s (-k)) (fermi t k) = fermi ((s + t) / 2) 0 := by
  let r := Real.sqrt (1 - k ^ 2)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hk)).ne'
  have hk' : (-k) ^ 2 < 1 := by simpa using hk
  unfold diskMidpoint
  rw [fermi_lift s (-k) hk', fermi_lift t k hk, neg_sq, ← smul_add, projectPoint_smul (inv_ne_zero hr)]
  let m := (s + t) / 2
  let d := (s - t) / 2
  have hs : m + d = s := by dsimp [m,d]; ring
  have ht : m - d = t := by dsimp [m,d]; ring
  have hf : Real.cosh s + Real.cosh t = 2 * Real.cosh m * Real.cosh d := by
    rw [← hs, ← ht, Real.cosh_add, Real.cosh_sub]; ring
  have hg : Real.sinh s + Real.sinh t = 2 * Real.sinh m * Real.cosh d := by
    rw [← hs, ← ht, Real.sinh_add, Real.sinh_sub]; ring
  apply vector_coord
  · change (Real.cosh s + Real.cosh t)⁻¹ * (Real.sinh s + Real.sinh t) =
      Real.sinh m / Real.cosh m
    rw [hf, hg]
    field_simp [(Real.cosh_pos m).ne', (Real.cosh_pos d).ne']
    <;> ring
  · change (Real.cosh s + Real.cosh t)⁻¹ * (-k + k) = 0 / Real.cosh m
    simp

private theorem fermi_parameter_of_axis_midpoint {s t k l a : ℝ} (hk : k ^ 2 < 1) (hl : l ^ 2 < 1)
    (hm : diskMidpoint (fermi s k) (fermi t l) = fermi a 0) : k = -l ∧ s = 2 * a - t := by
  let R := Real.sqrt (1 - k ^ 2)
  let S := Real.sqrt (1 - l ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr (sub_pos.mpr hk)
  have hS : 0 < S := Real.sqrt_pos.mpr (sub_pos.mpr hl)
  have hR₂ : R ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (sub_pos.mpr hk).le
  have hS₂ : S ^ 2 = 1 - l ^ 2 := Real.sq_sqrt (sub_pos.mpr hl).le
  have hh := congrArg (fun x : Plane => x 1) hm
  rw [diskMidpoint, fermi_lift _ _ hk, fermi_lift _ _ hl] at hh
  change (R⁻¹ * Real.cosh s + S⁻¹ * Real.cosh t)⁻¹ * (R⁻¹ * k + S⁻¹ * l) =
    0 / Real.cosh a at hh
  have hp : 0 < R⁻¹ * Real.cosh s + S⁻¹ * Real.cosh t :=
    add_pos (mul_pos (inv_pos.mpr hR) (Real.cosh_pos _)) (mul_pos (inv_pos.mpr hS) (Real.cosh_pos _))
  rw [zero_div] at hh
  have hh' := (mul_eq_zero.mp hh).resolve_left (inv_ne_zero hp.ne')
  have hcross : k * S = -(l * R) := by
    field_simp [hR.ne', hS.ne'] at hh'
    linarith
  have hsq := congrArg (fun x : ℝ => x ^ 2) hcross
  rw [mul_pow, neg_sq, mul_pow, hR₂, hS₂] at hsq
  have hsq' : k ^ 2 = l ^ 2 := by nlinarith
  have hRS : R = S := (sq_eq_sq₀ hR.le hS.le).mp (by linarith)
  have hsign : k = -l := by
    rw [hRS, ← neg_mul] at hcross
    exact mul_right_cancel₀ hS.ne' hcross
  have he := hm
  rw [hsign, diskMidpoint_fermi _ _ _ hl] at he
  have ht := fermi_x_mono.injective (congrArg (fun x : Plane => x 0) he)
  exact ⟨hsign, by linarith⟩

private theorem fermi_triangle_shift {h L p q : ℝ} (hh : 0 < h) (hh₁ : h < 1) (hL : 0 < L) :
    Equidecomposable (convexHull ℝ {fermi 0 (-h), fermi L (-h), fermi (2 * p) h})
      (convexHull ℝ {fermi 0 (-h), fermi L (-h), fermi (2 * q) h}) :=
  equidecomposable_trans (fermi_triangle_midpoint_cut h L p hh hh₁ hL)
    (equidecomposable_trans (fermiQuad_shift hh hh₁ hL)
      (equidecomposable_symm (fermi_triangle_midpoint_cut h L q hh hh₁ hL)))

private theorem diskMidpoint_ne {a b c : Plane}
    (ha : a ∈ kleinDisk) (hb : b ∈ kleinDisk) (hc : c ∈ kleinDisk)
    (h : orient a b c ≠ 0) : diskMidpoint a c ≠ diskMidpoint b c := by
  have hac := diskMidpoint_openSegment ha hc
  have hbc := diskMidpoint_openSegment hb hc
  rw [openSegment_eq_image_lineMap] at hac hbc
  obtain ⟨r, hr, hrc⟩ := hac
  obtain ⟨s, hs, hsc⟩ := hbc
  intro e
  have hz := congrArg (orient a c) (hrc.trans (e.trans hsc.symm))
  rw [← orientAffine_apply, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
    orientAffine_apply, orientAffine_apply, orient_self_left, orient_self_right, mul_zero, mul_zero,
    add_zero, ← orientAffine_apply, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
    orientAffine_apply, orientAffine_apply, orient_self_right, mul_zero, add_zero, orient_rev] at hz
  exact (mul_ne_zero (sub_pos.mpr hs.2).ne' (neg_ne_zero.mpr h)) hz.symm

private theorem congruent_equidecomposable {a b : Triangle}
    (ha : ∀ i, a.points i ∈ kleinDisk) (hb : ∀ i, b.points i ∈ kleinDisk)
    (h : TrianglesCongruent a b) : Equidecomposable a.closedInterior b.closedInterior :=
  (Mesh.single a ha).equidecomposable (Mesh.single b hb) (Equiv.refl _) (fun _ => h)

private theorem fermi_orient_triangle (h L t : ℝ) (hh : 0 < h) (hL : 0 < L) :
    0 < orient (fermi 0 (-h)) (fermi L (-h)) (fermi t h) := by
  have hb := fermi_orient_base L t h hh hL
  have hx : 0 < (fermi L (-h)) 0 - (fermi 0 (-h)) 0 :=
    sub_pos.mpr (fermi_x_mono hL)
  have he : orient (fermi 0 (-h)) (fermi L (-h)) (fermi t h) =
      orient (fermi 0 (-h)) (fermi L (-h)) (fermi t 0) +
        ((fermi L (-h)) 0 - (fermi 0 (-h)) 0) * (h / Real.cosh t) := by
    unfold orient
    change (_ - _) * (h / Real.cosh t - _) - (_ - _) * (Real.sinh t / Real.cosh t - _) =
      (_ - _) * (0 / Real.cosh t - _) - (_ - _) * (Real.sinh t / Real.cosh t - _) + _
    rw [zero_div]
    ring
  exact he ▸ add_pos hb (mul_pos hx (div_pos hh (Real.cosh_pos _)))

private noncomputable def fermiTriangle (h L t : ℝ) (hh : 0 < h) (hL : 0 < L) : Triangle :=
  triangle (fermi 0 (-h)) (fermi L (-h)) (fermi t h) (fermi_orient_triangle _ _ _ hh hL).ne'

private theorem fermiTriangle_disk {h L t : ℝ} (hh : 0 < h) (hh₁ : h < 1) (hL : 0 < L) :
    ∀ i, (fermiTriangle h L t hh hL).points i ∈ kleinDisk := by
  have hsq : h ^ 2 < 1 := by nlinarith [mul_pos hh (sub_pos.mpr hh₁)]
  have hsq' : (-h) ^ 2 < 1 := by simpa using hsq
  intro i
  fin_cases i
  · exact fermi_disk 0 (-h) hsq'
  · exact fermi_disk L (-h) hsq'
  · exact fermi_disk t h hsq

private theorem fermi_sign (s t k l : ℝ) (hk : k ^ 2 < 1) (hl : l ^ 2 < 1) :
    hyperbolicDistance (fermi s (-k)) (fermi t (-l)) =
      hyperbolicDistance (fermi s k) (fermi t l) := by
  rw [fermi_distance _ _ _ _ (by simpa using hk) (by simpa using hl),
    fermi_distance _ _ _ _ hk hl, neg_mul_neg, neg_sq, neg_sq]

private theorem fermi_normal (T : Triangle) (hT : ∀ i, T.points i ∈ kleinDisk) :
    ∃ (h L t : ℝ) (hh : 0 < h) (hL : 0 < L), h < 1 ∧
      ∀ i j, hyperbolicDistance (T.points i) (T.points j) =
        hyperbolicDistance ((fermiTriangle h L t hh hL).points i)
          ((fermiTriangle h L t hh hL).points j) := by
  let a := T.points 0
  let b := T.points 1
  let c := T.points 2
  have ha := hT 0
  have hb := hT 1
  have hc := hT 2
  obtain ⟨E, M, hM, hA, hB⟩ := normalize_two_disk
    (diskMidpoint_mem ha hc) (diskMidpoint_mem hb hc)
    (diskMidpoint_ne ha hb hc (triangle_orient_ne_zero T))
  obtain ⟨s, k, hk, hC, _⟩ := fermi_chart (E.lift hc).1
  obtain ⟨u, j, hj, hu, _⟩ := fermi_chart (E.lift ha).1
  obtain ⟨v, l, hl, hv, _⟩ := fermi_chart (E.lift hb).1
  rw [E.apply_midpoint ha hc, hu, hC] at hA
  rw [E.apply_midpoint hb hc, hv, hC] at hB
  obtain ⟨rfl, hu'⟩ := fermi_parameter_of_axis_midpoint hj hk hA
  obtain ⟨rfl, rfl⟩ := fermi_parameter_of_axis_midpoint hl hk hB
  have hn : k ≠ 0 := by
    intro e
    have H := triangle_orient_ne_zero (E.mapTriangle T hT)
    apply H
    change orient (E.apply a) (E.apply b) (E.apply c) = 0
    rw [hu, hv, hC, e, neg_zero]
    simp [orient, fermi]
  let ids : Fin 3 → ℝ := ![u, 2 * M - s, s]
  let heights : Fin 3 → ℝ := ![-k, -k, k]
  have hE (i : Fin 3) : E.apply (T.points i) = fermi (ids i) (heights i) := by
    fin_cases i
    · exact hu
    · exact hv
    · exact hC
  let h := |k|
  have hh : 0 < h := abs_pos.mpr hn
  have hL : 0 < 2 * M := by positivity
  have hh₁ : h < 1 := by
    dsimp [h]
    rw [← sq_abs] at hk
    nlinarith [abs_nonneg k]
  refine ⟨h, 2 * M, 2 * s, hh, hL, hh₁, ?_⟩
  let Z := fermiTriangle h (2 * M) (2 * s) hh hL
  have hD (i : Fin 3) : (heights i) ^ 2 < 1 := by
    fin_cases i <;> simp [heights, hk]
  intro i j
  rw [← E.distance (hT i) (hT j), hE i, hE j]
  change _ = hyperbolicDistance (Z.points i) (Z.points j)
  have hparam (i : Fin 3) :
      Z.points i = fermi (ids i + s) (if 0 ≤ k then heights i else -heights i) := by
    by_cases hsign : 0 ≤ k
    · have he : h = k := abs_of_nonneg hsign
      fin_cases i <;> simp [Z, fermiTriangle, triangle, ids, heights, he, hsign, hu', two_mul]
    · have he : h = -k := abs_of_neg (lt_of_not_ge hsign)
      fin_cases i <;> simp [Z, fermiTriangle, triangle, ids, heights, he, hsign, hu', two_mul]
  rw [hparam i, hparam j]
  split_ifs
  · exact (fermi_boost s _ _ _ _ (hD i) (hD j)).symm
  · rw [fermi_sign _ _ _ _ (hD i) (hD j), fermi_boost s _ _ _ _ (hD i) (hD j)]

private theorem fermi_cosh_distance (s t k l : ℝ) (hk : k ^ 2 < 1) (hl : l ^ 2 < 1) :
    Real.cosh (hyperbolicDistance (fermi s k) (fermi t l)) =
      (Real.cosh (s - t) - k * l) /
        (Real.sqrt (1 - k ^ 2) * Real.sqrt (1 - l ^ 2)) := by
  rw [cosh_hyperbolicDistance (fermi_disk _ _ hk) (fermi_disk _ _ hl), lorentzLift_apply]
  unfold diskRoot
  rw [fermi_inner, fermi_sqrt _ _ hk, fermi_sqrt _ _ hl, div_mul_div_comm,
    div_div_div_cancel_right₀ (mul_ne_zero (Real.cosh_pos s).ne' (Real.cosh_pos t).ne')]

private theorem fermi_height_sq {h : ℝ} (hh : 0 < h) (h₁ : h < 1) : h ^ 2 < 1 := by
  nlinarith [mul_pos hh (sub_pos.mpr h₁)]

private theorem fermiTriangle_shift {h L t u : ℝ} (hh : 0 < h) (h₁ : h < 1) (hL : 0 < L) :
    Equidecomposable (fermiTriangle h L t hh hL).closedInterior
      (fermiTriangle h L u hh hL).closedInterior := by
  unfold fermiTriangle
  rw [triangle_closed, triangle_closed]
  simpa only [show 2 * (t / 2) = t by ring, show 2 * (u / 2) = u by ring] using
    fermi_triangle_shift (p := t / 2) (q := u / 2) hh h₁ hL

private noncomputable def axisTriangle (M h : ℝ) (hM : 0 < M) (hh : 0 < h) : Triangle :=
  triangle (fermi (-M) 0) (fermi M 0) (fermi 0 h) (by
    rw [orient_axis]
    exact (mul_pos (sub_pos.mpr (fermi_x_mono (by linarith)))
      (div_pos hh (Real.cosh_pos 0))).ne')

private theorem axisTriangle_disk {M h : ℝ} (hM : 0 < M) (hh : 0 < h) (h₁ : h < 1) :
    ∀ i, (axisTriangle M h hM hh).points i ∈ kleinDisk := by
  intro i
  fin_cases i
  · exact fermi_disk (-M) 0 (by norm_num)
  · exact fermi_disk M 0 (by norm_num)
  · exact fermi_disk 0 h (fermi_height_sq hh h₁)

private theorem isosceles_axis_normal (T : Triangle) (hT : ∀ i, T.points i ∈ kleinDisk)
    (hIso : hyperbolicDistance (T.points 0) (T.points 2) =
      hyperbolicDistance (T.points 1) (T.points 2)) :
    ∃ (M h : ℝ) (hM : 0 < M) (hh : 0 < h), h < 1 ∧
      ∀ i j, hyperbolicDistance (T.points i) (T.points j) =
        hyperbolicDistance ((axisTriangle M h hM hh).points i)
          ((axisTriangle M h hM hh).points j) := by
  let a := T.points 0
  let b := T.points 1
  let c := T.points 2
  have ha := hT 0
  have hb := hT 1
  have hc := hT 2
  have hn : diskMidpoint a b ≠ b := fun he =>
    (T.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1))
      (right_mem_openSegment_iff.mp (he ▸ diskMidpoint_openSegment ha hb))
  obtain ⟨E, M, hM, hmid, hB⟩ := normalize_two_disk (diskMidpoint_mem ha hb) hb hn
  obtain ⟨s, k, hk, hC, _⟩ := fermi_chart (E.lift hc).1
  obtain ⟨u, j, hj, hA, _⟩ := fermi_chart (E.lift ha).1
  rw [E.apply_midpoint ha hb, hA, hB] at hmid
  have hz : (0 : ℝ) ^ 2 < 1 := by norm_num
  obtain ⟨hj₀, hu⟩ := fermi_parameter_of_axis_midpoint hj hz hmid
  have hA' : E.apply a = fermi (-M) 0 := by simpa [hj₀, hu] using hA
  have he : Real.cosh (-M - s) = Real.cosh (M - s) := by
    change hyperbolicDistance a c = hyperbolicDistance b c at hIso
    rw [← E.distance ha hc, ← E.distance hb hc, hA', hB, hC] at hIso
    have hcosh := congrArg Real.cosh hIso
    rw [fermi_cosh_distance _ _ _ _ hz hk, fermi_cosh_distance _ _ _ _ hz hk] at hcosh
    simp only [zero_mul, sub_zero] at hcosh
    exact (div_left_inj' (mul_ne_zero (Real.sqrt_pos.mpr (sub_pos.mpr hz)).ne'
      (Real.sqrt_pos.mpr (sub_pos.mpr hk)).ne')).mp hcosh
  have hs : s = 0 := by
    rw [Real.cosh_sub, Real.cosh_sub, Real.cosh_neg, Real.sinh_neg] at he
    apply Real.sinh_injective
    rw [Real.sinh_zero]
    by_contra hne
    have hp := mul_ne_zero (Real.sinh_pos_iff.mpr hM).ne' hne
    apply hp
    linarith
  rw [hs] at hC
  have hk₀ : k ≠ 0 := by
    intro e
    have H := triangle_orient_ne_zero (E.mapTriangle T hT)
    apply H
    change orient (E.apply a) (E.apply b) (E.apply c) = 0
    rw [hA', hB, hC, e, orient_axis]
    simp [fermi]
  let h := |k|
  have hh : 0 < h := abs_pos.mpr hk₀
  have h₁ : h < 1 := by
    dsimp [h]
    rw [← sq_abs] at hk
    nlinarith [abs_nonneg k]
  refine ⟨M, h, hM, hh, h₁, ?_⟩
  let ts : Fin 3 → ℝ := ![-M, M, 0]
  let ks : Fin 3 → ℝ := ![0, 0, k]
  have hE (i : Fin 3) : E.apply (T.points i) = fermi (ts i) (ks i) := by
    fin_cases i
    · exact hA'
    · exact hB
    · exact hC
  have hD (i : Fin 3) : (ks i) ^ 2 < 1 := by
    fin_cases i
    · exact hz
    · exact hz
    · exact hk
  let Z := axisTriangle M h hM hh
  have hparam (i : Fin 3) :
      Z.points i = fermi (ts i) (if 0 ≤ k then ks i else -ks i) := by
    by_cases hsign : 0 ≤ k
    · have he : h = k := abs_of_nonneg hsign
      fin_cases i <;> simp [Z, axisTriangle, triangle, ts, ks, he, hsign]
    · have he : h = -k := abs_of_neg (lt_of_not_ge hsign)
      fin_cases i <;> simp [Z, axisTriangle, triangle, ts, ks, he, hsign]
  intro i j
  rw [← E.distance (hT i) (hT j), hE i, hE j]
  change _ = hyperbolicDistance (Z.points i) (Z.points j)
  rw [hparam i, hparam j]
  split_ifs
  · rfl
  · exact (fermi_sign _ _ _ _ (hD i) (hD j)).symm

private theorem hyperbolicArea_pos_of_interior {s : Set Plane} (hs : MeasurableSet s)
    (hDisk : s ⊆ kleinDisk) (hInt : (interior s).Nonempty)
    (hIntegrable : IntegrableOn (fun x : Plane =>
      ((1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖x‖ ^ 2))⁻¹) s (volume : Measure Plane)) :
    0 < hyperbolicArea s := by
  have hp (x : Plane) (hx : x ∈ s) : 0 < ((1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖x‖ ^ 2))⁻¹ :=
    inv_pos.mpr (mul_pos (sub_pos.mpr (norm_sq_lt_one (hDisk hx))) (diskRoot_pos (hDisk hx)))
  unfold hyperbolicArea
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem hs).mono fun x hx => (hp x hx).le) hIntegrable).mpr
  rw [inter_eq_self_of_subset_right fun x hx => Function.mem_support.mpr (hp x hx).ne']
  exact Measure.measure_pos_of_nonempty_interior _ hInt

private theorem triangle_area_pos (t : Triangle) (ht : ∀ i, t.points i ∈ kleinDisk) :
    0 < hyperbolicArea t.closedInterior :=
  hyperbolicArea_pos_of_interior t.isClosed_closedInterior.measurableSet (triangle_subset_disk t ht)
    (triangle_topological_interior t ▸ triangle_interior_nonempty t)
    ((density_continuous.mono (triangle_subset_disk t ht)).integrableOn_compact t.isCompact_closedInterior)

private theorem hyperbolicArea_strict_mono {s t : Set Plane} (hs : MeasurableSet s)
    (ht : IsCompact t) (hDisk : t ⊆ kleinDisk) (hst : s ⊆ t)
    (hInt : (interior (t \ s)).Nonempty) : hyperbolicArea s < hyperbolicArea t := by
  have hIntT : IntegrableOn _ t (volume : Measure Plane) :=
    (density_continuous.mono hDisk).integrableOn_compact ht
  have hp := hyperbolicArea_pos_of_interior (ht.measurableSet.diff hs)
    (sdiff_subset.trans hDisk) hInt (hIntT.mono_set sdiff_subset)
  unfold hyperbolicArea at hp ⊢
  rw [setIntegral_sdiff hs hIntT hst] at hp
  exact sub_pos.mp hp

private theorem triangle_area_strict {a b : Triangle} (hB : ∀ i, b.points i ∈ kleinDisk)
    (hab : a.closedInterior ⊆ b.closedInterior) (hba : ¬ b.closedInterior ⊆ a.closedInterior) :
    hyperbolicArea a.closedInterior < hyperbolicArea b.closedInterior := by
  apply hyperbolicArea_strict_mono a.isClosed_closedInterior.measurableSet
    b.isCompact_closedInterior (triangle_subset_disk b hB) hab
  by_contra h
  have hsub : interior b.closedInterior ⊆ a.closedInterior := by
    intro x hx
    by_contra! hx'
    have hmem : x ∈ interior b.closedInterior \ a.closedInterior := ⟨hx, hx'⟩
    have hsub' : interior b.closedInterior \ a.closedInterior ⊆ b.closedInterior \ a.closedInterior :=
      fun _ hy => ⟨interior_subset hy.1, hy.2⟩
    exact h ⟨x, interior_maximal hsub'
      (isOpen_interior.sdiff a.isClosed_closedInterior) hmem⟩
  apply hba
  rw [← triangle_closure_interior b, ← triangle_topological_interior b]
  exact closure_minimal hsub a.isClosed_closedInterior

private theorem axis_area_lt {M h k : ℝ} (hM : 0 < M) (hh : 0 < h) (hk : 0 < k)
    (hk₁ : k < 1) (hhk : h < k) :
    hyperbolicArea (axisTriangle M h hM hh).closedInterior <
      hyperbolicArea (axisTriangle M k hM hk).closedInterior := by
  let A := axisTriangle M h hM hh
  let B := axisTriangle M k hM hk
  have hBconv : Convex ℝ B.closedInterior := by
    rw [← B.convexHull_eq_closedInterior]
    exact convex_convexHull _ _
  have h₀ : fermi 0 0 ∈ B.closedInterior := by
    have hm := diskMidpoint_fermi (-M) M 0 (by norm_num)
    rw [neg_zero, neg_add_cancel, zero_div] at hm
    rw [← hm]
    exact hBconv.segment_subset (B.point_mem_closedInterior 0) (B.point_mem_closedInterior 1)
      (openSegment_subset_segment ℝ _ _
        (diskMidpoint_openSegment (fermi_disk _ _ (by norm_num)) (fermi_disk _ _ (by norm_num))))
  have hSeg : fermi 0 h ∈ segment ℝ (fermi 0 0) (fermi 0 k) := by
    rw [segment_eq_image_lineMap]
    refine ⟨h / k, ⟨(div_pos hh hk).le, (div_lt_one hk).mpr hhk |>.le⟩, ?_⟩
    apply vector_coord <;> simp [AffineMap.lineMap_apply_module', fermi, hk.ne']
  have hsub : A.closedInterior ⊆ B.closedInterior := by
    change (triangle _ _ _ _).closedInterior ⊆ _
    rw [triangle_closed]
    apply convexHull_min _ hBconv
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact B.point_mem_closedInterior 0
    · exact B.point_mem_closedInterior 1
    · exact hBconv.segment_subset h₀ (B.point_mem_closedInterior 2) hSeg
  have hno : ¬ B.closedInterior ⊆ A.closedInterior := by
    intro hbad
    let f := orientAffine (fermi M 0) (fermi (-M) 0)
    let g : Plane →ᵃ[ℝ] ℝ := f + AffineMap.const ℝ Plane (-f (fermi 0 h))
    have hf (x : Plane) : g x =
        ((fermi (-M) 0) 0 - (fermi M 0) 0) * (x 1 - h) := by
      change orient (fermi M 0) (fermi (-M) 0) x - orient (fermi M 0) (fermi (-M) 0) (fermi 0 h) = _
      rw [orient_axis, orient_axis]
      change _ - _ * (h / Real.cosh 0) = _
      rw [Real.cosh_zero, div_one]
      ring
    have hd : (fermi (-M) 0) 0 - (fermi M 0) 0 < 0 :=
      sub_neg.mpr (fermi_x_mono (show -M < M by linarith))
    have hnon : ∀ i, 0 ≤ g (A.points i) := by
      intro i
      rw [hf]
      apply mul_nonneg_of_nonpos_of_nonpos hd.le
      fin_cases i
      · change 0 / Real.cosh (-M) - h ≤ 0
        simp [hh.le]
      · change 0 / Real.cosh M - h ≤ 0
        simp [hh.le]
      · change h / Real.cosh 0 - h ≤ 0
        simp
    have hcontr := affine_nonneg_on_triangle g A hnon (hbad (B.point_mem_closedInterior 2))
    rw [hf] at hcontr
    have hdiff : 0 < (B.points 2) 1 - h := by
      change 0 < k / Real.cosh 0 - h
      simpa using sub_pos.mpr hhk
    exact (mul_neg_of_neg_of_pos hd hdiff).not_ge hcontr
  exact triangle_area_strict (axisTriangle_disk hM hk hk₁) hsub hno

private theorem axisTriangle_base {M h : ℝ} (hM : 0 < M) (hh : 0 < h) :
    hyperbolicDistance ((axisTriangle M h hM hh).points 0) ((axisTriangle M h hM hh).points 1) =
      2 * M := by
  change hyperbolicDistance (fermi (-M) 0) (fermi M 0) = _
  have hz : (0 : ℝ) ^ 2 < 1 := by norm_num
  rw [fermi_distance _ _ _ _ hz hz, show -M - M = -(2 * M) by ring, Real.cosh_neg]
  simp only [zero_mul, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Real.sqrt_one, mul_one, div_one]
  exact Real.arcosh_cosh (by positivity)

private theorem axis_area_inj {M h k : ℝ} (hM : 0 < M) (hh : 0 < h) (hk : 0 < k)
    (h₁ : h < 1) (k₁ : k < 1)
    (he : hyperbolicArea (axisTriangle M h hM hh).closedInterior =
      hyperbolicArea (axisTriangle M k hM hk).closedInterior) : h = k := by
  rcases lt_trichotomy h k with hlt | rfl | hgt
  · exact ((axis_area_lt hM hh hk k₁ hlt).ne he).elim
  · rfl
  · exact ((axis_area_lt hM hk hh h₁ hgt).ne he.symm).elim

private theorem isosceles_eq_area_eq_base {A B : Triangle}
    (hA : ∀ i, A.points i ∈ kleinDisk) (hB : ∀ i, B.points i ∈ kleinDisk)
    (ha : hyperbolicDistance (A.points 0) (A.points 2) = hyperbolicDistance (A.points 1) (A.points 2))
    (hb : hyperbolicDistance (B.points 0) (B.points 2) = hyperbolicDistance (B.points 1) (B.points 2))
    (hbase : hyperbolicDistance (A.points 0) (A.points 1) = hyperbolicDistance (B.points 0) (B.points 1))
    (harea : hyperbolicArea A.closedInterior = hyperbolicArea B.closedInterior) :
    TrianglesCongruent A B := by
  obtain ⟨M, h, hM, hh, h₁, hAn⟩ := isosceles_axis_normal A hA ha
  obtain ⟨N, k, hN, hk, k₁, hBn⟩ := isosceles_axis_normal B hB hb
  have hMN : M = N := by
    rw [hAn 0 1, hBn 0 1, axisTriangle_base, axisTriangle_base] at hbase
    linarith
  subst N
  have hAreaA := congruent_area hA (axisTriangle_disk hM hh h₁) ⟨Equiv.refl _, hAn⟩
  have hAreaB := congruent_area hB (axisTriangle_disk hN hk k₁) ⟨Equiv.refl _, hBn⟩
  have hhk := axis_area_inj hM hh hk h₁ k₁ (hAreaA.symm.trans (harea.trans hAreaB))
  subst k
  exact ⟨Equiv.refl _, fun i j => (hAn i j).trans (hBn i j).symm⟩

private theorem triangle_center (A : Triangle) (hA : ∀ i, A.points i ∈ kleinDisk) :
    ∃ B : Triangle, (∀ i, B.points i ∈ kleinDisk) ∧
      Equidecomposable A.closedInterior B.closedInterior ∧
      hyperbolicDistance (A.points 0) (A.points 1) = hyperbolicDistance (B.points 0) (B.points 1) ∧
      hyperbolicDistance (B.points 0) (B.points 2) = hyperbolicDistance (B.points 1) (B.points 2) := by
  obtain ⟨h, L, t, hh, hL, h₁, hn⟩ := fermi_normal A hA
  let B := fermiTriangle h L (L / 2) hh hL
  have hsq := fermi_height_sq hh h₁
  have hsq' : (-h) ^ 2 < 1 := by simpa using hsq
  have hAB := equidecomposable_trans
    (congruent_equidecomposable hA (fermiTriangle_disk hh h₁ hL) ⟨Equiv.refl _, hn⟩)
    (fermiTriangle_shift hh h₁ hL (t := t) (u := L / 2))
  refine ⟨B, fermiTriangle_disk hh h₁ hL, hAB, hn 0 1, ?_⟩
  change hyperbolicDistance (fermi 0 (-h)) (fermi (L / 2) h) =
    hyperbolicDistance (fermi L (-h)) (fermi (L / 2) h)
  rw [fermi_distance _ _ _ _ hsq' hsq, fermi_distance _ _ _ _ hsq' hsq,
    zero_sub, Real.cosh_neg, show L - L / 2 = L / 2 by ring]

private theorem triangle_eq_area_eq_base {A B : Triangle}
    (hA : ∀ i, A.points i ∈ kleinDisk) (hB : ∀ i, B.points i ∈ kleinDisk)
    (hbase : hyperbolicDistance (A.points 0) (A.points 1) = hyperbolicDistance (B.points 0) (B.points 1))
    (harea : hyperbolicArea A.closedInterior = hyperbolicArea B.closedInterior) :
    Equidecomposable A.closedInterior B.closedInterior := by
  obtain ⟨U, hU, hAU, hbaseA, hIsoA⟩ := triangle_center A hA
  obtain ⟨V, hV, hBV, hbaseB, hIsoB⟩ := triangle_center B hB
  have he := isosceles_eq_area_eq_base hU hV hIsoA hIsoB
    (hbaseA.symm.trans (hbase.trans hbaseB))
    ((equidecomposable_area hAU).symm.trans (harea.trans (equidecomposable_area hBV)))
  exact equidecomposable_trans hAU
    (equidecomposable_trans (congruent_equidecomposable hU hV he) (equidecomposable_symm hBV))

private theorem fermiTriangle_long_side {h L : ℝ} (hh : 0 < h) (h₁ : h < 1) (hL : 0 < L)
    {d : ℝ} (hd : (1 + h ^ 2) / (1 - h ^ 2) ≤ d) :
    ∃ t : ℝ, hyperbolicDistance ((fermiTriangle h L t hh hL).points 0)
      ((fermiTriangle h L t hh hL).points 2) = Real.arcosh d := by
  have hsq := fermi_height_sq hh h₁
  have hsq' : (-h) ^ 2 < 1 := by simpa using hsq
  have hpos := sub_pos.mpr hsq
  have hn := (div_le_iff₀ hpos).mp hd
  let t := Real.arcosh (d * (1 - h ^ 2) - h ^ 2)
  have ht : Real.cosh t = d * (1 - h ^ 2) - h ^ 2 := Real.cosh_arcosh (by linarith)
  refine ⟨t, ?_⟩
  change hyperbolicDistance (fermi 0 (-h)) (fermi t h) = _
  rw [fermi_distance _ _ _ _ hsq' hsq, zero_sub, Real.cosh_neg, ht, neg_sq, ← pow_two,
    Real.sq_sqrt hpos.le]
  congr 1
  apply (div_eq_iff hpos.ne').mpr
  ring

private theorem triangle_eq_area {A B : Triangle}
    (hA : ∀ i, A.points i ∈ kleinDisk) (hB : ∀ i, B.points i ∈ kleinDisk)
    (harea : hyperbolicArea A.closedInterior = hyperbolicArea B.closedInterior) :
    Equidecomposable A.closedInterior B.closedInterior := by
  obtain ⟨h, L, t, hh, hL, h₁, hAn⟩ := fermi_normal A hA
  obtain ⟨k, M, u, hk, hM, k₁, hBn⟩ := fermi_normal B hB
  let d₁ := (1 + h ^ 2) / (1 - h ^ 2)
  let d₂ := (1 + k ^ 2) / (1 - k ^ 2)
  obtain ⟨t', ht'⟩ := fermiTriangle_long_side hh h₁ hL (le_max_left d₁ d₂)
  obtain ⟨u', hu'⟩ := fermiTriangle_long_side hk k₁ hM (le_max_right d₁ d₂)
  let σ := Equiv.swap (1 : Fin 3) 2
  let A' := (fermiTriangle h L t' hh hL).reindex σ
  let B' := (fermiTriangle k M u' hk hM).reindex σ
  have hA' : ∀ i, A'.points i ∈ kleinDisk := fun i => fermiTriangle_disk hh h₁ hL (σ.symm i)
  have hB' : ∀ i, B'.points i ∈ kleinDisk := fun i => fermiTriangle_disk hk k₁ hM (σ.symm i)
  have hAeq : Equidecomposable A.closedInterior A'.closedInterior := by
    rw [show A'.closedInterior = (fermiTriangle h L t' hh hL).closedInterior from
      Affine.Simplex.closedInterior_reindex _ _]
    exact equidecomposable_trans
      (congruent_equidecomposable hA (fermiTriangle_disk hh h₁ hL) ⟨Equiv.refl _, hAn⟩)
      (fermiTriangle_shift hh h₁ hL (t := t) (u := t'))
  have hBeq : Equidecomposable B.closedInterior B'.closedInterior := by
    rw [show B'.closedInterior = (fermiTriangle k M u' hk hM).closedInterior from
      Affine.Simplex.closedInterior_reindex _ _]
    exact equidecomposable_trans
      (congruent_equidecomposable hB (fermiTriangle_disk hk k₁ hM) ⟨Equiv.refl _, hBn⟩)
      (fermiTriangle_shift hk k₁ hM (t := u) (u := u'))
  have hbase : hyperbolicDistance (A'.points 0) (A'.points 1) =
      hyperbolicDistance (B'.points 0) (B'.points 1) := by
    exact ht'.trans hu'.symm
  have he := triangle_eq_area_eq_base hA' hB' hbase
    ((equidecomposable_area hAeq).symm.trans (harea.trans (equidecomposable_area hBeq)))
  exact equidecomposable_trans hAeq (equidecomposable_trans he (equidecomposable_symm hBeq))

private theorem equidecomposable_union {s₁ s₂ t₁ t₂ : Set Plane}
    (hS : Disjoint (interior s₁) (interior s₂)) (hT : Disjoint (interior t₁) (interior t₂))
    (h₁ : Equidecomposable s₁ t₁) (h₂ : Equidecomposable s₂ t₂) :
    Equidecomposable (s₁ ∪ s₂) (t₁ ∪ t₂) := by
  obtain ⟨n, a, b, ha, hb, hab⟩ := h₁
  obtain ⟨m, c, d, hc, hd, hcd⟩ := h₂
  let S := (Mesh.ofDissection ha).join (Mesh.ofDissection hc) hS
  let T := (Mesh.ofDissection hb).join (Mesh.ofDissection hd) hT
  refine S.equidecomposable T ((Equiv.refl (Fin n)).sumCongr (Equiv.refl (Fin m))) ?_
  rintro (i | j)
  · exact hab i
  · exact hcd j

private def trianglesRegion (l : List Triangle) : Set Plane :=
  ⋃ t ∈ l, t.closedInterior

private noncomputable def trianglesArea (l : List Triangle) : ℝ :=
  (l.map fun t => hyperbolicArea t.closedInterior).sum

private def Tiles (l : List Triangle) : Prop :=
  (∀ t ∈ l, ∀ i, t.points i ∈ kleinDisk) ∧
    l.Pairwise (fun a b => Disjoint a.interior b.interior)

private theorem trianglesRegion_cons (a : Triangle) (l : List Triangle) :
    trianglesRegion (a :: l) = a.closedInterior ∪ trianglesRegion l := by
  ext x
  simp only [trianglesRegion, mem_iUnion, List.mem_cons, mem_union]
  constructor
  · rintro ⟨t, rfl | ht, hx⟩
    · exact Or.inl hx
    · exact Or.inr ⟨t, ht, hx⟩
  · rintro (hx | ⟨t, ht, hx⟩)
    · exact ⟨a, Or.inl rfl, hx⟩
    · exact ⟨t, Or.inr ht, hx⟩

private theorem tiles_cons {a : Triangle} {l : List Triangle} :
    Tiles (a :: l) ↔ (∀ i, a.points i ∈ kleinDisk) ∧ Tiles l ∧
      ∀ b ∈ l, Disjoint a.interior b.interior := by
  simp only [Tiles, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
  tauto

private theorem triangle_disjoint_region {a : Triangle} {l : List Triangle}
    (h : ∀ b ∈ l, Disjoint a.interior b.interior) :
    Disjoint (interior a.closedInterior) (interior (trianglesRegion l)) := by
  rw [triangle_topological_interior]
  refine (Set.disjoint_left.mpr ?_ : Disjoint a.interior (trianglesRegion l)).mono_right interior_subset
  intro x ha hx
  simp only [trianglesRegion, mem_iUnion] at hx
  obtain ⟨b, hb, hxb⟩ := hx
  exact Set.disjoint_left.mp (triangle_disjoint_closed (h b hb)) ha hxb

private theorem trianglesArea_nil : trianglesArea [] = 0 := rfl

private theorem trianglesArea_cons (a : Triangle) (l : List Triangle) :
    trianglesArea (a :: l) = hyperbolicArea a.closedInterior + trianglesArea l := rfl

private theorem trianglesArea_nonneg {l : List Triangle} (h : Tiles l) : 0 ≤ trianglesArea l := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact (triangle_area_pos a (h.1 a ha)).le

private theorem trianglesArea_pos {a : Triangle} {l : List Triangle} (h : Tiles (a :: l)) :
    0 < trianglesArea (a :: l) := by
  obtain ⟨ha, hl, _⟩ := tiles_cons.mp h
  rw [trianglesArea_cons]
  exact add_pos_of_pos_of_nonneg (triangle_area_pos a ha) (trianglesArea_nonneg hl)

private theorem equidecomposable_empty : Equidecomposable (∅ : Set Plane) ∅ := by
  refine ⟨0, Fin.elim0, Fin.elim0, ?_, ?_, fun i => Fin.elim0 i⟩ <;> simp [IsDissection]

private theorem list_match_step {a b : Triangle} {l r : List Triangle}
    (hA : Tiles (a :: l)) (hB : Tiles (b :: r))
    (he : trianglesArea (a :: l) = trianglesArea (b :: r))
    (hle : hyperbolicArea a.closedInterior ≤ hyperbolicArea b.closedInterior)
    (hrec : ∀ l' r' : List Triangle, l'.length + r'.length < (a :: l).length + (b :: r).length →
      Tiles l' → Tiles r' → trianglesArea l' = trianglesArea r' →
      Equidecomposable (trianglesRegion l') (trianglesRegion r')) :
    Equidecomposable (trianglesRegion (a :: l)) (trianglesRegion (b :: r)) := by
  obtain ⟨ha, hl, hal⟩ := tiles_cons.mp hA
  obtain ⟨hb, hr, hbr⟩ := tiles_cons.mp hB
  have haSep := triangle_disjoint_region hal
  rw [trianglesArea_cons, trianglesArea_cons] at he
  rw [trianglesRegion_cons, trianglesRegion_cons]
  rcases lt_or_eq_of_le hle with hlt | heq
  · obtain ⟨c, d, hd, hc, hdA⟩ :=
      triangle_split_area b hb (triangle_area_pos a ha) hlt
    have hcover := split_pair_cover hd
    have hcB : c.closedInterior ⊆ b.closedInterior := fun _ hx => hcover.ge (Or.inl hx)
    have hdB : d.closedInterior ⊆ b.closedInterior := fun _ hx => hcover.ge (Or.inr hx)
    have hcD : ∀ i, c.points i ∈ kleinDisk := hd.1 0
    have hdD : ∀ i, d.points i ∈ kleinDisk := hd.1 1
    have hDr : ∀ t ∈ r, Disjoint d.interior t.interior := fun t ht =>
      (hbr t ht).mono_left (triangle_interior_mono hdB)
    have hgood : Tiles (d :: r) := tiles_cons.mpr ⟨hdD, hr, hDr⟩
    have hsep : ∀ t ∈ d :: r, Disjoint c.interior t.interior := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · simpa only [triangle_topological_interior] using split_pair_disjoint hd
      · exact (hbr t ht).mono_left (triangle_interior_mono hcB)
    have hrec' := hrec l (d :: r) (by simp) hl hgood (by rw [trianglesArea_cons, hdA]; linarith)
    rw [hcover, union_assoc, ← trianglesRegion_cons d r]
    exact equidecomposable_union haSep (triangle_disjoint_region hsep)
      (triangle_eq_area ha hcD hc.symm) hrec'
  · have hrEq := hrec l r (by simp; omega) hl hr (by linarith)
    exact equidecomposable_union haSep (triangle_disjoint_region hbr)
      (triangle_eq_area ha hb heq) hrEq

private theorem list_match_bounded (n : ℕ) (l r : List Triangle) (hn : l.length + r.length ≤ n)
    (hl : Tiles l) (hr : Tiles r) (he : trianglesArea l = trianglesArea r) :
    Equidecomposable (trianglesRegion l) (trianglesRegion r) := by
  induction n generalizing l r with
  | zero =>
    have hl' : l = [] := List.length_eq_zero_iff.mp (by omega)
    have hr' : r = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    subst r
    simpa [trianglesRegion] using equidecomposable_empty
  | succ n ih =>
    cases l with
    | nil =>
      cases r with
      | nil => simpa [trianglesRegion] using equidecomposable_empty
      | cons b r => exact ((trianglesArea_pos hr).ne' (he.symm.trans trianglesArea_nil)).elim
    | cons a l =>
      cases r with
      | nil => exact ((trianglesArea_pos hl).ne' (he.trans trianglesArea_nil)).elim
      | cons b r =>
        rcases le_total (hyperbolicArea a.closedInterior) (hyperbolicArea b.closedInterior) with hle | hle
        · exact list_match_step hl hr he hle fun l' r' hlt => ih l' r' (by omega)
        · exact equidecomposable_symm
            (list_match_step hr hl he.symm hle fun r' l' hlt => ih r' l' (by omega))

private theorem Mesh.to_tiles {s : Set Plane} (M : Mesh s) :
    ∃ l : List Triangle, Tiles l ∧ s = trianglesRegion l ∧ hyperbolicArea s = trianglesArea l := by
  classical
  letI : Finite M.Index := M.finite
  letI := Fintype.ofFinite M.Index
  let e := (Fintype.equivFin M.Index).symm
  let t := M.piece ∘ e
  have hD : IsDissection s t := ⟨fun i => M.disk (e i),
    M.cover.trans (e.surjective.iUnion_comp (fun i => (M.piece i).closedInterior)).symm,
      fun _ _ h => M.disjoint (e.injective.ne h)⟩
  refine ⟨List.ofFn t, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hD.1 i
  · rw [List.pairwise_ofFn]
    exact fun i j hij => hD.2.2 hij.ne
  · refine hD.2.1.trans ?_
    ext x
    simp only [trianglesRegion, mem_iUnion, List.mem_ofFn]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨t i, ⟨i, rfl⟩, hi⟩
    · rintro ⟨a, ⟨i, rfl⟩, hi⟩
      exact ⟨i, hi⟩
  · rw [area_dissection hD, trianglesArea, List.map_ofFn, List.sum_ofFn]
    rfl

private theorem equidecomposable_mesh_of_area {s t : Set Plane} (M : Mesh s) (N : Mesh t)
    (he : hyperbolicArea s = hyperbolicArea t) : Equidecomposable s t := by
  obtain ⟨l, hl, hLs, hLa⟩ := M.to_tiles
  obtain ⟨r, hr, hRt, hRa⟩ := N.to_tiles
  rw [hLs, hRt]
  exact list_match_bounded _ l r le_rfl hl hr (hLa.symm.trans (he.trans hRa))

open Filter Topology

private noncomputable def planeComplex : Plane ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := !₂[z.re, z.im]
  left_inv x := vector_coord rfl rfl
  right_inv z := Complex.ext rfl rfl
  map_add' x y := Complex.ext rfl rfl
  map_smul' r x := by
    apply Complex.ext <;> simp [PiLp.smul_apply, Complex.real_smul, smul_eq_mul,
      Complex.mul_re, Complex.mul_im]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← Complex.normSq_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change x 0 * x 0 + x 1 * x 1 = x 0 ^ 2 + x 1 ^ 2
    ring

private noncomputable def edgeRatio (a b z : ℂ) : ℂ := (b - z) / (a - z)

private theorem edgeRatio_on_segment {a b z : ℂ} {r s : ℝ}
    (hs : 0 < s) (hrs : r + s = 1) (hz : r • a + s • b = z) (hza : z ≠ a) :
    edgeRatio a b z = ((-r / s : ℝ) : ℂ) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hrs' : (r : ℂ) + (s : ℂ) = 1 := by exact_mod_cast hrs
  have hz' : (r : ℂ) * a + (s : ℂ) * b = z := by simpa only [Complex.real_smul] using hz
  apply (div_eq_iff (sub_ne_zero.mpr hza.symm)).mpr
  push_cast
  field_simp
  linear_combination hz' - z * hrs'

private theorem edgeRatio_slit {a b z : ℂ} (hza : z ≠ a) :
    edgeRatio a b z ∈ Complex.slitPlane ↔ z ∉ segment ℝ a b := by
  constructor
  · intro hq hz
    obtain ⟨r, s, hr, hs, hrs, he⟩ := hz
    have hs' : 0 < s := by
      by_contra! h
      have hs₀ : s = 0 := le_antisymm h hs
      have hr₁ : r = 1 := by linarith
      subst s
      subst r
      exact hza (by simpa using he.symm)
    rw [edgeRatio_on_segment hs' hrs he hza, Complex.mem_slitPlane_iff,
      Complex.ofReal_re, Complex.ofReal_im] at hq
    exact hq.elim (fun h => (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hs).not_gt h)
      (fun h => h rfl)
  · intro hz
    by_contra! hq
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hq
    let q := (edgeRatio a b z).re
    have h₁ : 0 < 1 - q := by dsimp [q]; linarith [hq.1]
    have hc : (q : ℂ) = edgeRatio a b z := Complex.ext rfl hq.2.symm
    have he : b - z = (q : ℂ) * (a - z) :=
      (div_eq_iff (sub_ne_zero.mpr hza.symm)).mp hc.symm
    refine hz ⟨-q / (1 - q), 1 / (1 - q), div_nonneg (neg_nonneg.mpr hq.1) h₁.le,
      (one_div_pos.mpr h₁).le, ?_, ?_⟩
    · rw [← add_div, show -q + 1 = 1 - q by ring, div_self h₁.ne']
    · rw [Complex.real_smul, Complex.real_smul]
      push_cast
      have hn : 1 - (q : ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
      field_simp
      linear_combination he

private def loopBoundary {n : ℕ} (v : Fin n → ℂ) : Set ℂ :=
  ⋃ i, segment ℝ (v i) (v (finRotate n i))

private noncomputable def loopWinding {n : ℕ} (v : Fin n → ℂ) (z : ℂ) : ℝ :=
  ∑ i, Complex.arg (edgeRatio (v i) (v (finRotate n i)) z)

private theorem notMem_loopBoundary_vertex {n : ℕ} {v : Fin n → ℂ} {z : ℂ}
    (hz : z ∉ loopBoundary v) (i : Fin n) : z ≠ v i := by
  rintro rfl
  exact hz (mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩)

private theorem edgeArg_continuousAt {a b z : ℂ} (hz : z ∉ segment ℝ a b) :
    ContinuousAt (fun y => Complex.arg (edgeRatio a b y)) z := by
  have hza : z ≠ a := fun e => hz (e.symm ▸ left_mem_segment ℝ a b)
  apply (Complex.continuousAt_arg ((edgeRatio_slit hza).mpr hz)).comp
  unfold edgeRatio
  exact (continuousAt_const.sub continuousAt_id).div
    (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hza.symm)

private theorem loopWinding_continuousOn {n : ℕ} (v : Fin n → ℂ) :
    ContinuousOn (loopWinding v) (loopBoundary v)ᶜ := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  apply tendsto_finsetSum
  intro i _
  exact edgeArg_continuousAt fun hi => hz (mem_iUnion.mpr ⟨i, hi⟩)

private theorem loopWinding_zmultiple {n : ℕ} {v : Fin n → ℂ} {z : ℂ}
    (hz : z ∉ loopBoundary v) : loopWinding v z ∈ AddSubgroup.zmultiples (2 * Real.pi) := by
  apply AddSubgroup.mem_zmultiples_iff.mpr
  apply Real.Angle.coe_eq_zero_iff.mp
  change Real.Angle.coeHom (∑ i, Complex.arg (edgeRatio (v i) (v (finRotate n i)) z)) = 0
  rw [map_sum]
  change (∑ i, (Complex.arg (edgeRatio (v i) (v (finRotate n i)) z) : Real.Angle)) = 0
  have harg (i : Fin n) :
      (Complex.arg (edgeRatio (v i) (v (finRotate n i)) z) : Real.Angle) =
        (Complex.arg (v (finRotate n i) - z) : Real.Angle) - Complex.arg (v i - z) :=
    Complex.arg_div_coe_angle
      (sub_ne_zero.mpr (notMem_loopBoundary_vertex hz (finRotate n i)).symm)
      (sub_ne_zero.mpr (notMem_loopBoundary_vertex hz i).symm)
  simp_rw [harg]
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr ((finRotate n).sum_comp Finset.univ (fun i => (Complex.arg (v i - z) : Real.Angle)) (by simp))

private theorem winding_same_of_preconnected {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsPreconnected s) {f : X → ℝ} (hf : ContinuousOn f s)
    (hZ : ∀ x ∈ s, f x ∈ AddSubgroup.zmultiples (2 * Real.pi))
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  letI : PreconnectedSpace s := Subtype.preconnectedSpace hs
  let g (z : s) : AddSubgroup.zmultiples (2 * Real.pi) := ⟨f z, hZ z z.property⟩
  have hg : Continuous g := hf.restrict.subtype_mk _
  have hs' := (isPreconnected_range hg).subsingleton
  exact congrArg Subtype.val (hs' (mem_range_self ⟨x, hx⟩) (mem_range_self ⟨y, hy⟩))

private theorem loopWinding_component {n : ℕ} (v : Fin n → ℂ) {x y : ℂ}
    (hx : x ∉ loopBoundary v) (hy : y ∈ connectedComponentIn (loopBoundary v)ᶜ x) :
    loopWinding v x = loopWinding v y := by
  have hsub := connectedComponentIn_subset (loopBoundary v)ᶜ x
  exact winding_same_of_preconnected isPreconnected_connectedComponentIn
    ((loopWinding_continuousOn v).mono hsub) (fun z hz => loopWinding_zmultiple (hsub hz))
    (mem_connectedComponentIn hx) hy

private theorem scaled_loop_avoids {n : ℕ} (v : Fin n → ℂ) {R : ℝ}
    (hv : ∀ i, ‖v i‖ ≤ R) {z : ℂ} (hz : R < ‖z‖) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    z ∉ loopBoundary (fun i => t • v i) := by
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  have hnorm (j : Fin n) : t • v j ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hv j)
  have hz' := (convex_closedBall (0 : ℂ) R).segment_subset (hnorm i) (hnorm (finRotate n i)) hi
  rw [Metric.mem_closedBall, dist_zero_right] at hz'
  exact hz.not_ge hz'

private theorem loopWinding_exterior {n : ℕ} (v : Fin n → ℂ) {R : ℝ}
    (hR : 0 ≤ R) (hv : ∀ i, ‖v i‖ ≤ R) {z : ℂ} (hz : R < ‖z‖) :
    loopWinding v z = 0 := by
  let f (t : ℝ) := loopWinding (fun i => t • v i) z
  have hc : ContinuousOn f (Icc (0 : ℝ) 1) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply tendsto_finsetSum
    intro i _
    have ha := scaled_loop_avoids v hv hz ht
    have hn := notMem_loopBoundary_vertex ha i
    have hseg : z ∉ segment ℝ (t • v i) (t • v (finRotate n i)) :=
      fun h => ha (mem_iUnion.mpr ⟨i, h⟩)
    change ContinuousAt (fun b : ℝ => Complex.arg (edgeRatio (b • v i) (b • v (finRotate n i)) z)) t
    apply (Complex.continuousAt_arg ((edgeRatio_slit hn).mpr hseg)).comp (f := fun b : ℝ =>
      edgeRatio (b • v i) (b • v (finRotate n i)) z)
    unfold edgeRatio
    exact ((continuous_id.smul continuous_const).continuousAt.sub continuousAt_const).div
      ((continuous_id.smul continuous_const).continuousAt.sub continuousAt_const) (sub_ne_zero.mpr hn.symm)
  have he := winding_same_of_preconnected (convex_Icc (0 : ℝ) 1).isPreconnected hc
    (fun t ht => loopWinding_zmultiple (scaled_loop_avoids v hv hz ht))
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
    (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  have hz₀ : z ≠ 0 := norm_pos_iff.mp (hR.trans_lt hz)
  simpa [f, loopWinding, edgeRatio, div_self (neg_ne_zero.mpr hz₀)] using he

private theorem loopWinding_nonzero_bounded {n : ℕ} {v : Fin n → ℂ} {z : ℂ}
    (hz : z ∉ loopBoundary v) (hw : loopWinding v z ≠ 0) :
    Bornology.IsBounded (connectedComponentIn (loopBoundary v)ᶜ z) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (finite_range v).isBounded
  have hV (i : Fin n) : ‖v i‖ ≤ max R 0 := (hR _ (mem_range_self i)).trans (le_max_left _ _)
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨max R 0, fun x hx => le_of_not_gt fun hgt => hw ?_⟩
  exact (loopWinding_component v hz hx).trans (loopWinding_exterior v (le_max_right _ _) hV hgt)

private def edgeTransverse (a b : ℂ) (s t : ℝ) : ℂ :=
  a + ((s : ℂ) + (t : ℂ) * Complex.I) * (b - a)

private theorem edgeTransverse_ratio {a b : ℂ} (hab : a ≠ b) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    edgeRatio a b (edgeTransverse a b s t) = 1 + (-(s : ℂ) - (t : ℂ) * Complex.I)⁻¹ := by
  let w : ℂ := (s : ℂ) + (t : ℂ) * Complex.I
  have hw : w ≠ 0 := by
    intro e
    have hr := congrArg Complex.re e
    simpa [w, hs.ne'] using hr
  have hb : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  change (b - (a + w * (b - a))) / (a - (a + w * (b - a))) = _
  rw [show b - (a + w * (b - a)) = (1 - w) * (b - a) by ring,
    show a - (a + w * (b - a)) = (-w) * (b - a) by ring,
    mul_div_mul_right _ _ hb, show 1 - w = -w + 1 by ring, add_div,
    div_self (neg_ne_zero.mpr hw), one_div]
  congr 2 <;> simp [w, sub_eq_add_neg, add_comm]

private theorem edgeTransverse_ratio_im {a b : ℂ} (hab : a ≠ b) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    (edgeRatio a b (edgeTransverse a b s t)).im =
      t / Complex.normSq (-(s : ℂ) - (t : ℂ) * Complex.I) := by
  rw [edgeTransverse_ratio hab hs, Complex.add_im, Complex.one_im, zero_add, Complex.inv_im]
  simp

private theorem edgeTransverse_ne_left {a b : ℂ} (hab : a ≠ b) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    edgeTransverse a b s t ≠ a := by
  intro he
  have hw : ((s : ℂ) + (t : ℂ) * Complex.I) * (b - a) = 0 := by
    change a + _ = a at he
    exact add_left_cancel (he.trans (add_zero a).symm)
  have h := (mul_eq_zero.mp hw).resolve_right (sub_ne_zero.mpr hab.symm)
  have hr := congrArg Complex.re h
  simpa [hs.ne'] using hr

private theorem edgeTransverse_avoid {a b : ℂ} (hab : a ≠ b) {s : ℝ} (hs : 0 < s)
    {t : ℝ} (ht : t ≠ 0) : edgeTransverse a b s t ∉ segment ℝ a b := by
  apply (edgeRatio_slit (edgeTransverse_ne_left hab hs t)).mp
  rw [Complex.mem_slitPlane_iff, edgeTransverse_ratio_im hab hs]
  apply Or.inr
  apply div_ne_zero ht
  rw [ne_eq, Complex.normSq_eq_zero]
  intro e
  have hr := congrArg Complex.re e
  simpa [hs.ne'] using hr

private theorem loopWinding_edge_closure {n : ℕ} {v : Fin n → ℂ} {i : Fin n} {z : ℂ}
    (hab : v i ≠ v (finRotate n i))
    (hz : z ∈ openSegment ℝ (v i) (v (finRotate n i)))
    (hother : ∀ j, j ≠ i → z ∉ segment ℝ (v j) (v (finRotate n j))) :
    z ∈ closure {x | x ∉ loopBoundary v ∧ loopWinding v x ≠ 0} := by
  classical
  let a := v i
  let b := v (finRotate n i)
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨s, hs, hsz⟩ := hz
  let path := edgeTransverse a b s
  have hp₀ : path 0 = z := by
    rw [← hsz, AffineMap.lineMap_apply_module', Complex.real_smul]
    simp [path, edgeTransverse, a, b, add_comm]
  have hp : Continuous path := by unfold path edgeTransverse; fun_prop
  have hpa : ∀ t, path t ≠ a := edgeTransverse_ne_left hab hs.1
  let q (t : ℝ) := edgeRatio a b (path t)
  have hq : Tendsto q (𝓝 0) (𝓝 (q 0)) :=
    ((continuousAt_const.sub hp.continuousAt).div
      (continuousAt_const.sub hp.continuousAt) (sub_ne_zero.mpr (hpa 0).symm)).tendsto
  have hqr : q 0 = ((1 - 1 / s : ℝ) : ℂ) := by
    change edgeRatio a b (edgeTransverse a b s 0) = _
    rw [edgeTransverse_ratio hab hs.1]
    simp [sub_eq_add_neg, one_div]
  have hneg : (q 0).re < 0 := by
    rw [hqr, Complex.ofReal_re, sub_neg]
    exact (lt_div_iff₀ hs.1).mpr (by simpa using hs.2)
  have him₀ : (q 0).im = 0 := by simp [hqr]
  have him (t : ℝ) : (q t).im = t / Complex.normSq (-(s : ℂ) - (t : ℂ) * Complex.I) :=
    edgeTransverse_ratio_im hab hs.1 t
  have hposD (t : ℝ) : 0 < Complex.normSq (-(s : ℂ) - (t : ℂ) * Complex.I) := by
    apply Complex.normSq_pos.mpr
    intro h
    have hr := congrArg Complex.re h
    simpa [hs.1.ne'] using hr
  have hplus : Tendsto (fun t => Complex.arg (q t)) (𝓝[>] 0) (𝓝 Real.pi) := by
    apply (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hneg him₀).comp
    refine tendsto_nhdsWithin_iff.mpr ⟨hq.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (show 0 ≤ (q t).im from him t ▸ (div_pos ht (hposD t)).le)
  have hminus : Tendsto (fun t => Complex.arg (q t)) (𝓝[<] 0) (𝓝 (-Real.pi)) := by
    apply (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hneg him₀).comp
    refine tendsto_nhdsWithin_iff.mpr ⟨hq.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    exact (show (q t).im < 0 from him t ▸ div_neg_of_neg_of_pos ht (hposD t))
  let rest (x : ℂ) := ∑ j ∈ Finset.univ.erase i,
    Complex.arg (edgeRatio (v j) (v (finRotate n j)) x)
  have hrest : ContinuousAt rest z := by
    apply tendsto_finsetSum
    intro j hj
    exact edgeArg_continuousAt (hother j (Finset.ne_of_mem_erase hj))
  have hsummation (t : ℝ) : loopWinding v (path t) = Complex.arg (q t) + rest (path t) := by
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  by_contra hz'
  have havoid : ∀ᶠ x in 𝓝 z, x ∉ {x | x ∉ loopBoundary v ∧ loopWinding v x ≠ 0} :=
    isOpen_compl_iff.mpr isClosed_closure |>.eventually_mem hz' |>.mono
      fun _ hx hy => hx (subset_closure hy)
  have hother' : ∀ᶠ x in 𝓝 z, ∀ j, j ≠ i → x ∉ segment ℝ (v j) (v (finRotate n j)) := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hj : j = i
    · exact Filter.Eventually.of_forall fun _ h => (h hj).elim
    · exact ((show IsClosed (segment ℝ (v j) (v (finRotate n j))) by
          rw [← closure_openSegment]; exact isClosed_closure).isOpen_compl.eventually_mem
        (hother j hj)).mono fun _ h _ => h
  have hpz : Tendsto path (𝓝 0) (𝓝 z) := hp₀ ▸ hp.continuousAt.tendsto
  have hfinish (F : Filter ℝ) [F.NeBot] (hF : F ≤ 𝓝 0) (hzero : ∀ᶠ t in F, t ≠ 0)
      {L : ℝ} (hL : Tendsto (fun t => Complex.arg (q t)) F (𝓝 L)) :
      L + rest z = 0 := by
    have hpF := hpz.mono_left hF
    have hsum : Tendsto (fun t => loopWinding v (path t)) F (𝓝 (L + rest z)) :=
      (hL.add (hrest.tendsto.comp hpF)).congr (fun t => (hsummation t).symm)
    have hzF : ∀ᶠ t in F, loopWinding v (path t) = 0 := by
      filter_upwards [hpF.eventually havoid, hpF.eventually hother', hzero] with t ht ho hne
      by_contra he
      apply ht
      refine ⟨fun hh => ?_, he⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp hh
      by_cases e : j = i
      · subst j
        exact edgeTransverse_avoid hab hs.1 hne hj
      · exact ho j e hj
    exact tendsto_nhds_unique hsum (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hzF))
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hn : ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 := self_mem_nhdsWithin
  have hL := hfinish (𝓝[>] 0) nhdsWithin_le_nhds (hpos.mono fun _ ht => ht.ne') hplus
  have hR := hfinish (𝓝[<] 0) nhdsWithin_le_nhds (hn.mono fun _ ht => ht.ne) hminus
  linarith [Real.pi_pos]


private theorem polygon_edge_eq_segment {n : ℕ} (p : Polygon Plane n) (i : Fin n) :
    p.edgeSet ℝ i = segment ℝ (p i) (p (finRotate n i)) :=
  affineSegment_eq_segment _ _ _

private theorem polygon_edge_ne {n : ℕ} {p : Polygon Plane n} (hp : IsSimplePolygon p)
    (i : Fin n) : p i ≠ p (finRotate n i) := by
  apply hp.2.2.1.ne
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    intro he
    have hn := hp.1
    have hv := congrArg Fin.val he
    change i.val = (finRotate (n + 1) i).val at hv
    rw [coe_finRotate] at hv
    by_cases hi : i = Fin.last n
    · rw [if_pos hi, hi, Fin.val_last] at hv
      omega
    · rw [if_neg hi] at hv
      omega

private theorem polygon_open_edge_avoid {n : ℕ} {p : Polygon Plane n} (hp : IsSimplePolygon p)
    {i j : Fin n} (hij : i ≠ j) {x : Plane}
    (hx : x ∈ openSegment ℝ (p i) (p (finRotate n i))) : x ∉ p.edgeSet ℝ j := by
  intro hj
  have hi : x ∈ p.edgeSet ℝ i := polygon_edge_eq_segment p i ▸ openSegment_subset_segment ℝ _ _ hx
  have hm : x ∈ p.edgeSet ℝ i ∩ p.edgeSet ℝ j := ⟨hi, hj⟩
  rw [hp.2.2.2 i j hij] at hm
  rcases (show x = p i ∨ x = p (finRotate n i) from by simpa using hm.1) with rfl | rfl
  · exact polygon_edge_ne hp i (left_mem_openSegment_iff.mp hx)
  · exact polygon_edge_ne hp i (right_mem_openSegment_iff.mp hx)

private theorem polygon_boundary_closed {n : ℕ} (p : Polygon Plane n) :
    IsClosed (p.boundary ℝ) :=
  isClosed_iUnion_of_finite fun i => by
    rw [polygon_edge_eq_segment]
    rw [← closure_openSegment]
    exact isClosed_closure

private theorem planeComplex_loopBoundary {n : ℕ} (p : Polygon Plane n) :
    planeComplex '' p.boundary ℝ = loopBoundary (fun i => planeComplex (p i)) := by
  rw [Polygon.boundary, image_iUnion]
  unfold loopBoundary
  congr 1
  funext i
  rw [polygon_edge_eq_segment]
  exact image_segment ℝ planeComplex.toLinearEquiv.toLinearMap.toAffineMap _ _

private theorem polygon_boundary_closure_bounded {n : ℕ} {p : Polygon Plane n}
    (hp : IsSimplePolygon p) :
    p.boundary ℝ ⊆ closure {x | x ∉ p.boundary ℝ ∧
      Bornology.IsBounded (connectedComponentIn (p.boundary ℝ)ᶜ x)} := by
  let e := planeComplex.toHomeomorph
  let v (i : Fin n) := planeComplex (p i)
  let B := {x | x ∉ p.boundary ℝ ∧ Bornology.IsBounded (connectedComponentIn (p.boundary ℝ)ᶜ x)}
  let W := {z | z ∉ loopBoundary v ∧ loopWinding v z ≠ 0}
  have hboundary : e '' p.boundary ℝ = loopBoundary v := planeComplex_loopBoundary p
  have hcompl : e '' (p.boundary ℝ)ᶜ = (loopBoundary v)ᶜ := by
    rw [← hboundary]
    exact e.toEquiv.image_compl _
  have hw : W ⊆ e '' B := by
    rintro z ⟨hz, hw⟩
    obtain ⟨x, hx, rfl⟩ := e.surjective z
    have hxb : x ∉ p.boundary ℝ := fun h => hz (hboundary ▸ mem_image_of_mem e h)
    have hC := e.image_connectedComponentIn (show x ∈ (p.boundary ℝ)ᶜ from hxb)
    rw [hcompl] at hC
    have hb := loopWinding_nonzero_bounded hz hw
    rw [← hC] at hb
    refine ⟨x, ⟨hxb, ?_⟩, rfl⟩
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
    exact isBounded_iff_forall_norm_le.mpr ⟨R, fun y hy => by
      simpa only [show ∀ a, ‖e a‖ = ‖a‖ from planeComplex.norm_map] using hR _ (mem_image_of_mem e hy)⟩
  suffices hopen : ∀ i : Fin n,
      openSegment ℝ (v i) (v (finRotate n i)) ⊆ closure W by
    intro x hx
    have hx' := mem_image_of_mem e hx
    rw [hboundary] at hx'
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
    have hs : e x ∈ closure W := by
      apply closure_minimal (hopen i) isClosed_closure
      rwa [closure_openSegment]
    have he := closure_mono hw hs
    rw [← e.image_closure] at he
    obtain ⟨y, hy, hxy⟩ := he
    exact e.injective hxy ▸ hy
  intro i z hz
  apply loopWinding_edge_closure (planeComplex.injective.ne (polygon_edge_ne hp i)) hz
  intro j hji hj
  have ho : e '' openSegment ℝ (p i) (p (finRotate n i)) =
      openSegment ℝ (v i) (v (finRotate n i)) :=
    image_openSegment ℝ planeComplex.toLinearEquiv.toLinearMap.toAffineMap _ _
  have hs : e '' p.edgeSet ℝ j = segment ℝ (v j) (v (finRotate n j)) := by
    rw [polygon_edge_eq_segment]
    exact image_segment ℝ planeComplex.toLinearEquiv.toLinearMap.toAffineMap _ _
  rw [← ho] at hz
  rw [← hs] at hj
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨y, hy, he⟩ := hj
  exact polygon_open_edge_avoid hp hji.symm hx (e.injective he ▸ hy)

private theorem polygon_region_closed {n : ℕ} (p : Polygon Plane n) :
    IsClosed (polygonRegion p) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hxb : x ∉ p.boundary ℝ := fun h => hx (Or.inl h)
  have hnb : ¬ Bornology.IsBounded (connectedComponentIn (p.boundary ℝ)ᶜ x) :=
    fun h => hx (Or.inr ⟨hxb, h⟩)
  apply Filter.mem_of_superset
    ((polygon_boundary_closed p).isOpen_compl.connectedComponentIn.eventually_mem (mem_connectedComponentIn hxb))
  intro y hy h
  have hyb := connectedComponentIn_subset (p.boundary ℝ)ᶜ x hy
  rcases h with h | h
  · exact hyb h
  · exact hnb ((connectedComponentIn_eq hy).symm ▸ h.2)

private theorem polygon_region_subset_closedBall {n : ℕ} (p : Polygon Plane n) {r : ℝ}
    (hr : 0 ≤ r) (hv : ∀ i, ‖p i‖ ≤ r) :
    polygonRegion p ⊆ Metric.closedBall 0 r := by
  have hb : p.boundary ℝ ⊆ Metric.closedBall 0 r := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [polygon_edge_eq_segment] at hi
    exact (convex_closedBall (0 : Plane) r).segment_subset
      (by simpa [Metric.mem_closedBall] using hv i)
      (by simpa [Metric.mem_closedBall] using hv (finRotate n i)) hi
  intro x hx
  by_contra! hxd
  have hnx : r < ‖x‖ := by simpa [Metric.mem_closedBall] using hxd
  let ray := (fun t : ℝ => t • x) '' Ici 1
  have hray : IsPreconnected ray := (convex_Ici _).isPreconnected.image _
    ((continuous_id.smul continuous_const).continuousOn)
  have hmem : x ∈ ray := ⟨1, by simp, one_smul _ _⟩
  have hsub : ray ⊆ (p.boundary ℝ)ᶜ := by
    rintro y ⟨t, ht, rfl⟩ he
    have hnorm := hb he
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans ht)] at hnorm
    exact hnx.not_ge ((le_mul_of_one_le_left (norm_nonneg _) ht).trans hnorm)
  have hcomp := hray.subset_connectedComponentIn hmem hsub
  rcases hx with hx | hx
  · exact hxd (hb hx)
  · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (hx.2.subset hcomp)
    have hp : 0 < ‖x‖ := hr.trans_lt hnx
    let t := max 1 ((R + 1) / ‖x‖)
    have ht : 1 ≤ t := le_max_left _ _
    have hh := hR (t • x) (show t • x ∈ ray from ⟨t, ht, rfl⟩)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans ht)] at hh
    have hlo : R + 1 ≤ t * ‖x‖ := (div_le_iff₀ hp).mp (le_max_right _ _)
    linarith

private theorem polygon_region_in_disk {n : ℕ} {p : Polygon Plane n} (hp : IsSimplePolygon p) :
    polygonRegion p ⊆ kleinDisk := by
  have hi : Fin n := ⟨0, by have := hp.1; omega⟩
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖p i‖) ⟨hi, Finset.mem_univ _⟩
  have hsub := polygon_region_subset_closedBall p (norm_nonneg (p i))
    (fun j => hmax j (Finset.mem_univ j))
  intro x hx
  have h := hsub hx
  rw [Metric.mem_closedBall, dist_zero_right] at h
  change ‖x‖ < 1
  exact h.trans_lt (hp.2.1 i)

private theorem orientAffine_nonzero {a b : Plane} (hab : a ≠ b) :
    ∃ x, orientAffine a b x ≠ 0 := by
  by_contra! h
  have h₀ := h !₂[a 0, a 1 + 1]
  have h₁ := h !₂[a 0 + 1, a 1]
  simp [orientAffine_apply, orient] at h₀ h₁
  exact hab (vector_coord (by linarith) (by linarith))

private theorem affine_sign_interior_ne {f : Plane →ᵃ[ℝ] ℝ} {t : Triangle}
    (hnz : ∃ x, f x ≠ 0) (hs : SignOn f t.closedInterior) {z : Plane} (hz : z ∈ t.interior) :
    f z ≠ 0 := by
  have hvertex : ∃ j, f (t.points j) ≠ 0 := by
    by_contra! h
    obtain ⟨x, hx⟩ := hnz
    let B := triangleBasis t
    have hc : Finset.univ.affineCombination ℝ t.points (fun j => B.coord j x) = x :=
      B.affineCombination_coord_eq_self x
    have he := affine_value_of_weights f t (fun j => B.coord j x) (B.sum_coord_apply_eq_one x)
    rw [hc] at he
    simp [h] at he
    exact hx he
  obtain ⟨j, hj⟩ := hvertex
  rcases hs with hs | hs
  · have hn (i : Fin 3) := hs (t.point_mem_closedInterior i)
    exact (affine_pos_on_triangle f t hn ⟨j, lt_of_le_of_ne (hn j) hj.symm⟩ hz).ne'
  · have hn (i : Fin 3) : 0 ≤ (-f) (t.points i) := neg_nonneg.mpr (hs (t.point_mem_closedInterior i))
    have hp : 0 < (-f) (t.points j) := neg_pos.mpr
      (lt_of_le_of_ne (hs (t.point_mem_closedInterior j)) hj)
    exact (neg_pos.mp (affine_pos_on_triangle (-f) t hn ⟨j, hp⟩ hz)).ne

private theorem orientAffine_zero_on_segment {a b x : Plane} (hx : x ∈ segment ℝ a b) :
    orientAffine a b x = 0 := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨r, _, rfl⟩ := hx
  rw [AffineMap.apply_lineMap, orientAffine_apply, orientAffine_apply, orient_self_left,
    orient_self_right, AffineMap.lineMap_same_apply]

private noncomputable def polygon_mesh_select {n : ℕ} {p : Polygon Plane n} (hp : IsSimplePolygon p)
    {I : Type} [Finite I] (T : I → Triangle)
    (hcover : polygonRegion p ⊆ ⋃ i, (T i).closedInterior)
    (hdisjoint : Pairwise fun i j => Disjoint (T i).interior (T j).interior)
    (hsign : ∀ i j, SignOn (orientAffine (p j) (p (finRotate n j))) (T i).closedInterior) :
    Mesh (polygonRegion p) := by
  let B := {x | x ∉ p.boundary ℝ ∧ Bornology.IsBounded (connectedComponentIn (p.boundary ℝ)ᶜ x)}
  let J := {i : I // (T i).closedInterior ⊆ polygonRegion p}
  have hU (i : I) : (T i).interior ⊆ (p.boundary ℝ)ᶜ := by
    intro x hx hb
    obtain ⟨j, hj⟩ := mem_iUnion.mp hb
    rw [polygon_edge_eq_segment] at hj
    exact affine_sign_interior_ne (orientAffine_nonzero (polygon_edge_ne hp j)) (hsign i j) hx
      (orientAffine_zero_on_segment hj)
  have hB : B ⊆ ⋃ i : J, (T i.1).closedInterior := by
    rintro x ⟨hx, hb⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (Or.inr ⟨hx, hb⟩))
    let C := connectedComponentIn (p.boundary ℝ)ᶜ x
    have hn : C ∈ 𝓝 x :=
      (polygon_boundary_closed p).isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx)
    rw [← triangle_closure_interior] at hi
    obtain ⟨y, hcy, hty⟩ := mem_closure_iff_nhds.mp hi C hn
    have hconv : IsPreconnected (T i).interior := by
      rw [← triangle_topological_interior, ← Affine.Simplex.convexHull_eq_closedInterior]
      exact (convex_convexHull ℝ _).interior.isPreconnected
    have hC : (T i).interior ⊆ C := by
      change (T i).interior ⊆ connectedComponentIn (p.boundary ℝ)ᶜ x
      rw [connectedComponentIn_eq hcy]
      exact hconv.subset_connectedComponentIn hty (hU i)
    have hTR : (T i).closedInterior ⊆ polygonRegion p := by
      rw [← triangle_closure_interior]
      apply closure_minimal _ (polygon_region_closed p)
      intro z hz
      refine Or.inr ⟨hU i hz, ?_⟩
      exact (connectedComponentIn_eq (hC hz)) ▸ hb
    rw [triangle_closure_interior] at hi
    exact mem_iUnion.mpr ⟨⟨i, hTR⟩, hi⟩
  refine ⟨J, inferInstance, fun i => T i.1, fun i j => ?_, ?_, fun i j hij => ?_⟩
  · exact polygon_region_in_disk hp (i.2 ((T i.1).point_mem_closedInterior j))
  · apply Subset.antisymm
    · intro x hx
      rcases hx with hx | hx
      · exact closure_minimal hB (isClosed_iUnion_of_finite fun i : J => (T i.1).isClosed_closedInterior)
          (polygon_boundary_closure_bounded hp hx)
      · exact hB hx
    · exact iUnion_subset fun i : J => i.2
  · exact hdisjoint (fun h => hij (Subtype.ext h))

private theorem polygon_mesh {n : ℕ} {p : Polygon Plane n} (hp : IsSimplePolygon p) :
    Nonempty (Mesh (polygonRegion p)) := by
  classical
  let a : Plane := !₂[-1 / 4, -1 / 4]
  let b : Plane := !₂[1 / 2, -1 / 4]
  let c : Plane := !₂[-1 / 4, 1 / 2]
  have ho : 0 < orient a b c := by norm_num [a, b, c, orient]
  let t := triangle a b c ho.ne'
  have hd (x : Plane) (h : x = a ∨ x = b ∨ x = c) : x ∈ kleinDisk := by
    change ‖x‖ < 1
    have hsq : ‖x‖ ^ 2 < 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      rcases h with rfl | rfl | rfl <;> norm_num [a, b, c]
    nlinarith [norm_nonneg x]
  have ht : ∀ j, t.points j ∈ kleinDisk := triangle_vertices_disk
    (hd _ (Or.inl rfl)) (hd _ (Or.inr (Or.inl rfl))) (hd _ (Or.inr (Or.inr rfl)))
  let F : Plane →ᵃ[ℝ] Plane := ((16 : ℝ) • (LinearMap.id : Plane →ₗ[ℝ] Plane)).toAffineMap
  have hF (x : Plane) : F x = (16 : ℝ) • x := rfl
  have hFi : Function.Injective F := smul_right_injective Plane (by norm_num : (16 : ℝ) ≠ 0)
  have hlarge : polygonRegion p ⊆ F '' t.closedInterior := by
    intro x hx
    have hnorm : ‖x‖ ≤ 1 := le_of_lt (polygon_region_in_disk hp hx)
    let y : Plane := (1 / 16 : ℝ) • x
    have hy (i : Fin 2) : |y i| ≤ 1 / 16 := by
      rw [show y i = (1 / 16 : ℝ) * x i from rfl, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
      have hx' := (PiLp.norm_apply_le (p := (2 : ENNReal)) x i).trans hnorm
      rw [Real.norm_eq_abs] at hx'
      linarith
    refine ⟨y, ?_, ?_⟩
    · rw [show t.closedInterior = convexHull ℝ {a,b,c} from triangle_closed a b c ho.ne']
      apply mem_triangle_of_orient ho
      all_goals
        have h₀ := abs_le.mp (hy 0)
        have h₁ := abs_le.mp (hy 1)
        norm_num [orient, a, b, c] <;> linarith
    · rw [hF, show y = (1 / 16 : ℝ) • x from rfl, smul_smul]
      norm_num
  let cuts : Finset (Plane →ᵃ[ℝ] ℝ) :=
    Finset.univ.image (fun j : Fin n => (orientAffine (p j) (p (finRotate n j))).comp F)
  obtain ⟨M, hM⟩ := mesh_cut_all (Mesh.single t ht) cuts
  letI : Finite M.Index := M.finite
  let T (i : M.Index) := (M.piece i).map F hFi
  have hcover : polygonRegion p ⊆ ⋃ i, (T i).closedInterior := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hlarge hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (M.cover.le hy)
    exact mem_iUnion.mpr ⟨i, ((M.piece i).closedInterior_map hFi).ge (mem_image_of_mem F hi)⟩
  have hdisjoint : Pairwise fun i j => Disjoint (T i).interior (T j).interior := by
    intro i j hij
    change Disjoint ((M.piece i).map F hFi).interior ((M.piece j).map F hFi).interior
    rw [Affine.Simplex.interior_map, Affine.Simplex.interior_map]
    exact disjoint_image_of_injective hFi (M.disjoint hij)
  have hsign (i : M.Index) (j : Fin n) :
      SignOn (orientAffine (p j) (p (finRotate n j))) (T i).closedInterior := by
    change SignOn _ ((M.piece i).map F hFi).closedInterior
    rw [Affine.Simplex.closedInterior_map]
    rcases hM i _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) with h | h
    · exact Or.inl (by rintro _ ⟨x, hx, rfl⟩; exact h hx)
    · exact Or.inr (by rintro _ ⟨x, hx, rfl⟩; exact h hx)
  exact ⟨polygon_mesh_select hp T hcover hdisjoint hsign⟩

end OMA.Mo436732

theorem OMA.solution : type_of% @OMA.S_mo_436732.main := by
  intro m n p q hp hq
  constructor
  · intro heq
    obtain ⟨P⟩ := OMA.Mo436732.polygon_mesh hp
    obtain ⟨Q⟩ := OMA.Mo436732.polygon_mesh hq
    exact OMA.Mo436732.equidecomposable_mesh_of_area P Q heq
  · exact OMA.Mo436732.equidecomposable_area
