import OMAStatements.S_mo_349164

open OMA.S_mo_349164

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

section

variable {X : Type*} [MetricSpace X]

/-- An isometric copy of a line segment has the required distance ratios. -/
private theorem planeDistances {e : Plane → X} (he : Isometry e)
    (a b : Plane) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dist (e a) (e (a + t • (b - a))) = t * dist (e a) (e b) ∧
    dist (e (a + t • (b - a))) (e b) = (1 - t) * dist (e a) (e b) := by
  have first : a - (a + t • (b - a)) = -(t • (b - a)) := by abel
  have second : a + t • (b - a) - b = (t - 1) • (b - a) := by
    rw [sub_smul, one_smul]
    abel
  constructor
  · rw [he.dist_eq, he.dist_eq, dist_comm a b, dist_eq_norm, dist_eq_norm, first,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  · rw [he.dist_eq, he.dist_eq, dist_comm a b, dist_eq_norm, dist_eq_norm, second,
      norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht')]
    ring

/-- The comparison bound forces uniqueness of a point with the given ratios. -/
private theorem divisionUnique {a b m z : X} {t : ℝ}
    (hm₁ : dist a m = t * dist a b)
    (hm₂ : dist m b = (1 - t) * dist a b)
    (hz : ∀ v : X, dist v z ^ 2 ≤
      (1 - t) * dist v a ^ 2 + t * dist v b ^ 2 - t * (1 - t) * dist a b ^ 2) :
    m = z := by
  have h := hz m
  rw [dist_comm m a, hm₁, hm₂] at h
  have rhs : (1 - t) * (t * dist a b) ^ 2 + t * ((1 - t) * dist a b) ^ 2 -
      t * (1 - t) * dist a b ^ 2 = 0 := by ring
  rw [rhs] at h
  apply dist_eq_zero.mp
  by_contra hne
  exact (not_lt_of_ge h) (sq_pos_of_ne_zero hne)

/-- Squared-distance comparison applies to every point with the segment ratios. -/
private theorem compareAt (cat : IsCATZero X) {a b m : X} {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hm₁ : dist a m = t * dist a b) (hm₂ : dist m b = (1 - t) * dist a b)
    (v : X) :
    dist v m ^ 2 ≤
      (1 - t) * dist v a ^ 2 + t * dist v b ^ 2 - t * (1 - t) * dist a b ^ 2 := by
  obtain ⟨z, _, _, hz⟩ := cat a b t ht ht'
  rw [divisionUnique hm₁ hm₂ hz]
  exact hz v

/-- CAT(0) Pythagorean inequality for a distance minimizer on the plane. -/
private theorem projectionPythagoras (cat : IsCATZero X) {e : Plane → X}
    (he : Isometry e) (v : X) (p q : Plane)
    (hmin : ∀ x : Plane, dist v (e p) ≤ dist v (e x)) :
    dist v (e p) ^ 2 + dist (e p) (e q) ^ 2 ≤ dist v (e q) ^ 2 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let d := dist (e p) (e q) ^ 2
  let t := ε / (ε + d + 1)
  have hd : 0 ≤ d := sq_nonneg _
  have hden : 0 < ε + d + 1 := by linarith
  have ht : 0 < t := div_pos hε hden
  have ht' : t ≤ 1 := (div_le_one hden).2 (by linarith)
  obtain ⟨hm₁, hm₂⟩ := planeDistances he p q ht.le ht'
  have hUpper := compareAt cat ht.le ht' hm₁ hm₂ v
  have hLower : dist v (e p) ^ 2 ≤ dist v (e (p + t • (q - p))) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (hmin _) _
  have hprod : t * (dist v (e p) ^ 2 + d) ≤ t * (dist v (e q) ^ 2 + t * d) := by
    change t * (dist v (e p) ^ 2 + dist (e p) (e q) ^ 2) ≤
      t * (dist v (e q) ^ 2 + t * dist (e p) (e q) ^ 2)
    linarith only [hUpper, hLower]
  have hsmall : t * d ≤ ε := calc
    t * d ≤ t * (ε + d + 1) := mul_le_mul_of_nonneg_left (by linarith) ht.le
    _ = ε := by
      dsimp only [t]
      field_simp
  have hBound : dist v (e p) ^ 2 + d ≤ dist v (e q) ^ 2 + t * d := by
    by_contra! hlt
    exact (not_lt_of_ge hprod) (mul_lt_mul_of_pos_left hlt ht)
  linarith only [hBound, hsmall]

variable {D : Type*} [MetricSpace D] {o : X}

/-- Distances on a single polar ray are differences of radii. -/
private theorem sameRayDistance (c : ConeCoordinates D X o) (a : D)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (c.point a r) (c.point a s) = |r - s| := by
  have hlaw := c.cosineLaw a a r s hr hs
  simp only [dist_self, min_eq_right Real.pi_pos.le, Real.cos_zero, mul_one] at hlaw
  have hsq : dist (c.point a r) (c.point a s) ^ 2 = |r - s| ^ 2 := by
    rw [hlaw, sq_abs]
    ring
  have hz : (dist (c.point a r) (c.point a s) - |r - s|) *
      (dist (c.point a r) (c.point a s) + |r - s|) = 0 := by
    linarith only [hsq]
  rcases mul_eq_zero.mp hz with h | h
  · linarith only [h]
  · linarith only [h, dist_nonneg (x := c.point a r) (y := c.point a s), abs_nonneg (r - s)]

/-- Polarization cancels the radial squares in the cosine law. -/
private theorem innerFromPolar (c : ConeCoordinates D X o) (a b : D)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    coneInner o (c.point a r) (c.point b s) =
      r * s * Real.cos (min Real.pi (dist a b)) := by
  unfold coneInner
  rw [c.radius a r hr, c.radius b s hs, c.cosineLaw a b r s hr hs]
  ring

/-- The flat segment from the vertex agrees with the polar ray up to its endpoint. -/
private theorem innerScaleInPlane (c : ConeCoordinates D X o) (cat : IsCATZero X)
    {e : Plane → X} (he : Isometry e) (he0 : e 0 = o)
    (u : Plane) (v : X) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    coneInner o (e (t • u)) v = t * coneInner o (e u) v := by
  let r := dist (e u) o
  let s := dist v o
  have hr : 0 ≤ r := dist_nonneg
  have hs : 0 ≤ s := dist_nonneg
  have htr : 0 ≤ t * r := mul_nonneg ht hr
  obtain ⟨a, ha⟩ := c.covers (e u)
  obtain ⟨b, hb⟩ := c.covers v
  change c.point a r = e u at ha
  change c.point b s = v at hb
  have hd : dist (e 0) (e u) = r := by rw [he0, dist_comm]
  have hm₁ : dist (e 0) (c.point a (t * r)) = t * dist (e 0) (e u) := by
    rw [hd, he0, dist_comm, c.radius a _ htr]
  have hm₂ : dist (c.point a (t * r)) (e u) = (1 - t) * dist (e 0) (e u) := calc
    _ = |t * r - r| := by rw [← ha]; exact sameRayDistance c a htr hr
    _ = _ := by
      rw [hd, abs_of_nonpos (sub_nonpos.mpr (mul_le_of_le_one_left hr ht'))]
      ring
  have hcompare := compareAt cat ht ht' hm₁ hm₂
  have hplane := planeDistances he (0 : Plane) u ht ht'
  simp only [sub_zero, zero_add] at hplane
  have hpoint := divisionUnique hplane.1 hplane.2 hcompare
  rw [hpoint, ← ha, ← hb, innerFromPolar c a b htr hs, innerFromPolar c a b hr hs]
  ring

/-- Compare the original flat point with a farther point by scaling back toward the vertex. -/
private theorem innerScaleOutward (c : ConeCoordinates D X o) (cat : IsCATZero X)
    {e : Plane → X} (he : Isometry e) (he0 : e 0 = o)
    (u : Plane) (v : X) {t : ℝ} (ht : 1 ≤ t) :
    coneInner o (e (t • u)) v = t * coneInner o (e u) v := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have htinv : 0 ≤ 1 / t := div_nonneg zero_le_one htpos.le
  have htinv' : 1 / t ≤ 1 := (div_le_one htpos).2 ht
  have htprod : (1 / t) * t = 1 := by field_simp
  have hs : (1 / t) • (t • u) = u := by rw [smul_smul, htprod, one_smul]
  have h := innerScaleInPlane c cat he he0 (t • u) v htinv htinv'
  rw [hs] at h
  rw [h, ← mul_assoc, mul_comm t (1 / t), htprod, one_mul]

end

theorem OMA.solution : type_of% @OMA.S_mo_349164.main := by
  intro D X _ _ o c cat e he he0 v p hmin h
  let gap := coneInner o (e h) v - coneInner o (e h) (e p)
  let offset := (dist v o ^ 2 - dist (e p) o ^ 2 - dist v (e p) ^ 2) / 2
  have bounded (t : ℝ) (ht : 1 ≤ t) : t * gap ≤ offset := by
    have hp := projectionPythagoras cat he v p (t • h) hmin
    have hv := innerScaleOutward c cat he he0 h v ht
    have hproj := innerScaleOutward c cat he he0 h (e p) ht
    rw [dist_comm v (e (t • h)), dist_comm (e p) (e (t • h))] at hp
    dsimp only [gap, offset]
    unfold coneInner at hv hproj ⊢
    linarith only [hp, hv, hproj]
  by_contra! hn
  have hg : 0 < gap := sub_pos.mpr hn
  let t := 1 + (|offset| + 1) / gap
  have ht : 1 ≤ t := by
    have hnonneg : 0 ≤ (|offset| + 1) / gap :=
      div_nonneg (add_nonneg (abs_nonneg _) zero_le_one) hg.le
    dsimp only [t]
    linarith only [hnonneg]
  have hformula : t * gap = gap + |offset| + 1 := by
    dsimp only [t]
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hg), one_mul, add_assoc]
  have h := bounded t ht
  rw [hformula] at h
  linarith only [h, hg, le_abs_self offset]
