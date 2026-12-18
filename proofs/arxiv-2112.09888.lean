import OMAStatements.S_arxiv_2112_09888

/-!
# Unbounded adjacent-edge aspect ratio under the triangle branch of REFINE

Source: https://arxiv.org/html/2112.09888v1, abstract and Sections 5 and 6.
-/

open OMA.S_arxiv_2112_09888

namespace OMA.P_arxiv_2112_09888

/-- The distance formula in the planar Euclidean coordinates. -/
theorem len_eq_dist (p q : Point) :
    len p q = dist (WithLp.toLp 2 (![p.1,p.2] : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 (![q.1,q.2] : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2)) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [len, lengthSq, Real.dist_eq, sq_abs]

/-- The barycentric region is the filled triangle on the specified vertices. -/
theorem region_eq_hull (T : Triangle) : T.region = convexHull ℝ {T.a,T.b,T.c} := by
  apply le_antisymm
  · intro p hp
    rcases hp with ⟨u,v,w,hu,hv,hw,ht,hx,hy⟩
    apply mem_convexHull_iff.mpr
    intro C hsub hc
    have ha : T.a ∈ C := hsub (by simp)
    have hb : T.b ∈ C := hsub (by simp)
    have hz : T.c ∈ C := hsub (by simp)
    by_cases h0 : u+v = 0
    · have hu0 : u = 0 := by linarith
      have hv0 : v = 0 := by linarith
      have hw1 : w = 1 := by linarith
      have hp : p = T.c := Prod.ext (by simpa [hu0,hv0,hw1] using hx)
        (by simpa [hu0,hv0,hw1] using hy)
      exact hp ▸ hz
    · have huv : 0 < u+v := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      have hhalf := hc ha hb (div_nonneg hu huv.le) (div_nonneg hv huv.le)
        (show u/(u+v) + v/(u+v) = 1 by field_simp)
      have hsum := hc hhalf hz (show 0 ≤ u+v by positivity) hw ht
      convert hsum using 1
      apply Prod.ext
      · change p.1 = (u+v)*(u/(u+v)*T.a.1+v/(u+v)*T.b.1) + w*T.c.1
        rw [hx]
        field_simp
      · change p.2 = (u+v)*(u/(u+v)*T.a.2+v/(u+v)*T.b.2) + w*T.c.2
        rw [hy]
        field_simp
  · apply convexHull_min
    · intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨1,0,0,by norm_num,by norm_num,by norm_num,by norm_num,by ring,by ring⟩
      · exact ⟨0,1,0,by norm_num,by norm_num,by norm_num,by norm_num,by ring,by ring⟩
      · exact ⟨0,0,1,by norm_num,by norm_num,by norm_num,by norm_num,by ring,by ring⟩
    · intro p hp q hq s t hs ht hst
      rcases hp with ⟨u,v,w,hu,hv,hw,hp,hpx,hpy⟩
      rcases hq with ⟨u',v',w',hu',hv',hw',hq,hqx,hqy⟩
      refine ⟨s*u+t*u',s*v+t*v',s*w+t*w',by positivity,by positivity,by positivity,?_,?_,?_⟩
      · linear_combination s*hp + t*hq + hst
      · change s*p.1+t*q.1 = _
        rw [hpx,hqx]; ring
      · change s*p.2+t*q.2 = _
        rw [hpy,hqy]; ring

private theorem coord_unique (T : Triangle) (hA : T.orientedArea ≠ 0)
    {u v w u' v' w' : ℝ} (hs : u+v+w = u'+v'+w')
    (hx : u*T.a.1+v*T.b.1+w*T.c.1 = u'*T.a.1+v'*T.b.1+w'*T.c.1)
    (hy : u*T.a.2+v*T.b.2+w*T.c.2 = u'*T.a.2+v'*T.b.2+w'*T.c.2) :
    u=u' ∧ v=v' ∧ w=w' := by
  have hx' : (T.b.1-T.a.1)*(v-v')+(T.c.1-T.a.1)*(w-w') = 0 := by
    linear_combination hx - T.a.1 * hs
  have hy' : (T.b.2-T.a.2)*(v-v')+(T.c.2-T.a.2)*(w-w') = 0 := by
    linear_combination hy - T.a.2 * hs
  have hv : (v-v') * T.orientedArea = 0 := by
    unfold Triangle.orientedArea
    linear_combination (T.c.2-T.a.2)*hx' - (T.c.1-T.a.1)*hy'
  have hw : (w-w') * T.orientedArea = 0 := by
    unfold Triangle.orientedArea
    linear_combination -(T.b.2-T.a.2)*hx' + (T.b.1-T.a.1)*hy'
  have hv' := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right hA)
  have hw' := sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_right hA)
  exact ⟨by linarith,hv',hw'⟩

/-- The children meet along the actual cut segment, so their interiors are disjoint. -/
theorem cut_intersection (T : Triangle) (hA : T.orientedArea ≠ 0) :
    T.keep.region ∩ T.park.region = segment ℝ (mid T.a T.b) T.c := by
  let edge : Triangle := ⟨mid T.a T.b,T.c,T.c⟩
  have hedge : edge.region = segment ℝ (mid T.a T.b) T.c := by
    rw [region_eq_hull]
    change convexHull ℝ {mid T.a T.b,T.c,T.c} = _
    simp [convexHull_pair]
  rw [← hedge]
  ext p
  change (p ∈ T.keep.region ∧ p ∈ T.park.region) ↔ p ∈ edge.region
  constructor
  · rintro ⟨⟨u,v,w,hu,hv,hw,hs,hx,hy⟩,⟨q,r,t,hq,hr,ht,hst,hxx,hyy⟩⟩
    simp [Triangle.keep, Triangle.park, mid] at hx hy hxx hyy
    have huqr := coord_unique T hA (u := u+w/2) (v := w/2) (w := v)
      (u' := q/2) (v' := r+q/2) (w' := t) (by linarith)
      (by linear_combination hxx - hx) (by linear_combination hyy - hy)
    have hu0 : u = 0 := by linarith [huqr.1,huqr.2.1]
    refine ⟨w,v,0,hw,hv,by norm_num,by linarith,?_,?_⟩
    · simp [edge, mid]; rw [hx,hu0]; ring
    · simp [edge, mid]; rw [hy,hu0]; ring
  · rintro ⟨u,v,w,hu,hv,hw,hs,hx,hy⟩
    simp [edge, mid] at hx hy
    constructor
    · refine ⟨0,v+w,u,by norm_num,by positivity,hu,by linarith,?_,?_⟩
      · simp [Triangle.keep, mid]; rw [hx]; ring
      · simp [Triangle.keep, mid]; rw [hy]; ring
    · refine ⟨u,0,v+w,hu,by norm_num,by positivity,by linarith,?_,?_⟩
      · simp [Triangle.park, mid]; rw [hx]; ring
      · simp [Triangle.park, mid]; rw [hy]; ring

/-- A subdivision of a true square side leaves the square itself unchanged. -/
theorem square_top_initial : square ∩ starting.marked.region =
    {p | p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ 2} := by
  ext p
  change (p ∈ square ∧ p ∈ starting.marked.region) ↔ p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ 2
  constructor
  · rintro ⟨⟨hl,hr,hb,ht⟩,⟨u,v,w,hu,hv,hw,hs,hx,hy⟩⟩
    simp [starting] at hy
    exact ⟨by linarith,hl,hr⟩
  · rintro ⟨hy,hl,hr⟩
    refine ⟨⟨hl,hr,by linarith,by linarith⟩,?_⟩
    refine ⟨1-p.1/2,p.1/2,0,by linarith,by positivity,by norm_num,by ring,?_,?_⟩
    · simp [starting]
    · simpa [starting] using hy

/-- The second cut-edge lies on the exterior supporting line of the entire initial mesh. -/
theorem initial_above_diagonal {p : Point} (h : p ∈ covered starting) : p.2 ≤ p.1 := by
  change p ∈ square ∨ p ∈ starting.marked.region ∨ ∃ T ∈ starting.unmarked, p ∈ T.region at h
  rcases h with ⟨hl,hr,hb,ht⟩ | ⟨u,v,w,hu,hv,hw,hs,hx,hy⟩ | ⟨T,hT,_⟩
  · linarith
  · simp [starting] at hx hy
    linarith
  · simp [starting] at hT

/-- The subdivision vertices lie on the retained square side and stay finite. -/
theorem top_vertices_geometry {M : State} (h : Relation.ReflTransGen Step starting M) :
    M.topVertices.Finite ∧ M.topVertices ⊆ Set.Icc 0 2 := by
  induction h with
  | refl =>
    constructor
    · simp [starting]
    · intro p hp
      simp [starting] at hp
      rcases hp with rfl | rfl <;> norm_num
  | tail hpath hstep ih =>
    rcases hstep with ⟨_,_,_,_,hcut,rfl⟩
    rcases ih with ⟨hfin,hrange⟩
    cases hcut with
    | top ha hb hgap =>
      rw [meshAfterCut]
      simp only [mid, ha, hb, zero_add, zero_div]
      refine ⟨hfin.insert _,?_⟩
      intro p hp
      rcases Set.mem_insert_iff.mp hp with rfl | hp
      · obtain ⟨h0,h1,_,_⟩ := hgap
        have h0' := hrange h0
        have h1' := hrange h1
        exact ⟨by linarith [h0'.1,h1'.1],by linarith [h0'.2,h1'.2]⟩
      · exact hrange hp
    | exterior ha hb hm =>
      rw [meshAfterCut]
      simp only [ne_of_gt hm]
      exact ⟨hfin,hrange⟩

theorem cut_covers (T : Triangle) : T.region = T.keep.region ∪ T.park.region := by
  ext p
  change p ∈ T.region ↔ p ∈ T.keep.region ∨ p ∈ T.park.region
  constructor
  · rintro ⟨u,v,w,hu,hv,hw,hs,hx,hy⟩
    by_cases h : v ≤ u
    · refine Or.inl ⟨u-v,w,2*v,sub_nonneg.mpr h,hw,by positivity,by linarith,?_,?_⟩
      · simp [Triangle.keep, mid]; rw [hx]; ring
      · simp [Triangle.keep, mid]; rw [hy]; ring
    · refine Or.inr ⟨2*u,v-u,w,by positivity,by linarith,hw,by linarith,?_,?_⟩
      · simp [Triangle.park, mid]; rw [hx]; ring
      · simp [Triangle.park, mid]; rw [hy]; ring
  · rintro (⟨u,v,w,hu,hv,hw,hs,hx,hy⟩ | ⟨u,v,w,hu,hv,hw,hs,hx,hy⟩)
    · refine ⟨u+w/2,w/2,v,by positivity,by positivity,hv,by linarith,?_,?_⟩
      · simp [Triangle.keep, mid] at hx; rw [hx]; ring
      · simp [Triangle.keep, mid] at hy; rw [hy]; ring
    · refine ⟨u/2,v+u/2,w,by positivity,by positivity,hw,by linarith,?_,?_⟩
      · simp [Triangle.park, mid] at hx; rw [hx]; ring
      · simp [Triangle.park, mid] at hy; rw [hy]; ring

theorem step_covers {M N : State} (h : Step M N) : covered N = covered M := by
  rcases h with ⟨_,_,_,_,_,rfl⟩
  ext p
  change (p ∈ square ∨ p ∈ M.marked.keep.region ∨
    (∃ T ∈ M.marked.park :: M.unmarked, p ∈ T.region)) ↔
    (p ∈ square ∨ p ∈ M.marked.region ∨ (∃ T ∈ M.unmarked, p ∈ T.region))
  rw [cut_covers M.marked]
  simp only [Set.mem_union, List.mem_cons]
  aesop

private theorem line_has_no_interior (a b c : ℝ) (hne : a ≠ 0 ∨ b ≠ 0) :
    interior {p : Point | a*p.1+b*p.2=c} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hp₀ : a*p.1+b*p.2=c :=
    interior_subset (s := {q : Point | a*q.1+b*q.2=c}) hp
  have hd : 0 < r/2 := by positivity
  rcases hne with ha | hb
  · have h' : (p.1+r/2,p.2) ∈ Metric.ball p r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      change max (dist (p.1+r/2) p.1) (dist p.2 p.2) < r
      rw [max_lt_iff, dist_self]
      refine ⟨?_,hr⟩
      rw [Real.dist_eq, show p.1+r/2-p.1=r/2 by ring, abs_of_pos hd]
      linarith
    have hx : a*(p.1+r/2)+b*p.2=c :=
      interior_subset (s := {q : Point | a*q.1+b*q.2=c}) (hball h')
    exact (mul_ne_zero ha (ne_of_gt hd)) (by linear_combination hx - hp₀)
  · have h' : (p.1,p.2+r/2) ∈ Metric.ball p r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      change max (dist p.1 p.1) (dist (p.2+r/2) p.2) < r
      rw [max_lt_iff, dist_self]
      refine ⟨hr,?_⟩
      rw [Real.dist_eq, show p.2+r/2-p.2=r/2 by ring, abs_of_pos hd]
      linarith
    have hx : a*p.1+b*(p.2+r/2)=c :=
      interior_subset (s := {q : Point | a*q.1+b*q.2=c}) (hball h')
    exact (mul_ne_zero hb (ne_of_gt hd)) (by linear_combination hx - hp₀)

private theorem segment_has_no_interior (p q : Point) : interior (segment ℝ p q) = ∅ := by
  let E : Triangle := ⟨p,q,q⟩
  have he : E.region = segment ℝ p q := by
    rw [region_eq_hull]
    simp [E, convexHull_pair]
  rw [← he]
  apply Set.eq_empty_of_subset_empty
  by_cases hpq : p = q
  · rw [← line_has_no_interior 1 0 p.1 (Or.inl one_ne_zero)]
    apply interior_mono
    intro x hx
    rcases hx with ⟨u,v,w,_,_,_,hs,hx,_⟩
    simp only [E, ← hpq] at hx
    change (1:ℝ)*x.1+0*x.2=p.1
    linear_combination hx + p.1*hs
  · let a := q.2-p.2
    let b := p.1-q.1
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! h
      exact hpq (Prod.ext (sub_eq_zero.mp h.2) (sub_eq_zero.mp h.1).symm)
    rw [← line_has_no_interior a b (a*p.1+b*p.2) hab]
    apply interior_mono
    intro x hx
    rcases hx with ⟨u,v,w,_,_,_,hs,hx,hy⟩
    change a*x.1+b*x.2=a*p.1+b*p.2
    simp only [E] at hx hy
    dsimp [a,b]
    linear_combination (q.2-p.2)*hx+(p.1-q.1)*hy+((q.2-p.2)*p.1+(p.1-q.1)*p.2)*hs

private theorem split_separated (T : Triangle) (h : T.orientedArea ≠ 0) :
    separated T.keep.region T.park.region := by
  unfold separated
  rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter, cut_intersection T h]
  exact segment_has_no_interior _ _

private theorem separated_left {A B C : Set Point} (h : separated A B) (hs : C ⊆ A) :
    separated C B := h.mono_left (interior_mono hs)

private theorem separated_right {A B C : Set Point} (h : separated A B) (hs : C ⊆ B) :
    separated A C := h.mono_right (interior_mono hs)

/-- The cut rules maintain an interior-disjoint partition of the square and upper triangles. -/
theorem partition_interiors {M : State} (h : Relation.ReflTransGen Step starting M) :
    (regions M).Pairwise separated := by
  induction h with
  | refl =>
    have hi : separated square starting.marked.region := by
      unfold separated
      rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter, square_top_initial]
      apply Set.eq_empty_of_subset_empty
      rw [← line_has_no_interior 0 1 0 (Or.inr one_ne_zero)]
      apply interior_mono
      intro p hp
      change (0:ℝ)*p.1+1*p.2=0
      simpa using hp.1
    change [square,starting.marked.region].Pairwise separated
    simpa using hi
  | @tail M N _ hStep ih =>
    rcases hStep with ⟨hA,_,_,_,_,rfl⟩
    have hk : M.marked.keep.region ⊆ M.marked.region := by
      rw [cut_covers M.marked]; exact Set.subset_union_left
    have hp : M.marked.park.region ⊆ M.marked.region := by
      rw [cut_covers M.marked]; exact Set.subset_union_right
    change (square :: M.marked.region :: M.unmarked.map Triangle.region).Pairwise separated at ih
    change (square :: M.marked.keep.region :: M.marked.park.region ::
      M.unmarked.map Triangle.region).Pairwise separated
    rcases List.pairwise_cons.mp ih with ⟨h₁,h₂⟩
    rcases List.pairwise_cons.mp h₂ with ⟨h₃,h₄⟩
    have hs := h₁ M.marked.region (by simp)
    have hq := split_separated M.marked hA
    simp only [List.pairwise_cons, List.mem_cons]
    refine ⟨?_,?_,?_,h₄⟩
    · rintro r (rfl | rfl | hr)
      · exact separated_right hs hk
      · exact separated_right hs hp
      · exact h₁ r (by simp [hr])
    · rintro r (rfl | hr)
      · exact hq
      · exact separated_left (h₃ r hr) hk
    · intro r hr
      exact separated_left (h₃ r hr) hp

/-- Before every pair of cuts the triangle has base from `(0,0)` to `(2s,0)`. -/
private def front (s : ℝ) : Triangle := ⟨(0,0),(2*s,0),(s,s)⟩

/-- After the horizontal cut, the longer edge of this child lies on the diagonal. -/
private def knee (s : ℝ) : Triangle := ⟨(0,0),(s,s),(s,0)⟩

private theorem mid_front (s : ℝ) : mid (front s).a (front s).b = (s,0) := by
  simp [front, mid]

private theorem mid_knee (s : ℝ) : mid (knee s).a (knee s).b = (s/2,s/2) := by
  simp [knee, mid]

private theorem keep_front (s : ℝ) : (front s).keep = knee s := by
  simp [Triangle.keep, front, knee, mid]

private theorem keep_knee (s : ℝ) : (knee s).keep = front (s/2) := by
  simp [Triangle.keep, knee, front, mid]
  ring

/-- Where a parked triangle can meet the horizontal interface or the exterior diagonal. -/
private def clear (P : List Triangle) (x y : ℝ) : Prop :=
  ∀ T ∈ P, ∀ p ∈ T.region, (p.2 = 0 → x ≤ p.1) ∧ (p.1 = p.2 → y ≤ p.1)

private theorem park_front_ge {s : ℝ} (hs : 0 < s) {p : Point}
    (h : p ∈ (front s).park.region) : s ≤ p.1 := by
  rcases h with ⟨u,v,w,hu,hv,hw,ht,hx,hy⟩
  simp [Triangle.park, front, mid] at hx
  nlinarith [mul_nonneg hv (le_of_lt hs), congrArg (fun t : ℝ => t * s) ht]

private theorem park_knee_bounds {s : ℝ} (hs : 0 < s) {p : Point}
    (h : p ∈ (knee s).park.region) : s/2 ≤ p.1 ∧ s ≤ p.1 + p.2 := by
  rcases h with ⟨u,v,w,hu,hv,hw,ht,hx,hy⟩
  simp [Triangle.park, knee, mid] at hx hy
  constructor <;>
    nlinarith [mul_nonneg hv (le_of_lt hs), mul_nonneg hw (le_of_lt hs),
      congrArg (fun t : ℝ => t * s) ht]

private theorem after_front (s : ℝ) (P : List Triangle) (V : Set ℝ) :
    meshAfterCut ⟨front s,P,V⟩ = ⟨knee s,(front s).park :: P,insert s V⟩ := by
  simp [meshAfterCut, mid_front, keep_front]

private theorem after_knee {s : ℝ} (hs : 0 < s) (P : List Triangle) (V : Set ℝ) :
    meshAfterCut ⟨knee s,P,V⟩ = ⟨front (s/2),(knee s).park :: P,V⟩ := by
  have h : s/2 ≠ 0 := ne_of_gt (by positivity)
  simp [meshAfterCut, mid_knee, keep_knee, h]

private theorem first_cut {s : ℝ} (hs : 0 < s) (P : List Triangle) (V : Set ℝ)
    (hc : clear P (2*s) s) (hv : Consecutive V 0 (2*s)) :
    Step ⟨front s,P,V⟩ ⟨knee s,(front s).park :: P,insert s V⟩ := by
  refine ⟨?_,?_,?_,?_,?_,(after_front s P V).symm⟩
  · dsimp [front, Triangle.orientedArea]
    nlinarith [sq_pos_of_pos hs]
  · apply Real.sqrt_lt_sqrt (by unfold lengthSq; positivity)
    dsimp [front, lengthSq]
    nlinarith [sq_pos_of_pos hs]
  · apply Real.sqrt_lt_sqrt (by unfold lengthSq; positivity)
    dsimp [front, lengthSq]
    nlinarith [sq_pos_of_pos hs]
  · intro T hT hp
    rw [mid_front] at hp
    have h := (hc T hT (s,0) hp).1 rfl
    change 2*s ≤ s at h
    linarith
  · exact CutLocation.top rfl rfl hv

private theorem second_cut {s : ℝ} (hs : 0 < s) (P : List Triangle) (V : Set ℝ)
    (hc : clear P s s) :
    Step ⟨knee s,P,V⟩ ⟨front (s/2),(knee s).park :: P,V⟩ := by
  refine ⟨?_,?_,?_,?_,?_,(after_knee hs P V).symm⟩
  · dsimp [knee, Triangle.orientedArea]
    nlinarith [sq_pos_of_pos hs]
  · apply Real.sqrt_lt_sqrt (by unfold lengthSq; positivity)
    dsimp [knee, lengthSq]
    nlinarith [sq_pos_of_pos hs]
  · apply Real.sqrt_lt_sqrt (by unfold lengthSq; positivity)
    dsimp [knee, lengthSq]
    nlinarith [sq_pos_of_pos hs]
  · intro T hT hp
    rw [mid_knee] at hp
    have h := (hc T hT (s/2,s/2) hp).2 rfl
    change s ≤ s/2 at h
    linarith
  · apply CutLocation.exterior rfl rfl
    rw [mid_knee]
    exact div_pos hs (by norm_num)

private theorem clear_after_front {s : ℝ} (hs : 0 < s) {P : List Triangle}
    (hc : clear P (2*s) s) : clear ((front s).park :: P) s s := by
  intro T hT p hp
  rcases List.mem_cons.mp hT with rfl | hT
  · have h := park_front_ge hs hp
    exact ⟨fun _ => h, fun _ => h⟩
  · obtain ⟨hx,hy⟩ := hc T hT p hp
    exact ⟨fun h => le_trans (by linarith) (hx h), hy⟩

private theorem clear_after_knee {s : ℝ} (hs : 0 < s) {P : List Triangle}
    (hc : clear P s s) : clear ((knee s).park :: P) (2*(s/2)) (s/2) := by
  intro T hT p hp
  rcases List.mem_cons.mp hT with rfl | hT
  · obtain ⟨hx,hxy⟩ := park_knee_bounds hs hp
    exact ⟨fun h => by linarith, fun _ => hx⟩
  · obtain ⟨hx,hy⟩ := hc T hT p hp
    exact ⟨fun h => by have := hx h; linarith, fun h => le_trans (by linarith) (hy h)⟩

private theorem insert_gap {s : ℝ} (hs : 0 < s) {V : Set ℝ}
    (hv : Consecutive V 0 (2*s)) : Consecutive (insert s V) 0 (2*(s/2)) := by
  obtain ⟨h0,_,_,hb⟩ := hv
  rw [show 2*(s/2) = s by ring]
  refine ⟨Set.mem_insert_of_mem s h0,Set.mem_insert s V,hs,?_⟩
  intro z hz hpos
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · rfl
  · exact le_trans (by linarith) (hb z hz hpos)

private theorem starting_front : starting = ⟨front 1,[],{0,2}⟩ := by
  norm_num [starting, front]

private theorem stage (n : ℕ) : ∃ (P : List Triangle) (V : Set ℝ),
    let s : ℝ := 1 / 2^n
    let M : State := ⟨front s,P,V⟩
    Relation.ReflTransGen Step starting M ∧ covered M = covered starting ∧
      Consecutive V 0 (2*s) ∧ clear P (2*s) s := by
  induction n with
  | zero =>
    refine ⟨[],{0,2},?_⟩
    dsimp
    rw [pow_zero, div_one, ← starting_front]
    refine ⟨.refl,rfl,?_,?_⟩
    · norm_num [Consecutive]
    · simp [clear]
  | succ n ih =>
    rcases ih with ⟨P,V,hr,hM,hv,hc⟩
    let s : ℝ := 1 / 2^n
    have hs : 0 < s := by dsimp [s]; positivity
    have ha := first_cut hs P V hc hv
    have hca := clear_after_front hs hc
    have hb := second_cut hs ((front s).park :: P) (insert s V) hca
    refine ⟨(knee s).park :: (front s).park :: P, insert s V,?_⟩
    dsimp
    rw [show (1:ℝ)/2^(n+1) = s/2 by simp [pow_succ, s, div_eq_mul_inv, mul_comm]]
    exact ⟨(hr.tail ha).tail hb,(step_covers hb).trans ((step_covers ha).trans hM),
      insert_gap hs hv,clear_after_knee hs hca⟩

private theorem corner_ratio_at_scale {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    cornerRatio (2*s) = 1/s := by
  have hleft : len (0,-2) (0,0) = 2 := by
    norm_num [len, lengthSq]
  have htop : len (0,0) (2*s,0) = 2*s := by
    unfold len lengthSq
    rw [show ((0:ℝ)-(2*s))^2+(0-0)^2 = (2*s)^2 by ring]
    rw [Real.sqrt_sq (by positivity)]
  rw [cornerRatio, hleft, htop, max_eq_left (by linarith), min_eq_right (by linarith)]
  field_simp

theorem answer : ∀ B : ℝ, ∃ M : State, ∃ x : ℝ,
    Relation.ReflTransGen Step starting M ∧ covered M = covered starting ∧
    (regions M).Pairwise separated ∧ Consecutive M.topVertices 0 x ∧ B < cornerRatio x := by
  intro B
  obtain ⟨n,hn⟩ := exists_nat_gt B
  have hpow : ∀ j : ℕ, (j : ℝ) + 1 ≤ 2^j := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ]
      have hj : (0:ℝ) ≤ j := by positivity
      linarith
  let s : ℝ := 1 / 2^n
  have hs : 0 < s := by dsimp [s]; positivity
  have hl : s ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by have := hpow n; linarith [Nat.cast_nonneg (α := ℝ) n])
  rcases stage n with ⟨P,V,hr,hM,hv,_⟩
  refine ⟨⟨front s,P,V⟩,2*s,hr,hM,partition_interiors hr,hv,?_⟩
  rw [corner_ratio_at_scale hs hl]
  have hrecip : 1/s = (2:ℝ)^n := by simp [s]
  rw [hrecip]
  linarith [hpow n]

end OMA.P_arxiv_2112_09888

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_09888.main :=
  OMA.P_arxiv_2112_09888.answer
