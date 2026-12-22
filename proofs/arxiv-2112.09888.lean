import OMAStatements.S_arxiv_2112_09888

open OMA.S_arxiv_2112_09888
open Set

namespace OMA.P_arxiv_2112_09888

lemma split_region (T : Triangle) : T.keep.region ∪ T.park.region = T.region := by
  ext p
  constructor
  · rintro (h | h)
    · obtain ⟨u,v,w,hu,hv,hw,hs,hx,hy⟩ := h
      refine ⟨u+w/2,w/2,v,by linarith,by linarith,hv,by linarith,?_,?_⟩
      · simp [Triangle.keep, mid] at hx
        rw [hx]
        ring
      · simp [Triangle.keep, mid] at hy
        rw [hy]
        ring
    · obtain ⟨u,v,w,hu,hv,hw,hs,hx,hy⟩ := h
      refine ⟨u/2,v+u/2,w,by linarith,by linarith,hw,by linarith,?_,?_⟩
      · simp [Triangle.park, mid] at hx
        rw [hx]
        ring
      · simp [Triangle.park, mid] at hy
        rw [hy]
        ring
  · rintro ⟨u,v,w,hu,hv,hw,hs,hx,hy⟩
    by_cases h : v ≤ u
    · left
      refine ⟨u-v,w,2*v,by linarith,hw,by linarith,by linarith,?_,?_⟩
      · simp [Triangle.keep, mid, hx]; ring
      · simp [Triangle.keep, mid, hy]; ring
    · right
      refine ⟨2*u,v-u,w,by linarith,by linarith,hw,by linarith,?_,?_⟩
      · simp [Triangle.park, mid, hx]; ring
      · simp [Triangle.park, mid, hy]; ring

lemma keep_sub (T : Triangle) : T.keep.region ⊆ T.region := by
  rw [← split_region T]; exact subset_union_left

lemma park_sub (T : Triangle) : T.park.region ⊆ T.region := by
  rw [← split_region T]; exact subset_union_right

lemma half_sep (A B : Set Point) (a b c : ℝ) (hab : 0 < a+b)
    (hA : ∀ p ∈ A, a*p.1+b*p.2 ≤ c)
    (hB : ∀ p ∈ B, c ≤ a*p.1+b*p.2) : separated A B := by
  rw [separated, Set.disjoint_left]
  intro p hp hq
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hnear : (p.1+e/2,p.2+e/2) ∈ Metric.ball p e := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq, Prod.fst, Prod.snd, add_sub_cancel_left]
    rw [abs_of_pos (by linarith : 0 < e/2)]
    exact ⟨by linarith, by linarith⟩
  have h1 := hA _ (interior_subset (hball hnear))
  have h2 := hB _ (interior_subset hq)
  have h3 := mul_pos hab he
  simp only [Prod.fst, Prod.snd] at h1
  nlinarith

lemma sep_inherit {A B C D : Set Point} (h : separated A B) (hC : C ⊆ A)
    (hD : D ⊆ B) : separated C D :=
  h.mono (interior_mono hC) (interior_mono hD)

lemma cut_cover (M : State) : covered (meshAfterCut M) = covered M := by
  classical
  ext p
  simp only [covered, meshAfterCut, Set.mem_union, Set.mem_setOf_eq, List.mem_cons]
  have h : p ∈ M.marked.keep.region ∪ M.marked.park.region ↔ p ∈ M.marked.region := by rw [split_region]
  rw [Set.mem_union] at h
  constructor
  · rintro (hs | hk | ⟨T, ht, hp⟩)
    · exact Or.inl hs
    · exact Or.inr (Or.inl (h.mp (Or.inl hk)))
    · rcases ht with rfl | ht
      · exact Or.inr (Or.inl (h.mp (Or.inr hp)))
      · exact Or.inr (Or.inr ⟨T,ht,hp⟩)
  · rintro (hs | hm | ⟨T,ht,hp⟩)
    · exact Or.inl hs
    · rcases h.mpr hm with hk | hp
      · exact Or.inr (Or.inl hk)
      · exact Or.inr (Or.inr ⟨_,Or.inl rfl,hp⟩)
    · exact Or.inr (Or.inr ⟨T,Or.inr ht,hp⟩)

lemma cut_pair (M : State) (h : (regions M).Pairwise separated)
    (hsep : separated M.marked.keep.region M.marked.park.region) :
    (regions (meshAfterCut M)).Pairwise separated := by
  classical
  simp only [regions, meshAfterCut, List.map_cons, List.pairwise_cons, List.mem_cons] at h ⊢
  obtain ⟨hs,hm,hu⟩ := h
  refine ⟨?_,?_,?_,hu⟩
  · intro A ha
    rcases ha with rfl | rfl | ha
    · exact sep_inherit (hs _ (Or.inl rfl)) (Subset.refl _) (keep_sub _)
    · exact sep_inherit (hs _ (Or.inl rfl)) (Subset.refl _) (park_sub _)
    · exact hs _ (Or.inr ha)
  · intro A ha
    rcases ha with rfl | ha
    · exact hsep
    · exact sep_inherit (hm A ha) (keep_sub _) (Subset.refl _)
  · intro A ha
    exact sep_inherit (hm A ha) (park_sub _) (Subset.refl _)

noncomputable def tri (t : ℝ) : Triangle := ⟨(0,0),(t,0),(t/2,t/2)⟩

lemma two_cuts (t : ℝ) (ht : 0 < t) (M : State) (hm : M.marked = tri t)
    (hg : Consecutive M.topVertices 0 t)
    (hold : ∀ T ∈ M.unmarked, ∀ p ∈ T.region, t ≤ p.1+p.2)
    (hp : (regions M).Pairwise separated) :
    ∃ N : State, Step M (meshAfterCut M) ∧ Step (meshAfterCut M) N ∧
      N.marked = tri (t/2) ∧ Consecutive N.topVertices 0 (t/2) ∧
      (∀ T ∈ N.unmarked, ∀ p ∈ T.region, t/2 ≤ p.1+p.2) ∧
      covered N = covered M ∧ (regions N).Pairwise separated := by
  classical
  have ht2 := sq_pos_of_pos ht
  have hstep : Step M (meshAfterCut M) := by
    refine ⟨?_,?_,?_,?_,?_,rfl⟩
    · rw [hm]; simp [tri, Triangle.orientedArea]; positivity
    · rw [hm]; apply Real.sqrt_lt_sqrt
      · simp [len, lengthSq, tri]; positivity
      · simp [len, lengthSq, tri]; nlinarith
    · rw [hm]; apply Real.sqrt_lt_sqrt
      · simp [len, lengthSq, tri]; positivity
      · simp [len, lengthSq, tri]; nlinarith
    · intro T hT hmem
      have hh := hold T hT _ hmem
      rw [hm] at hh
      simp [tri, mid] at hh
      linarith
    · apply CutLocation.top
      · simp [hm, tri]
      · simp [hm, tri]
      · simpa [hm, tri] using hg
  have hsep1 : separated M.marked.keep.region M.marked.park.region := by
    apply half_sep _ _ 1 0 (t/2) (by norm_num)
    · rw [hm]
      rintro p ⟨u,v,w,hu,hv,hw,hs,hx,hy⟩
      simp [tri, Triangle.keep, mid] at hx
      simp only [one_mul, zero_mul, add_zero]
      nlinarith [mul_nonneg hu ht.le]
    · rw [hm]
      rintro p ⟨u,v,w,hu,hv,hw,hs,hx,hy⟩
      simp [tri, Triangle.park, mid] at hx
      simp only [one_mul, zero_mul, add_zero]
      nlinarith [mul_nonneg hv ht.le]
  let M1 := meshAfterCut M
  have hm1 : M1.marked = ⟨(0,0),(t/2,t/2),(t/2,0)⟩ := by
    simp [M1, meshAfterCut, hm, tri, Triangle.keep, mid]
  have hu1 : M1.unmarked = M.marked.park :: M.unmarked := rfl
  have hs1 : M1.topVertices = insert (t/2) M.topVertices := by
    simp [M1, meshAfterCut, hm, tri, mid]
  have hstep1 : Step M1 (meshAfterCut M1) := by
    refine ⟨?_,?_,?_,?_,?_,rfl⟩
    · rw [hm1]; simp [Triangle.orientedArea]; positivity
    · rw [hm1]; apply Real.sqrt_lt_sqrt
      · simp [len, lengthSq]; positivity
      · simp [len, lengthSq]; nlinarith
    · rw [hm1]; apply Real.sqrt_lt_sqrt
      · simp [len, lengthSq]; positivity
      · simp [len, lengthSq]; nlinarith
    · intro T hT hmem
      rw [hu1, List.mem_cons] at hT
      rcases hT with rfl | hT
      · rw [hm, hm1] at hmem
        obtain ⟨u,v,w,hu,hv,hw,hs,hx,hy⟩ := hmem
        simp [tri, Triangle.park, mid] at hx
        nlinarith [mul_nonneg hv ht.le]
      · have hh := hold T hT _ hmem
        rw [hm1] at hh; simp [mid] at hh; linarith
    · apply CutLocation.exterior
      · simp [hm1]
      · simp [hm1]
      · simp [hm1, mid]; positivity
  have hsep2 : separated M1.marked.keep.region M1.marked.park.region := by
    apply half_sep _ _ 1 1 (t/2) (by norm_num)
    · rw [hm1]
      rintro p ⟨u,v,w,hu,hv,hw,hs,hx,hy⟩
      simp [Triangle.keep, mid] at hx hy
      simp only [one_mul]
      nlinarith [mul_nonneg hu ht.le]
    · rw [hm1]
      rintro p ⟨u,v,w,hu,hv,hw,hs,hx,hy⟩
      simp [Triangle.park, mid] at hx hy
      simp only [one_mul]
      nlinarith [mul_nonneg hv ht.le]
  refine ⟨meshAfterCut M1,hstep,hstep1,?_,?_,?_,?_,cut_pair M1 (cut_pair M hp hsep1) hsep2⟩
  · simp [meshAfterCut, hm1, Triangle.keep, mid, tri]
    <;> ring
  · have hnot : (mid M1.marked.a M1.marked.b).2 ≠ 0 := by
      simp [hm1, mid]; linarith
    change Consecutive (if _ then _ else _) 0 (t/2)
    rw [if_neg hnot, hs1]
    obtain ⟨h0,htm,hlt,hbound⟩ := hg
    refine ⟨Or.inr h0,Or.inl rfl,by linarith,?_⟩
    intro z hz hzpos
    rcases hz with rfl | hz
    · rfl
    · have := hbound z hz hzpos
      linarith
  · intro T hT p hmem
    change T ∈ M1.marked.park :: M1.unmarked at hT
    rw [List.mem_cons, hu1, List.mem_cons] at hT
    rcases hT with rfl | rfl | hT
    · rw [hm1] at hmem
      obtain ⟨u,v,w,hu,hv,hw,hs,hx,hy⟩ := hmem
      simp [Triangle.park, mid] at hx hy
      nlinarith [mul_nonneg hv ht.le]
    · rw [hm] at hmem
      obtain ⟨u,v,w,hu,hv,hw,hs,hx,hy⟩ := hmem
      simp [Triangle.park, mid, tri] at hx hy
      nlinarith [mul_nonneg hv ht.le,mul_nonneg hw ht.le]
    · have := hold T hT p hmem
      linarith
  · exact (cut_cover M1).trans (cut_cover M)

lemma iterate (n : ℕ) : ∃ M : State,
    Relation.ReflTransGen Step starting M ∧
    M.marked = tri (2 / (2:ℝ)^n) ∧
    Consecutive M.topVertices 0 (2 / (2:ℝ)^n) ∧
    (∀ T ∈ M.unmarked, ∀ p ∈ T.region, 2 / (2:ℝ)^n ≤ p.1+p.2) ∧
    covered M = covered starting ∧ (regions M).Pairwise separated := by
  induction n with
  | zero =>
    refine ⟨starting,Relation.ReflTransGen.refl,?_,?_,?_,rfl,?_⟩
    · norm_num [starting, tri]
    · norm_num [Consecutive,starting]
    · simp [starting]
    · simp only [regions,starting,List.map_nil,List.pairwise_cons,List.mem_singleton,List.Pairwise.nil,
        List.not_mem_nil,false_implies,implies_true,and_true]
      intro A hA
      subst A
      apply half_sep _ _ 0 1 0 (by norm_num)
      · intro p hp
        simpa using (show 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ -2 ≤ p.2 ∧ p.2 ≤ 0 from hp).2.2.2
      · rintro p ⟨u,v,w,hu,hv,hw,hs,hx,hy⟩
        norm_num at hy ⊢
        linarith
  | succ n ih =>
    obtain ⟨M,hr,hm,hg,ho,hc,hp⟩ := ih
    have ht : 0 < 2 / (2:ℝ)^n := by positivity
    obtain ⟨N,h1,h2,hn,hgn,hon,hcn,hpn⟩ := two_cuts _ ht M hm hg ho hp
    have he : 2 / (2:ℝ)^(n+1) = (2 / (2:ℝ)^n)/2 := by rw [pow_succ]; ring
    rw [he]
    exact ⟨N,(hr.tail h1).tail h2,hn,hgn,hon,hcn.trans hc,hpn⟩

end OMA.P_arxiv_2112_09888

open OMA.P_arxiv_2112_09888

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_09888.main := by
  intro B
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt B (by norm_num : (1:ℝ) < 2)
  obtain ⟨M,hr,hm,hg,ho,hc,hp⟩ := iterate n
  let x : ℝ := 2 / (2:ℝ)^n
  have hx : 0 < x := by dsimp [x]; positivity
  have hpow : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num) 
  have hx2 : x ≤ 2 := by
    dsimp [x]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  refine ⟨M,x,hr,hc,hp,hg,?_⟩
  have hlen1 : len (0,-2) (0,0) = 2 := by norm_num [len,lengthSq]
  have hlen2 : len (0,0) (x,0) = x := by
    simp [len,lengthSq,Real.sqrt_sq_eq_abs,abs_of_pos hx]
  rw [cornerRatio,hlen1,hlen2,max_eq_left hx2,min_eq_right hx2]
  have he : 2 / x = (2:ℝ)^n := by dsimp [x]; field_simp
  rwa [he]
