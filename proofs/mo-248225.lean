import OMAStatements.S_mo_248225

open Set Finset
open OMA.S_mo_248225

namespace OMA

noncomputable def xy (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
@[simp] lemma xy_zero (x y : ℝ) : xy x y 0 = x := rfl
@[simp] lemma xy_one (x y : ℝ) : xy x y 1 = y := rfl
noncomputable def coord (i : Fin 2) : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
@[simp] lemma coord_apply (i : Fin 2) (p : Plane) : coord i p = p i := rfl

lemma level_line (f : Plane →L[ℝ] ℝ) (hf : f ≠ 0) (r : ℝ) :
    ∃ L : AffineSubspace ℝ Plane, Module.finrank ℝ L.direction = 1 ∧
      ∀ p : Plane, p ∈ L ↔ f p = r := by
  have hft : Function.Surjective f := by
    obtain ⟨p, hp⟩ : ∃ p, f p ≠ 0 := by
      by_contra! h
      exact hf (ContinuousLinearMap.ext h)
    intro y
    refine ⟨(y / f p) • p, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hp]
  obtain ⟨p, hp⟩ := hft r
  let g := f.toLinearMap
  refine ⟨AffineSubspace.mk' p g.ker, ?_, ?_⟩
  · have he : Module.finrank ℝ Plane = 2 := by
      rw [(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toLinearEquiv.finrank_eq,
        Module.finrank_pi, Fintype.card_fin]
    have h := g.finrank_range_add_finrank_ker
    have hg : g.range = ⊤ := LinearMap.range_eq_top.mpr hft
    rw [hg, finrank_top, Module.finrank_self, he] at h
    rw [AffineSubspace.direction_mk']
    omega
  · intro z
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker]
    change f (z - p) = 0 ↔ f z = r
    rw [map_sub, hp, sub_eq_zero]

lemma coord_ne (i : Fin 2) : coord i ≠ 0 := by
  intro h
  have hh := congrArg (fun f : Plane →L[ℝ] ℝ => f (xy 1 1)) h
  fin_cases i <;> simp at hh

lemma card_cover_fibers {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (s : Finset ι) (t : Finset β) (R : ι → β → Prop) [DecidableRel R] (m : ℕ)
    (hs : ∀ i ∈ s, ∃ j ∈ t, R i j)
    (ht : ∀ j ∈ t, (s.filter (fun i => R i j)).card ≤ m) : s.card ≤ t.card * m := by
  have hh : s ⊆ t.biUnion (fun j => s.filter (fun i => R i j)) := by
    intro i hi
    obtain ⟨j, hj, hr⟩ := hs i hi
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hi, hr⟩⟩
  calc
    s.card ≤ _ := Finset.card_le_card hh
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ t, m := Finset.sum_le_sum ht
    _ = _ := by simp

lemma lm_eval (f : Plane →L[ℝ] ℝ) (a b : Plane) (t : ℝ) :
    f (AffineMap.lineMap a b t) = (1-t) * f a + t * f b := by
  simp [AffineMap.lineMap_apply_module, smul_eq_mul]

lemma lm_coord (a b : Plane) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b t) i = (1-t) * a i + t * b i := lm_eval (coord i) a b t

lemma level_between (f : Plane →L[ℝ] ℝ) (a b : Plane) {r : ℝ}
    (ha : f a ≤ r) (hb : r ≤ f b) : ∃ z ∈ segment ℝ a b, f z = r := by
  by_cases he : f a = f b
  · exact ⟨a, left_mem_segment ℝ a b, by linarith⟩
  have hp : 0 < f b - f a := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) he)
  let t := (r - f a) / (f b - f a)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ha) hp.le, (div_le_iff₀ hp).2 (by linarith)⟩
  refine ⟨AffineMap.lineMap a b t, ?_, ?_⟩
  · rw [segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  · rw [lm_eval]
    have hh : t * (f b - f a) = r - f a := div_mul_cancel₀ _ (ne_of_gt hp)
    linarith only [hh]

noncomputable def cloud {ι : Type*} (s : Finset ι) (a : ι → Plane) : Set Plane :=
  convexHull ℝ (a '' (s : Set ι))

lemma cloud_mem {ι : Type*} {s : Finset ι} {a : ι → Plane} {i : ι} (hi : i ∈ s) :
    a i ∈ cloud s a := subset_convexHull ℝ _ ⟨i, hi, rfl⟩

lemma cloud_le {ι : Type*} {s : Finset ι} {a : ι → Plane} {A : Set Plane}
    (hA : Convex ℝ A) (ha : ∀ i ∈ s, a i ∈ A) : cloud s a ⊆ A := by
  apply convexHull_min _ hA
  rintro _ ⟨i, hi, rfl⟩
  exact ha i hi

lemma half_cloud_disjoint {ι : Type*} (s : Finset ι) (a b : ι → Plane)
    (A B : Set Plane) (hA : Convex ℝ A) (hB : Convex ℝ B)
    (ha : ∀ i ∈ s, a i ∈ A) (hb : ∀ i ∈ s, b i ∈ B)
    (z : Plane) (hz : z ∈ A ∩ B) (f : Plane →L[ℝ] ℝ)
    (hside : ∀ i ∈ s, f (a i) ≤ f z)
    (hn : ∀ i ∈ s, ∀ w ∈ A ∩ B, f w ≠ f (a i)) :
    Disjoint (cloud s a) (cloud s b) := by
  classical
  rw [Set.disjoint_left]
  intro w hwa hwb
  have hne : s.Nonempty := by
    by_contra! he
    simp [he, cloud] at hwa
  obtain ⟨i, hi, him⟩ := Finset.exists_max_image s (fun j => f (a j)) hne
  have hw : f w ≤ f (a i) :=
    cloud_le (s := s) (a := a) (convex_halfSpace_le f.toLinearMap.isLinear (f (a i)))
      (fun j hj => him j hj) hwa
  have hzw : segment ℝ w z ⊆ A ∩ B :=
    (hA.inter hB).segment_subset ⟨cloud_le hA ha hwa, cloud_le hB hb hwb⟩ hz
  obtain ⟨u, hu, heu⟩ := level_between f w z hw (hside i hi)
  exact hn i hi u (hzw hu) heu

lemma gap_bound {ι : Type*} (s : Finset ι) (a b : ι → Plane)
    (A B : Set Plane) (hA : Convex ℝ A) (hB : Convex ℝ B)
    (ha : ∀ i ∈ s, a i ∈ A) (hb : ∀ i ∈ s, b i ∈ B)
    (hn : ∀ i ∈ s, ∀ w ∈ A ∩ B, w 0 ≠ a i 0) (m : ℕ)
    (hm : ∀ (t : Finset ι), t ⊆ s → ∀ L : AffineSubspace ℝ Plane,
      Module.finrank ℝ L.direction = 1 →
      (∀ i ∈ t, ∃ p ∈ openSegment ℝ (a i) (b i), p ∈ L) → t.card ≤ m) :
    s.card ≤ 2*m := by
  classical
  have bound (t : Finset ι) (ht : t ⊆ s) (hd : Disjoint (cloud t a) (cloud t b)) :
      t.card ≤ m := by
    by_cases he : t.Nonempty
    · obtain ⟨f, u, v, hfa, huv, hfb⟩ := geometric_hahn_banach_compact_closed
        (convex_convexHull ℝ _) ((t.finite_toSet.image a).isCompact_convexHull ℝ)
        (convex_convexHull ℝ _) ((t.finite_toSet.image b).isCompact_convexHull ℝ).isClosed hd
      obtain ⟨j, hj⟩ := he
      have hf : f ≠ 0 := by
        intro hf
        have h1 := hfa (a j) (cloud_mem hj)
        have h2 := hfb (b j) (cloud_mem hj)
        rw [hf] at h1 h2
        simp only [zero_apply] at h1 h2
        linarith
      obtain ⟨L, hL, hiff⟩ := level_line f hf u
      apply hm t ht L hL
      intro i hi
      have h1 := hfa (a i) (cloud_mem hi)
      have h2 := hfb (b i) (cloud_mem hi)
      let c := (u - f (a i)) / (f (b i) - f (a i))
      have hden : 0 < f (b i) - f (a i) := by linarith
      have hc : c ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith) hden, (div_lt_iff₀ hden).2 (by linarith)⟩
      refine ⟨AffineMap.lineMap (a i) (b i) c, ?_, (hiff _).2 ?_⟩
      · rw [openSegment_eq_image_lineMap]
        exact ⟨c, hc, rfl⟩
      · rw [lm_eval]
        have h := div_mul_cancel₀ (u - f (a i)) (ne_of_gt hden)
        change c * (f (b i) - f (a i)) = u - f (a i) at h
        linarith only [h]
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  by_cases hd : Disjoint A B
  · have h := bound s (fun _ h => h) (hd.mono (cloud_le hA ha) (cloud_le hB hb))
    omega
  · rw [Set.not_disjoint_iff] at hd
    obtain ⟨z, hzA, hzB⟩ := hd
    let l := s.filter (fun i => a i 0 ≤ z 0)
    let r := s.filter (fun i => ¬ a i 0 ≤ z 0)
    have hl : l ⊆ s := Finset.filter_subset _ _
    have hr : r ⊆ s := Finset.filter_subset _ _
    have h (t : Finset ι) (ht : t ⊆ s) (f : Plane →L[ℝ] ℝ)
        (hs : ∀ i ∈ t, f (a i) ≤ f z)
        (hf : ∀ p q, f p = f q → p 0 = q 0) : t.card ≤ m :=
      bound t ht (half_cloud_disjoint t a b A B hA hB
        (fun i hi => ha i (ht hi)) (fun i hi => hb i (ht hi)) z ⟨hzA,hzB⟩ f hs
        (fun i hi w hw h => hn i (ht hi) w hw (hf w (a i) h)))
    have hleft := h l hl (coord 0) (fun i hi => (Finset.mem_filter.mp hi).2) (fun _ _ h => h)
    have hright := h r hr (-coord 0)
      (fun i hi => by simpa using (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2)))
      (fun p q hh => by simpa using hh)
    have he : l.card + r.card = s.card := Finset.card_filter_add_card_filter_not _
    omega

lemma same_col {a b z : Plane} (h : z ∈ segment ℝ a b) (he : a 0 = b 0) : z 0 = a 0 := by
  rw [segment_eq_image_lineMap] at h
  obtain ⟨t, ht, rfl⟩ := h
  rw [lm_coord, ← he]
  ring

lemma plane_ext (p q : Plane) (hx : p 0 = q 0) (hy : p 1 = q 1) : p = q := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> assumption

noncomputable def edge (y : ℝ) : Set Plane := segment ℝ (xy 0 y) (xy 1 y)

lemma edge_y {y : ℝ} {p : Plane} (hp : p ∈ edge y) : p 1 = y := by
  rw [edge, segment_eq_image_lineMap] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  rw [lm_coord, xy_one, xy_one]
  ring

lemma xy_mem_edge {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : xy x y ∈ edge y := by
  rw [edge, segment_eq_image_lineMap]
  refine ⟨x, hx, plane_ext _ _ ?_ ?_⟩ <;> simp [lm_coord]
  ring

lemma edge_cv (y : ℝ) : Convex ℝ (edge y) := by
  rw [edge, ← convexHull_pair]
  exact convex_convexHull ℝ _

lemma edge_cp (y : ℝ) : IsCompact (edge y) := by
  rw [edge, ← convexHull_pair]
  exact (Set.finite_singleton _ |>.insert _).isCompact_convexHull ℝ

lemma best_below (D : Finset (Set Plane)) (q p₀ : Plane) (f : Plane →L[ℝ] ℝ)
    (hf : ∀ p z, p 0 = z 0 → f p = f z → p = z)
    (hc : ∀ A ∈ D, Convex ℝ A ∧ IsCompact A) (hq : ∀ A ∈ D, q ∉ A)
    (hp : ∃ A ∈ D, p₀ ∈ A) (hp0 : p₀ 0 = q 0) (hp1 : f p₀ ≤ f q) :
    ∃ A ∈ D, ∃ a ∈ A, a 0 = q 0 ∧ f p₀ ≤ f a ∧ f a < f q ∧
      (∀ p ∈ A, p 0 = q 0 → f p ≤ f a) ∧
      (∀ Q ∈ D, ∀ p ∈ Q, p 0 = q 0 → f p ≤ f q → f p ≤ f a) := by
  classical
  let U : Set Plane := ⋃ A ∈ (D : Set (Set Plane)), A
  have hU : IsCompact U := D.finite_toSet.isCompact_biUnion (fun A hA => (hc A hA).2)
  let T := U ∩ {p : Plane | p 0 = q 0} ∩ {p : Plane | f p ≤ f q}
  have hcp : IsCompact T :=
    (hU.inter_right (isClosed_eq (coord 0).continuous continuous_const)).inter_right
      (isClosed_le f.continuous continuous_const)
  obtain ⟨A₀,hA₀,hp₀⟩ := hp
  have h0 : p₀ ∈ T := ⟨⟨Set.mem_iUnion₂.mpr ⟨A₀,hA₀,hp₀⟩,hp0⟩,hp1⟩
  obtain ⟨a, ⟨⟨haU,ha0⟩,ha1⟩, ham⟩ := hcp.exists_isMaxOn ⟨p₀,h0⟩ f.continuous.continuousOn
  obtain ⟨A,hA,ha⟩ := Set.mem_iUnion₂.mp haU
  have halt : f a < f q := lt_of_le_of_ne ha1 (fun he => hq A hA (hf a q ha0 he ▸ ha))
  have big (Q : Set Plane) (hQ : Q ∈ D) (p : Plane) (hp : p ∈ Q)
      (hp0 : p 0 = q 0) (hp1 : f p ≤ f q) : f p ≤ f a :=
    ham (show p ∈ T from ⟨⟨Set.mem_iUnion₂.mpr ⟨Q,hQ,hp⟩, hp0⟩, hp1⟩)
  refine ⟨A,hA,a,ha,ha0,ham h0,halt,?_,big⟩
  intro p hp hpx
  apply big A hA p hp hpx
  by_contra! h
  obtain ⟨z,hz,hzf⟩ := level_between f a p halt.le h.le
  have hzq := hf z q ((same_col hz (ha0.trans hpx.symm)).trans ha0) hzf
  exact hq A hA (hzq ▸ (hc A hA).1.segment_subset ha hp hz)

structure ColumnGap (D : Finset (Set Plane)) (q : Plane) (A B : Set Plane) (a b : Plane) : Prop where
  a_mem : a ∈ A
  b_mem : b ∈ B
  ax : a 0 = q 0
  bx : b 0 = q 0
  above_zero : 0 ≤ a 1
  below_one : b 1 ≤ 1
  lt : a 1 < b 1
  a_top : ∀ p ∈ A, p 0 = q 0 → p 1 ≤ a 1
  b_bottom : ∀ p ∈ B, p 0 = q 0 → b 1 ≤ p 1
  avoids : ∀ p : Plane, p 0 = q 0 → a 1 < p 1 → p 1 < b 1 → ∀ Q ∈ D, p ∉ Q

lemma insert_edge_cv (D : Finset (Set Plane)) (h : ∀ A ∈ D, Convex ℝ A ∧ IsCompact A)
    {y : ℝ} {A : Set Plane} {d : DecidableEq (Set Plane)} (ha : A ∈ insert (edge y) D) :
    Convex ℝ A ∧ IsCompact A := by
  rcases Finset.mem_insert.mp ha with rfl|ha
  · exact ⟨edge_cv y, edge_cp y⟩
  · exact h A ha

lemma make_gap (D : Finset (Set Plane)) (q : Plane)
    (hc : ∀ A ∈ D, Convex ℝ A ∧ IsCompact A) (hq : ∀ A ∈ D, q ∉ A)
    (hx : q 0 ∈ Set.Icc (0 : ℝ) 1) (hy : q 1 ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ A B : Set Plane, (A = edge 0 ∨ A ∈ D) ∧ (B = edge 1 ∨ B ∈ D) ∧
      ∃ a b, ColumnGap D q A B a b := by
  classical
  have not_edge (y : ℝ) (h : q 1 ≠ y) : ∀ A ∈ insert (edge y) D, q ∉ A := by
    intro A hA
    rcases Finset.mem_insert.mp hA with rfl|hA
    · exact fun hn => h (edge_y hn)
    · exact hq A hA
  obtain ⟨A,hA,a,ha,hax,haz,haq,hat,haall⟩ := best_below (insert (edge 0) D) q (xy (q 0) 0)
    (coord 1) plane_ext (fun A hA => insert_edge_cv D hc hA) (not_edge 0 hy.1.ne')
    ⟨edge 0, Finset.mem_insert_self _ _, xy_mem_edge hx⟩ (xy_zero _ _) (by simpa using hy.1.le)
  obtain ⟨B,hB,b,hb,hbx,hbo,hbq,hbt,hball⟩ := best_below (insert (edge 1) D) q (xy (q 0) 1)
    (-coord 1) (fun p z hx hy => plane_ext p z hx (by simpa using hy))
    (fun A hA => insert_edge_cv D hc hA) (not_edge 1 hy.2.ne)
    ⟨edge 1, Finset.mem_insert_self _ _, xy_mem_edge hx⟩ (xy_zero _ _) (by simpa using hy.2.le)
  simp only [coord_apply, xy_one, neg_apply, neg_le_neg_iff, neg_lt_neg_iff] at *
  refine ⟨A,B,Finset.mem_insert.mp hA,Finset.mem_insert.mp hB,a,b,
    ⟨ha,hb,hax,hbx,haz,hbo,haq.trans hbq,hat,hbt,?_⟩⟩
  intro p hp hp1 hp2 Q hQ h
  rcases le_total (p 1) (q 1) with hle|hle
  · exact hp1.not_ge (haall Q (Finset.mem_insert_of_mem hQ) p h hp hle)
  · exact hp2.not_ge (hball Q (Finset.mem_insert_of_mem hQ) p h hp hle)

lemma gap_point {D : Finset (Set Plane)} {q a b p : Plane} {A B : Set Plane}
    (hg : ColumnGap D q A B a b) (hx : q 0 ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ openSegment ℝ a b) : p 0 = q 0 ∧ p ∈ unitSquare ∧ ∀ Q ∈ D, p ∉ Q := by
  have hpx := (same_col (openSegment_subset_segment ℝ a b hp) (hg.ax.trans hg.bx.symm)).trans hg.ax
  rw [openSegment_eq_image_lineMap] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  have h₁ : a 1 < (AffineMap.lineMap a b t) 1 := by
    rw [lm_coord]
    nlinarith only [mul_pos ht.1 (sub_pos.mpr hg.lt)]
  have h₂ : (AffineMap.lineMap a b t) 1 < b 1 := by
    rw [lm_coord]
    nlinarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hg.lt)]
  refine ⟨hpx, ?_, hg.avoids _ hpx h₁ h₂⟩
  intro i
  fin_cases i
  · change (AffineMap.lineMap a b t) 0 ∈ Set.Icc (0 : ℝ) 1
    rwa [hpx]
  · exact ⟨hg.above_zero.trans h₁.le, h₂.le.trans hg.below_one⟩

def downSet (A : Set Plane) (f : Plane →L[ℝ] ℝ) : Set Plane :=
  {p | ∃ u ∈ A, u 0 = p 0 ∧ f p ≤ f u}

lemma downSet_convex {A : Set Plane} (hA : Convex ℝ A) (f : Plane →L[ℝ] ℝ) :
    Convex ℝ (downSet A f) := by
  intro x hx y hy c d hc hd hsum
  obtain ⟨u,hu,hux,hfu⟩ := hx
  obtain ⟨v,hv,hvy,hfv⟩ := hy
  refine ⟨c • u + d • v, hA hu hv hc hd hsum, ?_, ?_⟩
  · change coord 0 (c • u + d • v) = coord 0 (c • x + d • y)
    simp only [map_add, map_smul, smul_eq_mul, coord_apply, hux, hvy]
  · simp only [map_add, map_smul, smul_eq_mul]
    gcongr

noncomputable def colHits (C : Finset (Set Plane)) (x : ℝ) : Finset (Set Plane) := by
  classical
  exact C.filter (fun P => ∃ p ∈ P, p 0 = x)

lemma mem_colHits {C : Finset (Set Plane)} {x : ℝ} {P : Set Plane} :
    P ∈ colHits C x ↔ P ∈ C ∧ ∃ p ∈ P, p 0 = x := by
  classical
  exact Finset.mem_filter

noncomputable def meets (C : Finset (Set Plane)) (L : AffineSubspace ℝ Plane) : Finset (Set Plane) := by
  classical
  exact C.filter (fun P => (P ∩ (L : Set Plane)).Nonempty)

lemma mem_meets {C : Finset (Set Plane)} {L : AffineSubspace ℝ Plane} {P : Set Plane} :
    P ∈ meets C L ↔ P ∈ C ∧ (P ∩ (L : Set Plane)).Nonempty := by
  classical
  exact Finset.mem_filter

lemma meets_card (C : Finset (Set Plane)) (L : AffineSubspace ℝ Plane) :
    (meets C L).card = lineCount C L := rfl

lemma core_count (k m : ℕ) (C D S : Finset (Set Plane)) (w : Set Plane → Plane)
    (hc : ∀ A ∈ D, Convex ℝ A ∧ IsCompact A)
    (hs : ∀ P ∈ S, w P 0 ∈ Set.Icc (0 : ℝ) 1 ∧ w P 1 ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ Q ∈ D, w P ∉ Q)
    (hcover : ∀ p ∈ unitSquare, ∃ Q ∈ C, p ∈ Q)
    (hk : ∀ L : AffineSubspace ℝ Plane, Module.finrank ℝ L.direction = 1 → lineCount C L ≤ k)
    (hm : ∀ Q ∈ C, Q ∉ D → (S.filter (fun P => Q ∈ colHits C (w P 0))).card ≤ m) :
    S.card ≤ (D.card+1)*(D.card+1)*(2*(k*m)) := by
  classical
  let U := insert (edge 0) D
  let V := insert (edge 1) D
  let R (P : Set Plane) (j : Set Plane × Set Plane) := ∃ a b, ColumnGap D (w P) j.1 j.2 a b
  have htotal : ∀ P ∈ S, ∃ j ∈ U ×ˢ V, R P j := by
    intro P hP
    obtain ⟨hx,hy,hn⟩ := hs P hP
    obtain ⟨A,B,hA,hB,ha⟩ := make_gap D (w P) hc hn hx hy
    exact ⟨(A,B), Finset.mem_product.mpr ⟨Finset.mem_insert.mpr hA, Finset.mem_insert.mpr hB⟩, ha⟩
  have hbnd : S.card ≤ (U ×ˢ V).card * (2*(k*m)) := by
    apply card_cover_fibers S (U ×ˢ V) R _ htotal
    rintro ⟨A,B⟩ hj
    let s := S.filter (fun P => R P (A,B))
    have hss : s ⊆ S := Finset.filter_subset _ _
    have hgap : ∀ P, ∃ a b, P ∈ s → ColumnGap D (w P) A B a b := by
      intro P
      by_cases hp : P ∈ s
      · obtain ⟨a,b,h⟩ := (Finset.mem_filter.mp hp).2
        exact ⟨a,b,fun _ => h⟩
      · exact ⟨0,0,fun hn => (hp hn).elim⟩
    choose a b hab using hgap
    have hA := (insert_edge_cv D hc (Finset.mem_product.mp hj).1).1
    have hB := (insert_edge_cv D hc (Finset.mem_product.mp hj).2).1
    refine gap_bound s a b (downSet A (coord 1)) (downSet B (-coord 1))
      (downSet_convex hA _) (downSet_convex hB _) ?_ ?_ ?_ (k*m) ?_
    · intro P hP
      exact ⟨a P, (hab P hP).a_mem, rfl, le_rfl⟩
    · intro P hP
      exact ⟨b P, (hab P hP).b_mem, rfl, le_rfl⟩
    · intro P hP p hp he
      have hg := hab P hP
      obtain ⟨⟨u,hu,hup,hu1⟩,⟨v,hv,hvp,hv1⟩⟩ := hp
      have h1 := hg.a_top u hu (hup.trans (he.trans hg.ax))
      have h2 := hg.b_bottom v hv (hvp.trans (he.trans hg.ax))
      change p 1 ≤ u 1 at hu1
      have hvv : v 1 ≤ p 1 := by simpa using hv1
      exact hg.lt.not_ge (h2.trans (hvv.trans (hu1.trans h1)))
    · intro t ht L hL hhit
      have hM : (meets C L).card ≤ k := (meets_card C L).trans_le (hk L hL)
      apply le_trans _ (Nat.mul_le_mul_right m hM)
      apply card_cover_fibers t (meets C L) (fun P Q => Q ∉ D ∧ Q ∈ colHits C (w P 0)) m
      · intro P hP
        obtain ⟨p,hp,hpl⟩ := hhit P hP
        obtain ⟨hpx,hps,hpn⟩ := gap_point (hab P (ht hP)) (hs P (hss (ht hP))).1 hp
        obtain ⟨Q,hQ,hpQ⟩ := hcover p hps
        exact ⟨Q, mem_meets.mpr ⟨hQ,p,hpQ,hpl⟩, fun h => hpn Q h hpQ,
          mem_colHits.mpr ⟨hQ,p,hpQ,hpx⟩⟩
      · intro Q hQ
        by_cases hd : Q ∈ D
        · simp [hd]
        · refine le_trans (Finset.card_le_card ?_) (hm Q (mem_meets.mp hQ).1 hd)
          intro P hP
          obtain ⟨hPt,_,hcol⟩ := Finset.mem_filter.mp hP
          exact Finset.mem_filter.mpr ⟨hss (ht hPt),hcol⟩
  rw [Finset.card_product] at hbnd
  exact hbnd.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Finset.card_insert_le _ _) (Finset.card_insert_le _ _)))

def cap (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => (k+1)*(k+1)*(2*(k*(cap k r+1)))

lemma interior_count (k r : ℕ) (C D S : Finset (Set Plane)) (w : Set Plane → Plane)
    (hc : ∀ A ∈ C, Convex ℝ A ∧ IsCompact A)
    (hw : ∀ P ∈ C, w P ∈ unitSquare ∧ w P ∈ P ∧ ∀ Q ∈ C, Q ≠ P → w P ∉ Q)
    (hcover : ∀ p ∈ unitSquare, ∃ Q ∈ C, p ∈ Q)
    (hk : ∀ L : AffineSubspace ℝ Plane, Module.finrank ℝ L.direction = 1 → lineCount C L ≤ k)
    (hD : D ⊆ C) (hS : S ⊆ C) (hd : Disjoint S D) (hdim : D.card + r ≤ k)
    (hy : ∀ P ∈ S, w P 1 ∈ Set.Ioo (0 : ℝ) 1)
    (hr : ∀ P ∈ S, ((colHits C (w P 0)) \ D).card ≤ r) : S.card ≤ cap k r := by
  classical
  induction r generalizing D S with
  | zero =>
      apply Nat.le_of_eq
      change S.card = 0
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro P hP
      have hmem : P ∈ colHits C (w P 0) \ D :=
        Finset.mem_sdiff.mpr ⟨mem_colHits.mpr ⟨hS hP,w P,(hw P (hS hP)).2.1,rfl⟩,
          fun h => Finset.disjoint_left.mp hd hP h⟩
      have hpos := Finset.card_pos.mpr ⟨P, hmem⟩
      have hn := hr P hP
      omega
  | succ r ih =>
      have hlim (Q : Set Plane) (hQ : Q ∈ C) (hn : Q ∉ D) :
          (S.filter (fun P => Q ∈ colHits C (w P 0))).card ≤ cap k r + 1 := by
        let T := S.filter (fun P => Q ∈ colHits C (w P 0))
        let T' := T.erase Q
        have hTS : T' ⊆ S := (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
        have hh : T'.card ≤ cap k r := by
          apply ih (insert Q D) T'
          · intro A hA
            rcases Finset.mem_insert.mp hA with rfl|h
            · exact hQ
            · exact hD h
          · exact hTS.trans hS
          · rw [Finset.disjoint_left]
            intro P hp hpd
            rcases Finset.mem_insert.mp hpd with he|he
            · exact (Finset.mem_erase.mp hp).1 he
            · exact Finset.disjoint_left.mp hd (hTS hp) he
          · rw [Finset.card_insert_of_notMem hn]
            omega
          · exact fun P hP => hy P (hTS hP)
          · intro P hP
            rw [Finset.sdiff_insert]
            have hM := (Finset.mem_filter.mp (Finset.mem_erase.mp hP).2).2
            rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hM, hn⟩)]
            have hprev := hr P (hTS hP)
            omega
        change T.card ≤ cap k r + 1
        by_cases h : Q ∈ T
        · have he : T'.card = T.card - 1 := Finset.card_erase_of_mem h
          rw [he] at hh
          omega
        · have he : T' = T := Finset.erase_eq_of_notMem h
          rw [he] at hh
          omega
      have h := core_count k (cap k r + 1) C D S w (fun A hA => hc A (hD hA))
        (fun P hP => ⟨(hw P (hS hP)).1 0, hy P hP, fun Q hQ =>
          (hw P (hS hP)).2.2 Q (hD hQ) (fun he => Finset.disjoint_left.mp hd hP (he ▸ hQ))⟩)
        hcover hk hlim
      have hd' : D.card + 1 ≤ k+1 := by omega
      exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hd' hd'))

end OMA

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_248225.main := by
  classical
  intro k
  refine ⟨OMA.cap k k + 2*k, ?_⟩
  intro C hpoly hcover hmin hk
  have hc : ∀ A ∈ C, Convex ℝ A ∧ IsCompact A := by
    intro A hA
    obtain ⟨_,V,rfl⟩ := hpoly A hA
    exact ⟨convex_convexHull ℝ _, V.finite_toSet.isCompact_convexHull ℝ⟩
  have hw₀ : ∀ P : Set Plane, ∃ p : Plane, P ∈ C →
      p ∈ unitSquare ∧ p ∈ P ∧ ∀ Q ∈ C, Q ≠ P → p ∉ Q := by
    intro P
    by_cases hP : P ∈ C
    · obtain ⟨p,h⟩ := hmin P hP
      exact ⟨p,fun _ => h⟩
    · exact ⟨0,fun h => (hP h).elim⟩
  choose w hw using hw₀
  let S := C.filter (fun P => w P 1 ∈ Set.Ioo (0 : ℝ) 1)
  have hs : S.card ≤ OMA.cap k k := by
    apply OMA.interior_count k k C ∅ S w hc hw hcover hk
    · exact Finset.empty_subset _
    · exact Finset.filter_subset _ _
    · simp
    · simp
    · exact fun P hP => (Finset.mem_filter.mp hP).2
    · intro P hP
      rw [Finset.sdiff_empty]
      obtain ⟨L,hL,h⟩ := OMA.level_line (OMA.coord 0) (OMA.coord_ne 0) (w P 0)
      refine (Finset.card_le_card (t := OMA.meets C L) ?_).trans ((OMA.meets_card C L).trans_le (hk L hL))
      intro Q hQ
      obtain ⟨hQC,p,hp,he⟩ := OMA.mem_colHits.mp hQ
      exact OMA.mem_meets.mpr ⟨hQC,p,hp,(h p).mpr he⟩
  obtain ⟨L₀,hL₀,h₀⟩ := OMA.level_line (OMA.coord 1) (OMA.coord_ne 1) 0
  obtain ⟨L₁,hL₁,h₁⟩ := OMA.level_line (OMA.coord 1) (OMA.coord_ne 1) 1
  have hsub : C ⊆ (S ∪ OMA.meets C L₀) ∪ OMA.meets C L₁ := by
    intro P hP
    have hp := hw P hP
    have hpy := hp.1 1
    rcases eq_or_lt_of_le hpy.1 with hzero|hpos
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (OMA.mem_meets.mpr ⟨hP,w P,hp.2.1,(h₀ _).mpr hzero.symm⟩))
    rcases eq_or_lt_of_le hpy.2 with hone|hlt
    · exact Finset.mem_union_right _ (OMA.mem_meets.mpr ⟨hP,w P,hp.2.1,(h₁ _).mpr hone⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP,hpos,hlt⟩))
  have h := Finset.card_le_card hsub
  have hu := Finset.card_union_le (S ∪ OMA.meets C L₀) (OMA.meets C L₁)
  have hu' := Finset.card_union_le S (OMA.meets C L₀)
  have hbound₀ := (OMA.meets_card C L₀).trans_le (hk L₀ hL₀)
  have hbound₁ := (OMA.meets_card C L₁).trans_le (hk L₁ hL₁)
  omega
