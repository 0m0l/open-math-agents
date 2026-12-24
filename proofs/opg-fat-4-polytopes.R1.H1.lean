import OMAReductions.R_opg_fat_4_polytopes_R1

/-!
# Counting faces with a bounded number of incident vertices or facets

Step opg-fat-4-polytopes.R1.H1. Credit: @para1lel.
The extreme point arguments adapt the polytope basics in @longvvy's
`proofs/wpc-kalai-3d-conjecture.R1.H1.lean`. For the dual count, tilt a
supporting functional while keeping its value fixed on the face and at one
excluded point. This produces a separating facet without polarizing the polytope.
-/

open Set Module OMA.S_opg_fat_4_polytopes

namespace FatFaces

private abbrev faces (P : Set E) := {F : Set E | IsExposed ℝ P F ∧ F.Nonempty}
private noncomputable abbrev dim (F : Set E) := finrank ℝ (affineSpan ℝ F).direction
private noncomputable abbrev layer (P : Set E) (i : ℕ) :=
  {F : Set E | IsExposed ℝ P F ∧ F.Nonempty ∧ dim F = i}
private abbrev vertices (P : Set E) := P.extremePoints ℝ

variable {S : Finset E} {P F G : Set E}

private lemma vertices_finite (hP : P = convexHull ℝ (S : Set E)) : (vertices P).Finite := by
  subst P
  exact S.finite_toSet.subset extremePoints_convexHull_subset

private lemma generated (hP : P = convexHull ℝ (S : Set E)) (hF : F ∈ faces P) :
    F = convexHull ℝ (vertices P ∩ F) := by
  have hc : IsCompact P := hP.symm ▸ S.finite_toSet.isCompact_convexHull ℝ
  have hv : Convex ℝ P := hP.symm ▸ convex_convexHull ℝ _
  have hh := closure_convexHull_extremePoints (hF.1.isCompact hc) (hF.1.convex hv)
  have hf : (vertices P ∩ F).Finite := (vertices_finite hP).inter_of_left F
  rw [hF.1.isExtreme.extremePoints_eq, inter_comm] at hh
  exact (hf.isCompact_convexHull ℝ).isClosed.closure_eq.symm.trans hh |>.symm

private lemma vertices_inj (hP : P = convexHull ℝ (S : Set E)) :
    InjOn (fun F => vertices P ∩ F) (faces P) := by
  intro F hF G hG he
  exact (generated hP hF).trans ((congrArg (convexHull ℝ) he).trans (generated hP hG).symm)

private lemma faces_finite (hP : P = convexHull ℝ (S : Set E)) : (faces P).Finite := by
  refine (finite_image_iff (vertices_inj hP)).mp ((vertices_finite hP).powerset.subset ?_)
  rintro _ ⟨F, _, rfl⟩
  exact inter_subset_left

private lemma layer_finite (hP : P = convexHull ℝ (S : Set E)) (i : ℕ) :
    (layer P i).Finite :=
  (faces_finite hP).subset fun _ h => ⟨h.1, h.2.1⟩

private lemma vertex_exposed (hP : P = convexHull ℝ (S : Set E)) {v : E}
    (hv : v ∈ vertices P) : IsExposed ℝ P {v} := by
  have hvP : v ∈ P := extremePoints_subset hv
  have hc : Convex ℝ P := hP.symm ▸ convex_convexHull ℝ _
  have hfin : (vertices P \ {v}).Finite := (vertices_finite hP).subset sdiff_subset
  have hn : v ∉ convexHull ℝ (vertices P \ {v}) := fun h =>
    (hc.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hv).2
      (convexHull_mono (sdiff_subset_sdiff_left extremePoints_subset) h)
  obtain ⟨l, u, hu, hvu⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (hfin.isCompact_convexHull ℝ).isClosed hn
  have hbound : vertices P ⊆ {z | l z ≤ l v} := by
    intro z hz
    by_cases he : z = v
    · simp only [mem_setOf_eq, he, le_refl]
    exact ((hu z (subset_convexHull ℝ _ ⟨hz, he⟩)).trans hvu).le
  have hall : ∀ z ∈ P, l z ≤ l v := by
    intro z hz
    have hid : P ∈ faces P := ⟨fun _ => ⟨0, by ext; simp⟩, ⟨v, hvP⟩⟩
    rw [generated hP hid] at hz
    exact convexHull_min (inter_subset_left.trans hbound) (convex_halfSpace_le l.isLinear _) hz
  let A := {x ∈ P | ∀ z ∈ P, l z ≤ l x}
  have hva : v ∈ A := ⟨hvP, hall⟩
  have ha : A ∈ faces P := ⟨fun _ => ⟨l, rfl⟩, v, hva⟩
  have hs : vertices P ∩ A ⊆ {v} := by
    rintro z ⟨hz, -, hm⟩
    by_contra he
    exact ((hu z (subset_convexHull ℝ _ ⟨hz, he⟩)).trans hvu).not_ge (hm v hvP)
  have heq : A = {v} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr hva)
    rw [generated hP ha]
    exact convexHull_min hs (convex_singleton _)
  exact heq ▸ ha.1

private lemma vertices_count (hP : P = convexHull ℝ (S : Set E)) :
    (vertices P).ncard ≤ faceCount P 0 := by
  refine ncard_le_ncard_of_injOn (fun v => ({v} : Set E)) ?_
    singleton_injective.injOn (layer_finite hP 0)
  intro v hv
  exact ⟨vertex_exposed hP hv, singleton_nonempty v,
    by simp [direction_affineSpan, vectorSpan_singleton]⟩

-- A supporting form is constant on the face. At an excluded point it is strictly smaller.
private lemma support (hF : F ∈ faces P) {a : E} (ha : a ∈ F) :
    ∃ l : StrongDual ℝ E, (∀ y ∈ P, l y ≤ l a) ∧ (∀ y ∈ F, l y = l a) ∧
      ∀ y ∈ P, y ∉ F → l y < l a := by
  obtain ⟨l, hl⟩ := hF.1 hF.2
  rw [hl] at ha ⊢
  refine ⟨l, ha.2, fun y hy => le_antisymm (ha.2 y hy.1) (hy.2 a ha.1), ?_⟩
  intro y hy hn
  exact lt_of_not_ge fun h => hn ⟨hy, fun z hz => (ha.2 z hz).trans h⟩

private lemma dim_bound (hF : F ∈ faces P) {x : E} (hx : x ∈ P) (hn : x ∉ F) :
    dim F ≤ 3 := by
  obtain ⟨a, ha⟩ := hF.2
  obtain ⟨l, -, he, hs⟩ := support hF ha
  have hk : (affineSpan ℝ F).direction ≤ LinearMap.ker l.toLinearMap := by
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ ha, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    change l (y - a) = 0
    rw [map_sub, he y hy, sub_self]
  by_contra! h
  have ht : (affineSpan ℝ F).direction = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _)
      (by rw [finrank_euclideanSpace_fin]; change 4 ≤ dim F; omega))
  have heq : l (x - a) = 0 := hk (show x - a ∈ (affineSpan ℝ F).direction by rw [ht]; trivial)
  rw [map_sub] at heq
  exact (hs x hx hn).ne (sub_eq_zero.mp heq)

-- There is room for a second linear form constant on F and at x.
private lemma tilt_direction (hS : affineSpan ℝ (S : Set E) = ⊤) {x a : E}
    (ha : a ∈ F) (hd : dim F < 3) :
    ∃ g : StrongDual ℝ E, (∀ z ∈ F, g z = g a) ∧ g x = g a ∧ ∃ y ∈ S, g a < g y := by
  let B := affineSpan ℝ (insert x (affineSpan ℝ F : Set E))
  have hb : finrank ℝ B.direction ≤ dim F + 1 := by
    unfold B
    rw [direction_affineSpan]
    exact finrank_vectorSpan_insert_le _ _
  have hn : ¬ (S : Set E) ⊆ B := by
    intro hs
    have ht : B = ⊤ := top_unique (hS ▸ (affineSpan_le.mpr hs : affineSpan ℝ (S : Set E) ≤ B))
    rw [ht, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hb
    omega
  obtain ⟨y, hy, hyb⟩ := Set.not_subset.mp hn
  have hfb : F ⊆ B := fun _ hz =>
    subset_affineSpan ℝ _ (Or.inr (subset_affineSpan ℝ F hz))
  obtain ⟨f, hfy, hk⟩ := Submodule.exists_le_ker_of_notMem
    (mt (AffineSubspace.vsub_right_mem_direction_iff_mem (hfb ha) y).mp hyb)
  let g : StrongDual ℝ E := (f y - f a) • f.toContinuousLinearMap
  have hconst (z : E) (hz : z ∈ B) : g z = g a := by
    have he : f (z - a) = 0 := hk (AffineSubspace.vsub_mem_direction hz (hfb ha))
    rw [map_sub] at he
    change (f y - f a) * f z = (f y - f a) * f a
    rw [sub_eq_zero.mp he]
  refine ⟨g, fun z hz => hconst z (hfb hz), hconst x (subset_affineSpan ℝ _ (Or.inl rfl)),
    y, hy, ?_⟩
  change f (y - a) ≠ 0 at hfy
  rw [map_sub] at hfy
  change (f y - f a) * f a < (f y - f a) * f y
  nlinarith [sq_pos_of_ne_zero hfy]

-- Increase the second form's coefficient until a new generator reaches the supporting plane.
private lemma extend (hP : P = convexHull ℝ (S : Set E))
    (hS : affineSpan ℝ (S : Set E) = ⊤) (hF : F ∈ faces P)
    {x : E} (hx : x ∈ P) (hn : x ∉ F) (hd : dim F < 3) :
    ∃ G ∈ faces P, F ⊆ G ∧ x ∉ G ∧ ¬ G ⊆ F := by
  classical
  obtain ⟨a, ha⟩ := hF.2
  obtain ⟨l, hm, he, hs⟩ := support hF ha
  obtain ⟨g, hg, hxg, y, hy, hyg⟩ := tilt_direction (x := x) hS ha hd
  let r (z : E) := (l a - l z) / (g z - g a)
  obtain ⟨v, hv, hmin⟩ := (S.filter fun z => g a < g z).exists_min_image r
    ⟨y, Finset.mem_filter.mpr ⟨hy, hyg⟩⟩
  obtain ⟨hvS, hvg⟩ := Finset.mem_filter.mp hv
  have hsub : (S : Set E) ⊆ P := hP.symm ▸ subset_convexHull ℝ _
  have hvn : v ∉ F := fun h => hvg.ne (hg v h).symm
  have hr : 0 < r v := div_pos (sub_pos.mpr (hs v (hsub hvS) hvn)) (sub_pos.mpr hvg)
  let L : StrongDual ℝ E := l + r v • g
  have heq (z : E) : L z = l z + r v * g z := rfl
  have hbound : (S : Set E) ⊆ {z | L z ≤ L a} := by
    intro z hz
    change L z ≤ L a
    rw [heq, heq]
    by_cases hgz : g a < g z
    · have ht : r v * (g z - g a) ≤ l a - l z :=
        (le_div_iff₀ (sub_pos.mpr hgz)).mp (hmin z (Finset.mem_filter.mpr ⟨hz, hgz⟩))
      linarith
    exact add_le_add (hm z (hsub hz)) (mul_le_mul_of_nonneg_left (le_of_not_gt hgz) hr.le)
  have hall : ∀ z ∈ P, L z ≤ L a := by
    rw [hP]
    exact fun _ hz => convexHull_min hbound (convex_halfSpace_le L.isLinear _) hz
  let G := {z ∈ P | ∀ w ∈ P, L w ≤ L z}
  have hfg : F ⊆ G := by
    intro z hz
    exact ⟨hF.1.subset hz, fun w hw => by rw [heq z, he z hz, hg z hz]; exact hall w hw⟩
  refine ⟨G, ⟨fun _ => ⟨L, rfl⟩, a, hfg ha⟩, hfg, ?_, ?_⟩
  · intro hxG
    have hle := hxG.2 a (hF.1.subset ha)
    rw [heq, heq, hxg] at hle
    exact (hs x hx hn).not_ge (le_of_add_le_add_right hle)
  · intro hgf
    apply hvn
    apply hgf
    refine ⟨hsub hvS, fun w hw => (hall w hw).trans ?_⟩
    rw [heq, heq]
    have ht : r v * (g v - g a) = l a - l v := div_mul_cancel₀ _ (sub_pos.mpr hvg).ne'
    linarith

private lemma separating_facet (hP : P = convexHull ℝ (S : Set E))
    (hS : affineSpan ℝ (S : Set E) = ⊤) (hF : F ∈ faces P) {x : E}
    (hx : x ∈ P) (hn : x ∉ F) : ∃ G ∈ layer P 3, F ⊆ G ∧ x ∉ G := by
  let A := {G ∈ faces P | F ⊆ G ∧ x ∉ G}
  have hf : A.Finite := (faces_finite hP).subset fun _ h => h.1
  obtain ⟨G, ⟨hG, hfg, hxg⟩, hmax⟩ := hf.exists_maximal ⟨F, hF, Subset.rfl, hn⟩
  refine ⟨G, ⟨hG.1, hG.2, le_antisymm (dim_bound hG hx hxg) ?_⟩, hfg, hxg⟩
  by_contra! hd
  obtain ⟨H, hH, hgh, hxh, hhg⟩ := extend hP hS hG hx hxg hd
  exact hhg (hmax ⟨hH, hfg.trans hgh, hxh⟩ hgh)

-- A face can also be recovered from the set of facets containing it.
private noncomputable def above (P F : Set E) := {G ∈ layer P 3 | F ⊆ G}
private noncomputable def star (P : Set E) (v : E) := {G ∈ layer P 3 | v ∈ G}

private lemma above_inj (hP : P = convexHull ℝ (S : Set E))
    (hS : affineSpan ℝ (S : Set E) = ⊤) : InjOn (above P) (faces P) := by
  have anti {A B : Set E} (ha : A ∈ faces P) (hb : B ∈ faces P)
      (h : above P A ⊆ above P B) : B ⊆ A := by
    intro x hx
    by_contra hn
    obtain ⟨G, hg, hag, hxg⟩ := separating_facet hP hS ha (hb.1.subset hx) hn
    exact hxg ((h ⟨hg, hag⟩).2 hx)
  intro A ha B hb he
  exact Subset.antisymm (anti hb ha he.ge) (anti ha hb he.le)

private lemma containing_facet (hP : P = convexHull ℝ (S : Set E))
    (hS : affineSpan ℝ (S : Set E) = ⊤) (hF : F ∈ faces P) (hd : dim F < 3) :
    ∃ G ∈ layer P 3, F ⊆ G := by
  have hn : ¬ P ⊆ F := by
    intro h
    have hs : (S : Set E) ⊆ P := hP.symm ▸ subset_convexHull ℝ _
    have ht := affineSpan_mono ℝ (hs.trans h)
    rw [hS] at ht
    unfold dim at hd
    rw [top_unique ht, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hd
    omega
  obtain ⟨x, hx, hn⟩ := Set.not_subset.mp hn
  obtain ⟨G, hg, hfg, -⟩ := separating_facet hP hS hF hx hn
  exact ⟨G, hg, hfg⟩

-- Each object has an injective description as a subset of one of the local lists.
private lemma count_subsets {α β γ : Type} {A : Set α} {B : Set β}
    (hb : B.Finite) (code : α → Set γ) (pool : β → Set γ)
    (hf : ∀ b, (pool b).Finite) (hsize : ∀ b ∈ B, (pool b).ncard ≤ 12)
    (hinj : InjOn code A) (hcover : ∀ a ∈ A, ∃ b ∈ B, code a ⊆ pool b) :
    A.ncard ≤ B.ncard * 4096 := by
  classical
  let U (b : β) := (hf b).powerset.toFinset
  have hbound (b : β) (h : b ∈ hb.toFinset) : (U b).card ≤ 4096 := by
    unfold U
    rw [← ncard_eq_toFinset_card _ (hf b).powerset, ncard_powerset _ (hf b)]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (hsize b (hb.mem_toFinset.mp h))
  let T := hb.toFinset.biUnion U
  have ht (a : α) (h : a ∈ A) : code a ∈ (T : Set (Set γ)) := by
    obtain ⟨b, hB, hsub⟩ := hcover a h
    exact Finset.mem_biUnion.mpr ⟨b, hb.mem_toFinset.mpr hB,
      (hf b).powerset.mem_toFinset.mpr hsub⟩
  refine (ncard_le_ncard_of_injOn code ht hinj T.finite_toSet).trans ?_
  rw [ncard_coe_finset, ncard_eq_toFinset_card B hb]
  exact Finset.card_biUnion_le_card_mul _ _ _ hbound

private lemma count_faces (hP : P = convexHull ℝ (S : Set E))
    (hS : affineSpan ℝ (S : Set E) = ⊤) (i : ℕ) (hi : i < 3)
    (h : (∀ G ∈ layer P 3, (vertices P ∩ G).ncard ≤ 12) ∨
      ∀ v ∈ vertices P, (star P v).ncard ≤ 12) :
    faceCount P i ≤ (faceCount P 0 + faceCount P 3) * 4096 := by
  have ha : layer P i ⊆ faces P := fun _ h => ⟨h.1, h.2.1⟩
  rcases h with hu | hu
  · refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    refine count_subsets (layer_finite hP 3) (fun F => vertices P ∩ F)
      (fun G => vertices P ∩ G) (fun G => (vertices_finite hP).inter_of_left G)
      hu ((vertices_inj hP).mono ha) ?_
    intro F hf
    obtain ⟨G, hg, hfg⟩ := containing_facet hP hS (ha hf) (hf.2.2.trans_lt hi)
    exact ⟨G, hg, inter_subset_inter_right _ hfg⟩
  · refine le_trans ?_ (Nat.mul_le_mul_right _ ((vertices_count hP).trans (Nat.le_add_right _ _)))
    refine count_subsets (vertices_finite hP) (above P) (star P)
      (fun _ => (layer_finite hP 3).subset fun _ hg => hg.1)
      hu ((above_inj hP hS).mono ha) ?_
    intro F hf
    have hne := hf.2.1
    rw [generated hP (ha hf), convexHull_nonempty_iff] at hne
    obtain ⟨v, hv, hvf⟩ := hne
    exact ⟨v, hv, fun _ hg => ⟨hg.1, hg.2 hvf⟩⟩

private lemma count_middle (hP : P = convexHull ℝ (S : Set E))
    (hS : affineSpan ℝ (S : Set E) = ⊤)
    (h : (∀ F : Set E, IsExposed ℝ P F → F.Nonempty → dim F = 3 →
       {v : E | v ∈ F ∧ IsExposed ℝ P {v}}.ncard ≤ 8) ∨
      (∀ v : E, IsExposed ℝ P {v} →
       {F : Set E | IsExposed ℝ P F ∧ F.Nonempty ∧ dim F = 3 ∧ v ∈ F}.ncard ≤ 8) ∨
      faceCount P 0 ≤ 12 ∨ faceCount P 3 ≤ 12) :
    faceCount P 1 + faceCount P 2 ≤ 8192 * (faceCount P 0 + faceCount P 3) := by
  have hv := vertices_finite hP
  have hf := layer_finite hP 3
  have hlocal : (∀ G ∈ layer P 3, (vertices P ∩ G).ncard ≤ 12) ∨
      ∀ v ∈ vertices P, (star P v).ncard ≤ 12 := by
    rcases h with h | h | h | h
    · left
      rintro G ⟨hg, hn, hd⟩
      refine le_trans ?_ ((h G hg hn hd).trans (by decide))
      exact ncard_le_ncard (fun v hv => ⟨hv.2, vertex_exposed hP hv.1⟩)
        (hv.subset fun _ h => h.2.isExtreme.mem_extremePoints)
    · right
      intro v hv
      refine le_trans ?_ ((h v (vertex_exposed hP hv)).trans (by decide))
      exact ncard_le_ncard (fun G h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩)
        (hf.subset fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    · left
      exact fun _ _ => (ncard_le_ncard inter_subset_left hv).trans ((vertices_count hP).trans h)
    · right
      exact fun _ _ => (ncard_le_ncard (fun _ hg => hg.1) hf).trans h
  have h1 := count_faces hP hS 1 (by decide) hlocal
  have h2 := count_faces hP hS 2 (by decide) hlocal
  omega

end FatFaces

theorem OMA.solution : OMA.R_opg_fat_4_polytopes_R1.H1 := by
  refine ⟨8192, ?_⟩
  intro S hS h
  have hb := FatFaces.count_middle rfl hS h
  unfold fatness
  by_cases hz : faceCount (convexHull ℝ (S : Set E)) 0 + faceCount (convexHull ℝ (S : Set E)) 3 = 0
  · rw [hz, Nat.cast_zero, div_zero]
    norm_num
  apply (div_le_iff₀ (by positivity)).mpr
  exact_mod_cast hb
