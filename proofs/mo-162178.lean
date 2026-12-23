import OMAStatements.S_mo_162178

open Set OMA.S_mo_162178

private lemma hull_mono {d : ℕ} {B S : Finset (Space d)} (h : B ⊆ S) :
    hull B ⊆ hull S := convexHull_mono (Finset.coe_subset.mpr h)

private lemma subset_hull {d : ℕ} {B : Finset (Space d)} {x : Space d} (hx : x ∈ B) :
    x ∈ hull B := subset_convexHull ℝ _ hx

private lemma hull_equiv {d : ℕ} (S : Finset (Space d))
    (hS : ∀ x, x ∈ S ↔ integral x ∧ x ∈ hull S) :
    ∃ e : {B // fullClosed S B} ≃ {K // contained S K}, ∀ B, (e B).val = hull B.val := by
  classical
  let toHull (B : {B // fullClosed S B}) : {K // contained S K} :=
    ⟨hull B.val, hull_mono B.property.1, by
      rw [hull, affineSpan_convexHull]
      exact B.property.2.2,
      B.val, fun x hx => ((hS x).1 (B.property.1 hx)).1, rfl⟩
  refine ⟨Equiv.ofBijective toHull ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro B C heq
    have hh : hull B.val = hull C.val := congrArg Subtype.val heq
    apply Subtype.ext
    apply Finset.Subset.antisymm
    · intro x hx
      exact C.property.2.1 x (B.property.1 hx) (hh ▸ subset_hull hx)
    · intro x hx
      exact B.property.2.1 x (C.property.1 hx) (hh.symm ▸ subset_hull hx)
  · rintro ⟨K, hcontain, hspan, V, hV, rfl⟩
    let B := S.filter fun x => x ∈ hull V
    have hBV : hull B = hull V := by
      apply Subset.antisymm
      · apply convexHull_min (𝕜 := ℝ) _ (convex_convexHull ℝ _)
        exact fun x hx => (Finset.mem_filter.mp hx).2
      · apply hull_mono
        intro x hx
        exact Finset.mem_filter.mpr ⟨(hS x).2 ⟨hV x hx, hcontain (subset_hull hx)⟩,
          subset_hull hx⟩
    have hB : fullClosed S B := by
      refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
      · intro x hx hxh
        exact Finset.mem_filter.mpr ⟨hx, hBV ▸ hxh⟩
      · rw [spanPts, ← affineSpan_convexHull, ← hull, hBV]
        exact hspan
    exact ⟨⟨B, hB⟩, Subtype.ext hBV⟩

/-- A closest point outside a nonempty closed set of input points can be added on its own. -/
private lemma exists_closed_insert {d : ℕ} {S B : Finset (Space d)}
    (hB : fullClosed S B) (hproper : B ≠ S) :
    ∃ x ∈ S \ B, fullClosed S (insert x B) := by
  classical
  have hout : (S \ B).Nonempty := by
    obtain ⟨x, hxs, hxb⟩ : ∃ x ∈ S, x ∉ B := by
      by_contra! h
      exact hproper (Finset.Subset.antisymm hB.1 h)
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hxs, hxb⟩⟩
  suffices hnew : ∃ x ∈ S \ B, ∀ y ∈ S, y ∈ hull (insert x B) → y ∈ insert x B by
    obtain ⟨x, hx, hclosed⟩ := hnew
    have hxS := (Finset.mem_sdiff.mp hx).1
    have hsub : insert x B ⊆ S := Finset.insert_subset_iff.mpr ⟨hxS, hB.1⟩
    refine ⟨x, hx, hsub, hclosed, le_antisymm (affineSpan_mono ℝ (Finset.coe_subset.mpr hsub)) ?_⟩
    rw [← hB.2.2]
    exact affineSpan_mono ℝ (Finset.coe_subset.mpr (Finset.subset_insert x B))
  by_cases hne : B.Nonempty
  · have hK : IsCompact (hull B) := (B.finite_toSet.isCompact_convexHull ℝ)
    have hkne : (hull B).Nonempty := by
      obtain ⟨b, hb⟩ := hne
      exact ⟨b, subset_hull hb⟩
    obtain ⟨x, hx, hxmin⟩ := Finset.exists_min_image (S \ B) (fun x => Metric.infDist x (hull B)) hout
    refine ⟨x, hx, fun y hy hyh => ?_⟩
    by_contra hyin
    have hyB : y ∉ B := fun hb => hyin (Finset.mem_insert_of_mem hb)
    have hyx : y ≠ x := fun he => hyin (he ▸ Finset.mem_insert_self x B)
    have hxK : x ∉ hull B := fun hk => (Finset.mem_sdiff.mp hx).2 (hB.2.1 x (Finset.mem_sdiff.mp hx).1 hk)
    have hdpos : 0 < Metric.infDist x (hull B) := (hK.isClosed.notMem_iff_infDist_pos hkne).1 hxK
    obtain ⟨z, hz, hzd⟩ := hK.exists_infDist_eq_dist hkne x
    rw [hull, Finset.coe_insert, convexHull_insert hne] at hyh
    obtain ⟨w, hw, v, hv, a, b, ha, hb, hab, rfl⟩ := mem_convexJoin.mp hyh
    have hwx : w = x := hw
    subst w
    have ha1 : a < 1 := by
      by_contra! h
      have hb0 : b = 0 := by linarith
      have ha0 : a = 1 := by linarith
      exact hyx (by simp [ha0, hb0])
    have hmem : a • z + b • v ∈ hull B := (convex_convexHull ℝ _) hz hv ha hb hab
    have hd : dist (a • x + b • v) (a • z + b • v) = a * Metric.infDist x (hull B) := by
      rw [hzd, dist_eq_norm, dist_eq_norm x z, show
        (a • x + b • v) - (a • z + b • v) = a • (x - z) by module,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    have hmin := hxmin _ (Finset.mem_sdiff.mpr ⟨hy, hyB⟩)
    have hub := Metric.infDist_le_dist_of_mem (x := a • x + b • v) hmem
    rw [hd] at hub
    exact (not_le_of_gt (mul_lt_of_lt_one_left hdpos ha1)) (hmin.trans hub)
  · obtain ⟨x, hx⟩ := hout
    have hB0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    refine ⟨x, hx, fun y _ hyh => ?_⟩
    simpa [hB0, hull, convexHull_singleton] using hyh

private lemma parent_tree {d : ℕ} (S : Finset (Space d)) :
    ∃ parent : {B // fullClosed S B} → {B // fullClosed S B},
      (∀ B, B.val = S → (parent B).val = S) ∧
      (∀ B, B.val ≠ S → ∃ x ∈ S \ B.val, (parent B).val = insert x B.val) ∧
      (∀ B, (parent^[S.card - B.val.card] B).val = S) := by
  classical
  let parent (B : {B // fullClosed S B}) : {B // fullClosed S B} :=
    if h : B.val = S then B else
      ⟨insert (Classical.choose (exists_closed_insert B.property h)) B.val,
        (Classical.choose_spec (exists_closed_insert B.property h)).2⟩
  have hstep (B : {B // fullClosed S B}) (h : B.val ≠ S) :
      ∃ x ∈ S \ B.val, (parent B).val = insert x B.val := by
    refine ⟨Classical.choose (exists_closed_insert B.property h),
      (Classical.choose_spec (exists_closed_insert B.property h)).1, ?_⟩
    simp [parent, h]
  refine ⟨parent, fun B h => by simp [parent, h], hstep, ?_⟩
  have hcard (k : ℕ) (B : {B // fullClosed S B}) (hk : k ≤ S.card - B.val.card) :
      (parent^[k] B).val.card = B.val.card + k := by
    induction k generalizing B with
    | zero => simp
    | succ k ih =>
      have hproper : B.val ≠ S := by
        intro h
        rw [h, Nat.sub_self] at hk
        omega
      obtain ⟨x, hx, hxP⟩ := hstep B hproper
      have hPc : (parent B).val.card = B.val.card + 1 := by
        rw [hxP, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx).2]
      rw [Function.iterate_succ_apply, ih (parent B) (by omega), hPc]
      omega
  intro B
  have hBcard := Finset.card_le_card B.property.1
  have hc := hcard (S.card - B.val.card) B le_rfl
  exact Finset.eq_of_subset_of_card_le (parent^[S.card - B.val.card] B).property.1 (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_162178.main := by
  intro d S hS
  exact ⟨hull_equiv S hS, parent_tree S⟩
