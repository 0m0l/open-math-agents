import OMAStatements.S_mo_404709

open OMA.S_mo_404709
open scoped BigOperators

namespace OMA.Mo404709

private def faces {n : ℕ} (F : Finset (Finset (Fin n))) : Complex n :=
  fun s => ∃ t ∈ F, s ⊆ t

private def stellate {n : ℕ} (F : Finset (Finset (Fin n))) (f : Finset (Fin n))
    (v : Fin n) : Finset (Finset (Fin n)) :=
  (F.erase f) ∪ f.image (fun r => insert v (f.erase r))

private noncomputable def support {n : ℕ} (x : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i ≠ 0)

private theorem mem_support {n : ℕ} {x : Fin n → ℝ} {i : Fin n} :
    i ∈ support x ↔ x i ≠ 0 := by
  simp [support]

private theorem mem_realization {n : ℕ} {F : Finset (Finset (Fin n))}
    {x : Fin n → ℝ} : x ∈ realization (faces F) ↔
      (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ (∃ t ∈ F, support x ⊆ t) := by
  rfl

private theorem faces_pure {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : F.Nonempty) (hcard : ∀ t ∈ F, t.card = 4)
    (hcover : ∀ i : Fin n, ∃ t ∈ F, i ∈ t) : PureComplex (faces F) 3 := by
  obtain ⟨t, ht⟩ := hF
  refine ⟨⟨t, ht, Finset.empty_subset _⟩, ?_, ?_, ⟨t, ⟨t, ht, Finset.Subset.rfl⟩,
    hcard t ht⟩, ?_⟩
  · intro i
    obtain ⟨u, hu, hi⟩ := hcover i
    exact ⟨u, hu, Finset.singleton_subset_iff.mpr hi⟩
  · rintro s u hsu ⟨r, hr, hur⟩
    exact ⟨r, hr, hsu.trans hur⟩
  · rintro s ⟨u, hu, hsu⟩
    exact ⟨u, ⟨u, hu, Finset.Subset.rfl⟩, hcard u hu, hsu⟩

private noncomputable def flatten {n : ℕ} (f : Finset (Fin n)) (v : Fin n)
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (if i = v then 0 else x i) + if i ∈ f then x v / 4 else 0

private theorem flatten_mem {n : ℕ} {F : Finset (Finset (Fin n))}
    {f : Finset (Fin n)} {v : Fin n} (hf : f ∈ F) (hf4 : f.card = 4)
    (hfree : ∀ t ∈ F, v ∉ t) {x : Fin n → ℝ}
    (hx : x ∈ realization (faces (stellate F f v))) :
    flatten f v x ∈ realization (faces F) := by
  obtain ⟨hn, hs, t, ht, hxt⟩ := mem_realization.mp hx
  apply mem_realization.mpr
  refine ⟨fun i => add_nonneg (by split_ifs; exacts [le_rfl, hn i]) (by split_ifs; exacts [div_nonneg (hn v) (by norm_num), le_rfl]),
    ?_, ?_⟩
  · unfold flatten
    rw [Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, if i = v then 0 else x i) = 1 - x v := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v)] at hs
      have he : (fun i : Fin n => if i = v then 0 else x i) =
          fun i => if i ≠ v then x i else 0 := by
        funext i
        by_cases h : i = v <;> simp [h]
      rw [he, ← Finset.sum_filter, Finset.filter_ne']
      linarith
    rw [h1, ← Finset.sum_filter]
    simp [hf4]
    ring
  · simp only [stellate, Finset.mem_union, Finset.mem_erase, Finset.mem_image] at ht
    rcases ht with ⟨_, ht⟩ | ⟨r, _, rfl⟩
    · refine ⟨t, ht, fun i hi => ?_⟩
      have hxv : x v = 0 := by
        by_contra h
        exact hfree t ht (hxt (mem_support.mpr h))
      have h := mem_support.mp hi
      simp only [flatten, hxv, zero_div, ite_self, add_zero] at h
      split_ifs at h with hiv
      · contradiction
      · exact hxt (mem_support.mpr h)
    · refine ⟨f, hf, fun i hi => ?_⟩
      by_contra hif
      have h := mem_support.mp hi
      rw [flatten, if_neg hif, add_zero] at h
      split_ifs at h with hiv
      · contradiction
      · have hit := hxt (mem_support.mpr h)
        exact hif ((Finset.mem_erase.mp ((Finset.mem_insert.mp hit).resolve_left hiv)).2)

private theorem exists_removed_coordinate {n : ℕ} {F : Finset (Finset (Fin n))}
    {f : Finset (Fin n)} {v : Fin n} (hf : f ∈ F) (hf4 : f.card = 4)
    (hcard : ∀ t ∈ F, t.card = 4) (hfree : ∀ t ∈ F, v ∉ t)
    {x : Fin n → ℝ} (hx : x ∈ realization (faces (stellate F f v))) :
    ∃ r ∈ f, x r = 0 := by
  obtain ⟨_, _, t, ht, hxt⟩ := mem_realization.mp hx
  simp only [stellate, Finset.mem_union, Finset.mem_erase, Finset.mem_image] at ht
  rcases ht with ⟨hne, ht⟩ | ⟨r, hr, rfl⟩
  · have hnot : ¬ f ⊆ t := fun h => hne
      (Finset.eq_of_subset_of_card_le h (by rw [hf4, hcard t ht])).symm
    obtain ⟨r, hr, hrt⟩ := Finset.not_subset.mp hnot
    exact ⟨r, hr, by by_contra h; exact hrt (hxt (mem_support.mpr h))⟩
  · have hvf : v ∉ f := hfree f hf
    exact ⟨r, hr, by
      by_contra h
      exact (Finset.mem_erase.mp ((Finset.mem_insert.mp (hxt (mem_support.mpr h))).resolve_left
        (fun e => hvf (e ▸ hr)))).1 rfl⟩

private theorem compact_realization {n : ℕ} (F : Finset (Finset (Fin n))) :
    IsCompact (realization (faces F)) := by
  let closedFace (t : Finset (Fin n)) : Set (Fin n → ℝ) :=
    {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∀ i, i ∉ t → x i = 0}
  have hface (t) : IsClosed (closedFace t) := by
    have h1 : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : Fin n → ℝ | (∑ i, x i) = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    have h3 : IsClosed {x : Fin n → ℝ | ∀ i, i ∉ t → x i = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    exact h1.inter (h2.inter h3)
  have heq : realization (faces F) = ⋃ t ∈ F, closedFace t := by
    ext x
    simp only [mem_realization, Set.mem_iUnion, closedFace, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hn, hs, t, ht, hxt⟩
      exact ⟨t, ht, hn, hs, fun i hi => by
        by_contra h
        exact hi (hxt (mem_support.mpr h))⟩
    · rintro ⟨t, ht, hn, hs, hx⟩
      exact ⟨hn, hs, t, ht, fun i hi => by
        by_contra h
        exact mem_support.mp hi (hx i h)⟩
  rw [heq]
  apply isCompact_Icc.of_isClosed_subset (s := Set.Icc (0 : Fin n → ℝ) 1)
  · exact F.finite_toSet.isClosed_biUnion fun t _ => hface t
  · intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨t, _, hn, hs, _⟩ := hx
    refine ⟨hn, fun i => ?_⟩
    change x i ≤ (1 : ℝ)
    rw [← hs]
    exact Finset.single_le_sum (f := x) (fun j _ => hn j) (Finset.mem_univ i)

private theorem flatten_coordinates {n : ℕ} {f : Finset (Fin n)} {v : Fin n}
    (hv : v ∉ f) (x : Fin n → ℝ) :
    (∀ i ∈ f, flatten f v x i = x i + x v / 4) ∧
      (∀ i, i ≠ v → i ∉ f → flatten f v x i = x i) ∧ flatten f v x v = 0 := by
  refine ⟨fun i hi => ?_, fun i hiv hi => by simp [flatten, hiv, hi], by simp [flatten, hv]⟩
  have hiv : i ≠ v := fun h => hv (h ▸ hi)
  simp [flatten, hiv, hi]

private theorem flatten_injective {n : ℕ} {F : Finset (Finset (Fin n))}
    {f : Finset (Fin n)} {v : Fin n} (hf : f ∈ F) (hf4 : f.card = 4)
    (hcard : ∀ t ∈ F, t.card = 4) (hfree : ∀ t ∈ F, v ∉ t) :
    Set.InjOn (flatten f v) (realization (faces (stellate F f v))) := by
  intro x hx y hy hxy
  obtain ⟨a, ha, hax⟩ := exists_removed_coordinate hf hf4 hcard hfree hx
  obtain ⟨b, hb, hby⟩ := exists_removed_coordinate hf hf4 hcard hfree hy
  obtain ⟨hxF, hxOff, _⟩ := flatten_coordinates (hfree f hf) x
  obtain ⟨hyF, hyOff, _⟩ := flatten_coordinates (hfree f hf) y
  have hab := congrFun hxy a
  have hba := congrFun hxy b
  rw [hxF a ha, hyF a ha, hax] at hab
  rw [hxF b hb, hyF b hb, hby] at hba
  have hxv : x v = y v := by
    have hxpos := (mem_realization.mp hx).1 b
    have hypos := (mem_realization.mp hy).1 a
    linarith
  funext i
  by_cases hiv : i = v
  · simpa [hiv] using hxv
  have h := congrFun hxy i
  by_cases hi : i ∈ f
  · rw [hxF i hi, hyF i hi, hxv] at h
    linarith
  · simpa only [hxOff i hiv hi, hyOff i hiv hi] using h

private theorem flatten_surjective {n : ℕ} {F : Finset (Finset (Fin n))}
    {f : Finset (Fin n)} {v : Fin n} (hf : f ∈ F) (hf4 : f.card = 4)
    (hfree : ∀ t ∈ F, v ∉ t) :
    Set.SurjOn (flatten f v) (realization (faces (stellate F f v)))
      (realization (faces F)) := by
  intro x hx
  obtain ⟨hn, hs, t, ht, hxt⟩ := mem_realization.mp hx
  have hxv : x v = 0 := by
    by_contra h
    exact hfree t ht (hxt (mem_support.mpr h))
  by_cases h : t = f
  · subst t
    have hfn : f.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hr, hmin⟩ := Finset.exists_mem_eq_inf' hfn x
    have hle (i : Fin n) (hi : i ∈ f) : x r ≤ x i := hmin ▸ Finset.inf'_le x hi
    have hvf := hfree f hf
    let y (i : Fin n) : ℝ :=
      (x i - (if i ∈ f then x r else 0)) + if i = v then 4 * x r else 0
    have hyv : y v = 4 * x r := by simp [y, hvf, hxv]
    refine ⟨y, mem_realization.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      dsimp [y]
      apply add_nonneg
      · split_ifs with hi
        · exact sub_nonneg.mpr (hle i hi)
        · simpa using hn i
      · split_ifs
        · exact mul_nonneg (by norm_num) (hn r)
        · exact le_rfl
    · simp only [y, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hs, ← Finset.sum_filter]
      simp [hf4]
    · refine ⟨insert v (f.erase r), ?_, fun i hi => ?_⟩
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
      · by_cases hiv : i = v
        · simp [hiv]
        have hiy := mem_support.mp hi
        have hif : i ∈ f := by
          by_contra hif
          have hix : x i = 0 := by
            by_contra hix
            exact hif (hxt (mem_support.mpr hix))
          exact hiy (by simp [y, hif, hiv, hix])
        have hir : i ≠ r := by
          rintro rfl
          exact hiy (by simp [y, hr, hiv])
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hir, hif⟩)
    · funext i
      by_cases hiv : i = v
      · subst i
        simp [flatten, hvf, hxv]
      by_cases hif : i ∈ f <;> simp [flatten, y, hiv, hif, hyv]
  · exact ⟨x, mem_realization.mpr ⟨hn, hs, t,
      Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h, ht⟩), hxt⟩, by
      funext i
      by_cases hi : i = v <;> simp [flatten, hi, hxv]⟩

private noncomputable def stellateHomeomorph {n : ℕ} {F : Finset (Finset (Fin n))}
    {f : Finset (Fin n)} {v : Fin n} (hf : f ∈ F)
    (hcard : ∀ t ∈ F, t.card = 4) (hfree : ∀ t ∈ F, v ∉ t) :
    realization (faces (stellate F f v)) ≃ₜ realization (faces F) := by
  letI : CompactSpace (realization (faces (stellate F f v))) :=
    isCompact_iff_compactSpace.mp (compact_realization _)
  let g : realization (faces (stellate F f v)) → realization (faces F) :=
    fun x => ⟨flatten f v x, flatten_mem hf (hcard f hf) hfree x.property⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact flatten_injective hf (hcard f hf) hcard hfree x.property y.property (congrArg Subtype.val h)
    · intro x
      obtain ⟨y, hy, h⟩ := flatten_surjective hf (hcard f hf) hfree x.property
      exact ⟨⟨y, hy⟩, Subtype.ext h⟩
  apply Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg)
  change Continuous g
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  unfold flatten
  apply Continuous.add
  · split_ifs
    · exact continuous_const
    · exact (continuous_apply i).comp continuous_subtype_val
  · split_ifs
    · exact ((continuous_apply v).comp continuous_subtype_val).div_const 4
    · exact continuous_const
private abbrev Coord := EuclideanSpace ℝ (Fin 4)

private noncomputable def height (u : Coord) : ℝ :=
  max (∑ i, u i) (max (-u 0) (max (-u 1) (max (-u 2) (-u 3))))

private theorem height_le {u : Coord} {a : ℝ} :
    height u ≤ a ↔ (∑ i, u i) ≤ a ∧ ∀ i, -u i ≤ a := by
  simp only [height, max_le_iff, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨h 0, h 1, h 2, h 3⟩

private theorem le_height_eq {u : Coord} {a : ℝ} :
    a ≤ height u ↔ a ≤ (∑ i, u i) ∨ ∃ i, a ≤ -u i := by
  simp only [height, le_max_iff]
  apply or_congr Iff.rfl
  constructor
  · rintro (h0 | h1 | h2 | h3)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
  · rintro ⟨i, hi⟩
    fin_cases i <;> tauto

private theorem continuous_height : Continuous height := by
  unfold height
  have hc (i : Fin 4) : Continuous (fun u : Coord => u i) := (EuclideanSpace.proj i).continuous
  exact (continuous_finsetSum _ fun i _ => hc i).max
    ((hc 0).neg.max ((hc 1).neg.max ((hc 2).neg.max (hc 3).neg)))

private theorem height_smul (u : Coord) (c : ℝ) (hc : 0 ≤ c) :
    height (c • u) = c * height u := by
  have hcoord (i : Fin 4) : (c • u) i = c * u i := rfl
  simp only [height, hcoord, ← Finset.mul_sum, ← mul_neg, ← mul_max_of_nonneg _ _ hc]

private theorem height_pos {u : Coord} (hu : u ≠ 0) : 0 < height u := by
  by_contra! hn
  obtain ⟨hs, hc⟩ := height_le.mp hn
  apply hu
  ext i
  have hp (j : Fin 4) : 0 ≤ u j := by linarith [hc j]
  have hb : u i ≤ ∑ j, u j := Finset.single_le_sum (f := fun j => u j)
    (fun j _ => hp j) (Finset.mem_univ i)
  change u i = 0
  linarith [hp i]

private def boundary : Set Coord := {u | height u = 1}

private noncomputable def boundarySphere : boundary ≃ₜ Sphere 3 := by
  have hmem (u : boundary) : height u.val = 1 := u.property
  have hnorm (u : boundary) : 0 < ‖u.val‖ := by
    apply norm_pos_iff.mpr
    intro e
    have h := hmem u
    rw [e] at h
    norm_num [height] at h
  have hsphere (u : Sphere 3) : ‖u.val‖ = 1 := by simpa using u.property
  have hg (u : Sphere 3) : 0 < height u.val := by
    apply height_pos
    intro h
    have hu := hsphere u
    simp [h] at hu
  let toSphere (u : boundary) : Sphere 3 :=
    ⟨‖u.val‖⁻¹ • u.val, by
      simpa [norm_smul, abs_of_nonneg (inv_nonneg.mpr (hnorm u).le)] using
        inv_mul_cancel₀ (hnorm u).ne'⟩
  let fromSphere (u : Sphere 3) : boundary :=
    ⟨(height u.val)⁻¹ • u.val, by
      change height ((height u.val)⁻¹ • u.val) = 1
      rw [height_smul _ _ (inv_nonneg.mpr (hg u).le), inv_mul_cancel₀ (hg u).ne']⟩
  refine ⟨⟨toSphere, fromSphere, ?_, ?_⟩, ?_, ?_⟩
  · intro u
    apply Subtype.ext
    change (height (‖u.val‖⁻¹ • u.val))⁻¹ • (‖u.val‖⁻¹ • u.val) = u.val
    rw [height_smul _ _ (inv_nonneg.mpr (hnorm u).le), hmem, mul_one, inv_inv,
      smul_smul, mul_inv_cancel₀ (hnorm u).ne', one_smul]
  · intro u
    apply Subtype.ext
    change ‖(height u.val)⁻¹ • u.val‖⁻¹ • ((height u.val)⁻¹ • u.val) = u.val
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hg u).le), hsphere, mul_one,
      inv_inv, smul_smul, mul_inv_cancel₀ (hg u).ne', one_smul]
  · exact ((continuous_subtype_val.norm.inv₀ fun u => (hnorm u).ne').smul
      continuous_subtype_val).subtype_mk _
  · exact (((continuous_height.comp continuous_subtype_val).inv₀
      fun u => (hg u).ne').smul continuous_subtype_val).subtype_mk _

private def startVertices : Finset (Fin 18) := {0, 1, 2, 3, 4}

private def facets00 : Finset (Finset (Fin 18)) :=
  startVertices.image (fun i => startVertices.erase i)

private theorem faces_start {s : Finset (Fin 18)} :
    faces facets00 s ↔ s ⊆ startVertices ∧ ∃ i ∈ startVertices, i ∉ s := by
  constructor
  · rintro ⟨t, ht, hs⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨hs.trans (Finset.erase_subset _ _), i, hi, fun his =>
      Finset.notMem_erase i startVertices (hs his)⟩
  · rintro ⟨hs, i, hi, his⟩
    exact ⟨startVertices.erase i, Finset.mem_image.mpr ⟨i, hi, rfl⟩,
      fun j hj => Finset.mem_erase.mpr ⟨fun e => his (e ▸ hj), hs hj⟩⟩

private noncomputable def embedBoundary (u : Coord) : Fin 18 → ℝ :=
  Fin.append (Fin.snoc (fun i : Fin 4 => (1 + u i) / 5) ((1 - ∑ i, u i) / 5))
    (fun _ : Fin 13 => 0)

private theorem start_left (i : Fin 5) : i.castAdd 13 ∈ startVertices := by
  decide +revert

private theorem start_right (i : Fin 13) : i.natAdd 5 ∉ startVertices := by
  decide +revert

private theorem start_vertices (i : Fin 18) :
    i ∈ startVertices ↔ ∃ j : Fin 5, j.castAdd 13 = i := by
  decide +revert

private theorem base_sum (x : Fin 18 → ℝ) (hzero : ∀ i : Fin 13, x (i.natAdd 5) = 0) :
    (∑ i, x i) = (∑ i : Fin 4, x (i.castSucc.castAdd 13)) + x ((Fin.last 4).castAdd 13) := by
  rw [Fin.sum_univ_add (a := 5) (b := 13)]
  simp [hzero, Fin.sum_univ_castSucc (n := 4)]

private theorem base_mem {u : Coord} (hu : height u = 1) :
    embedBoundary u ∈ realization (faces facets00) := by
  obtain ⟨hs, hc⟩ := height_le.mp hu.le
  refine ⟨?_, ?_, faces_start.mpr ⟨?_, ?_⟩⟩
  · rw [Fin.forall_fin_add (m := 5) (n := 13)]
    constructor
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [embedBoundary, Fin.append_left, Fin.snoc_last]
        exact div_nonneg (sub_nonneg.mpr hs) (by norm_num : (0 : ℝ) ≤ 5)
      · have hn : 0 ≤ 1 + u j := by linarith [hc j]
        simpa [embedBoundary] using div_nonneg hn (by norm_num : (0 : ℝ) ≤ 5)
    · intro i
      simp [embedBoundary]
  · rw [base_sum _ (fun i => by simp [embedBoundary])]
    simp only [embedBoundary, Fin.append_left, Fin.snoc_castSucc, Fin.snoc_last]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    simp
    ring
  · intro i hi
    apply Fin.addCases (m := 5) (n := 13) (motive := fun j => j = i → j ∈ startVertices)
      (fun j _ => start_left j) (fun j e => ?_) i rfl
    apply False.elim
    exact mem_support.mp hi (by rw [← e]; simp [embedBoundary])
  · rcases le_height_eq.mp hu.ge with h | ⟨j, hj⟩
    · have he : (∑ i, u i) = 1 := le_antisymm hs h
      exact ⟨(Fin.last 4).castAdd 13, start_left _, by
        simp only [mem_support, not_ne_iff, embedBoundary, Fin.append_left, Fin.snoc_last,
          Fin.snoc_castSucc, he]
        norm_num⟩
    · have he : u j = -1 := by linarith [hc j]
      exact ⟨j.castSucc.castAdd 13, start_left _, by
        intro h
        apply mem_support.mp h
        have hz : 1 + u j = 0 := by linarith
        simp [embedBoundary, hz]⟩

private theorem base_surj : Set.SurjOn embedBoundary boundary (realization (faces facets00)) := by
  intro x hx
  obtain ⟨hn, hs, hsub, ix, hix, hix0⟩ :=
    show (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ support x ⊆ startVertices ∧
      ∃ i ∈ startVertices, i ∉ support x from ⟨hx.1, hx.2.1, faces_start.mp hx.2.2⟩
  have hzero (i : Fin 13) : x (i.natAdd 5) = 0 := by
    by_contra h
    exact start_right i (hsub (mem_support.mpr h))
  let u : Coord := WithLp.toLp 2 (fun i : Fin 4 => 5 * x (i.castSucc.castAdd 13) - 1)
  have hcoord (i : Fin 4) : u i = 5 * x (i.castSucc.castAdd 13) - 1 := rfl
  have hlast : 1 - (∑ i, u i) = 5 * x ((Fin.last 4).castAdd 13) := by
    rw [base_sum x hzero] at hs
    simp only [hcoord, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
    linarith
  have hux : embedBoundary u = x := by
    funext i
    refine Fin.addCases (m := 5) (n := 13) (motive := fun j => embedBoundary u j = x j)
      (fun j => ?_) (fun j => by simp [embedBoundary, hzero]) i
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [embedBoundary, Fin.append_left, Fin.snoc_last, hlast]
      ring
    · simp [embedBoundary, hcoord]
  refine ⟨u, le_antisymm (height_le.mpr ⟨?_, ?_⟩) (le_height_eq.mpr ?_), hux⟩
  · linarith [hn ((Fin.last 4).castAdd 13)]
  · intro i
    rw [hcoord]
    linarith [hn (i.castSucc.castAdd 13)]
  · obtain ⟨j, rfl⟩ := (start_vertices ix).mp hix
    have hz : x (j.castAdd 13) = 0 := by simpa [mem_support] using hix0
    refine Fin.lastCases (motive := fun j => x (j.castAdd 13) = 0 →
        1 ≤ (∑ i, u i) ∨ ∃ i, 1 ≤ -u i) (fun hj => Or.inl (by linarith))
      (fun i hi => Or.inr ⟨i, by rw [hcoord, hi]; norm_num⟩) j hz

private noncomputable def baseSphere : realization (faces facets00) ≃ₜ Sphere 3 := by
  let f : boundary → realization (faces facets00) :=
    fun u => ⟨embedBoundary u.val, base_mem u.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      ext i
      have hi := congrFun (congrArg Subtype.val h) (i.castSucc.castAdd 13)
      change embedBoundary x.val _ = embedBoundary y.val _ at hi
      simp [embedBoundary] at hi
      linarith
    · intro x
      obtain ⟨u, hu, h⟩ := base_surj x.property
      exact ⟨⟨u, hu⟩, Subtype.ext h⟩
  letI : CompactSpace (realization (faces facets00)) :=
    isCompact_iff_compactSpace.mp (compact_realization _)
  haveI : CompactSpace (Sphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI : CompactSpace boundary := boundarySphere.symm.compactSpace
  have hc : Continuous f := by
    apply Continuous.subtype_mk
    have h (i : Fin 4) : Continuous (fun u : boundary => u.val i) :=
      (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
    apply continuous_pi
    intro i
    refine Fin.addCases (m := 5) (n := 13)
      (motive := fun j => Continuous (fun u : boundary => embedBoundary u.val j))
      (fun j => ?_) (fun j => by simpa [embedBoundary] using
        (continuous_const : Continuous (fun _ : boundary => (0 : ℝ)))) i
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [embedBoundary, Fin.append_left, Fin.snoc_last]
      exact (continuous_const.sub (continuous_finsetSum _
        fun j _ => h j)).div_const (5 : ℝ)
    · simpa [embedBoundary] using (continuous_const.add (h j)).div_const (5 : ℝ)
  let e : boundary ≃ realization (faces facets00) := Equiv.ofBijective f hf
  exact (Continuous.homeoOfEquivCompactToT2 (f := e) hc).symm.trans boundarySphere
private def list01 : List (Finset (Fin 18)) := [
  {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 3, 4}, {0, 1, 3, 5},
  {0, 2, 3, 4}, {0, 2, 3, 5}, {1, 2, 3, 4}, {1, 2, 3, 5}]

private def facets01 : Finset (Finset (Fin 18)) := list01.toFinset

private def list02 : List (Finset (Fin 18)) := [
  {0, 1, 2, 5}, {0, 1, 2, 6}, {0, 1, 3, 4}, {0, 1, 3, 5},
  {0, 1, 4, 6}, {0, 2, 3, 4}, {0, 2, 3, 5}, {0, 2, 4, 6},
  {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 4, 6}]

private def facets02 : Finset (Finset (Fin 18)) := list02.toFinset

private def list03 : List (Finset (Fin 18)) := [
  {0, 1, 2, 6}, {0, 1, 2, 7}, {0, 1, 3, 4}, {0, 1, 3, 5},
  {0, 1, 4, 6}, {0, 1, 5, 7}, {0, 2, 3, 4}, {0, 2, 3, 5},
  {0, 2, 4, 6}, {0, 2, 5, 7}, {1, 2, 3, 4}, {1, 2, 3, 5},
  {1, 2, 4, 6}, {1, 2, 5, 7}]

private def facets03 : Finset (Finset (Fin 18)) := list03.toFinset

private def list04 : List (Finset (Fin 18)) := [
  {0, 1, 2, 7}, {0, 1, 2, 8}, {0, 1, 3, 4}, {0, 1, 3, 5},
  {0, 1, 4, 6}, {0, 1, 5, 7}, {0, 1, 6, 8}, {0, 2, 3, 4},
  {0, 2, 3, 5}, {0, 2, 4, 6}, {0, 2, 5, 7}, {0, 2, 6, 8},
  {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 4, 6}, {1, 2, 5, 7},
  {1, 2, 6, 8}]

private def facets04 : Finset (Finset (Fin 18)) := list04.toFinset

private def list05 : List (Finset (Fin 18)) := [
  {0, 1, 2, 7}, {0, 1, 2, 8}, {0, 1, 3, 5}, {0, 1, 3, 9},
  {0, 1, 4, 6}, {0, 1, 4, 9}, {0, 1, 5, 7}, {0, 1, 6, 8},
  {0, 2, 3, 4}, {0, 2, 3, 5}, {0, 2, 4, 6}, {0, 2, 5, 7},
  {0, 2, 6, 8}, {0, 3, 4, 9}, {1, 2, 3, 4}, {1, 2, 3, 5},
  {1, 2, 4, 6}, {1, 2, 5, 7}, {1, 2, 6, 8}, {1, 3, 4, 9}]

private def facets05 : Finset (Finset (Fin 18)) := list05.toFinset

private def list06 : List (Finset (Fin 18)) := [
  {0, 1, 2, 7}, {0, 1, 2, 8}, {0, 1, 3, 9}, {0, 1, 3, 10},
  {0, 1, 4, 6}, {0, 1, 4, 9}, {0, 1, 5, 7}, {0, 1, 5, 10},
  {0, 1, 6, 8}, {0, 2, 3, 4}, {0, 2, 3, 5}, {0, 2, 4, 6},
  {0, 2, 5, 7}, {0, 2, 6, 8}, {0, 3, 4, 9}, {0, 3, 5, 10},
  {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 4, 6}, {1, 2, 5, 7},
  {1, 2, 6, 8}, {1, 3, 4, 9}, {1, 3, 5, 10}]

private def facets06 : Finset (Finset (Fin 18)) := list06.toFinset

private def list07 : List (Finset (Fin 18)) := [
  {0, 1, 2, 7}, {0, 1, 2, 8}, {0, 1, 3, 9}, {0, 1, 3, 10},
  {0, 1, 4, 9}, {0, 1, 4, 11}, {0, 1, 5, 7}, {0, 1, 5, 10},
  {0, 1, 6, 8}, {0, 1, 6, 11}, {0, 2, 3, 4}, {0, 2, 3, 5},
  {0, 2, 4, 6}, {0, 2, 5, 7}, {0, 2, 6, 8}, {0, 3, 4, 9},
  {0, 3, 5, 10}, {0, 4, 6, 11}, {1, 2, 3, 4}, {1, 2, 3, 5},
  {1, 2, 4, 6}, {1, 2, 5, 7}, {1, 2, 6, 8}, {1, 3, 4, 9},
  {1, 3, 5, 10}, {1, 4, 6, 11}]

private def facets07 : Finset (Finset (Fin 18)) := list07.toFinset

private def list08 : List (Finset (Fin 18)) := [
  {0, 1, 2, 7}, {0, 1, 2, 8}, {0, 1, 3, 9}, {0, 1, 3, 10},
  {0, 1, 4, 9}, {0, 1, 4, 11}, {0, 1, 5, 7}, {0, 1, 5, 10},
  {0, 1, 6, 8}, {0, 1, 6, 11}, {0, 2, 3, 5}, {0, 2, 3, 12},
  {0, 2, 4, 6}, {0, 2, 4, 12}, {0, 2, 5, 7}, {0, 2, 6, 8},
  {0, 3, 4, 9}, {0, 3, 4, 12}, {0, 3, 5, 10}, {0, 4, 6, 11},
  {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 4, 6}, {1, 2, 5, 7},
  {1, 2, 6, 8}, {1, 3, 4, 9}, {1, 3, 5, 10}, {1, 4, 6, 11},
  {2, 3, 4, 12}]

private def facets08 : Finset (Finset (Fin 18)) := list08.toFinset

private def list09 : List (Finset (Fin 18)) := [
  {0, 1, 2, 7}, {0, 1, 2, 8}, {0, 1, 3, 9}, {0, 1, 3, 10},
  {0, 1, 4, 9}, {0, 1, 4, 11}, {0, 1, 5, 7}, {0, 1, 5, 10},
  {0, 1, 6, 8}, {0, 1, 6, 11}, {0, 2, 3, 12}, {0, 2, 3, 13},
  {0, 2, 4, 6}, {0, 2, 4, 12}, {0, 2, 5, 7}, {0, 2, 5, 13},
  {0, 2, 6, 8}, {0, 3, 4, 9}, {0, 3, 4, 12}, {0, 3, 5, 10},
  {0, 3, 5, 13}, {0, 4, 6, 11}, {1, 2, 3, 4}, {1, 2, 3, 5},
  {1, 2, 4, 6}, {1, 2, 5, 7}, {1, 2, 6, 8}, {1, 3, 4, 9},
  {1, 3, 5, 10}, {1, 4, 6, 11}, {2, 3, 4, 12}, {2, 3, 5, 13}]

private def facets09 : Finset (Finset (Fin 18)) := list09.toFinset

private def list10 : List (Finset (Fin 18)) := [
  {0, 1, 2, 7}, {0, 1, 2, 8}, {0, 1, 3, 9}, {0, 1, 3, 10},
  {0, 1, 4, 9}, {0, 1, 4, 11}, {0, 1, 5, 7}, {0, 1, 5, 10},
  {0, 1, 6, 8}, {0, 1, 6, 11}, {0, 2, 3, 12}, {0, 2, 3, 13},
  {0, 2, 4, 12}, {0, 2, 4, 14}, {0, 2, 5, 7}, {0, 2, 5, 13},
  {0, 2, 6, 8}, {0, 2, 6, 14}, {0, 3, 4, 9}, {0, 3, 4, 12},
  {0, 3, 5, 10}, {0, 3, 5, 13}, {0, 4, 6, 11}, {0, 4, 6, 14},
  {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 4, 6}, {1, 2, 5, 7},
  {1, 2, 6, 8}, {1, 3, 4, 9}, {1, 3, 5, 10}, {1, 4, 6, 11},
  {2, 3, 4, 12}, {2, 3, 5, 13}, {2, 4, 6, 14}]

private def facets10 : Finset (Finset (Fin 18)) := list10.toFinset

private def list11 : List (Finset (Fin 18)) := [
  {0, 1, 2, 7}, {0, 1, 2, 8}, {0, 1, 3, 9}, {0, 1, 3, 10},
  {0, 1, 4, 9}, {0, 1, 4, 11}, {0, 1, 5, 7}, {0, 1, 5, 10},
  {0, 1, 6, 8}, {0, 1, 6, 11}, {0, 2, 3, 12}, {0, 2, 3, 13},
  {0, 2, 4, 12}, {0, 2, 4, 14}, {0, 2, 5, 7}, {0, 2, 5, 13},
  {0, 2, 6, 8}, {0, 2, 6, 14}, {0, 3, 4, 9}, {0, 3, 4, 12},
  {0, 3, 5, 10}, {0, 3, 5, 13}, {0, 4, 6, 11}, {0, 4, 6, 14},
  {1, 2, 3, 5}, {1, 2, 3, 15}, {1, 2, 4, 6}, {1, 2, 4, 15},
  {1, 2, 5, 7}, {1, 2, 6, 8}, {1, 3, 4, 9}, {1, 3, 4, 15},
  {1, 3, 5, 10}, {1, 4, 6, 11}, {2, 3, 4, 12}, {2, 3, 4, 15},
  {2, 3, 5, 13}, {2, 4, 6, 14}]

private def facets11 : Finset (Finset (Fin 18)) := list11.toFinset

private def list12 : List (Finset (Fin 18)) := [
  {0, 1, 2, 7}, {0, 1, 2, 8}, {0, 1, 3, 9}, {0, 1, 3, 10},
  {0, 1, 4, 9}, {0, 1, 4, 11}, {0, 1, 5, 7}, {0, 1, 5, 10},
  {0, 1, 6, 8}, {0, 1, 6, 11}, {0, 2, 3, 12}, {0, 2, 3, 13},
  {0, 2, 4, 12}, {0, 2, 4, 14}, {0, 2, 5, 7}, {0, 2, 5, 13},
  {0, 2, 6, 8}, {0, 2, 6, 14}, {0, 3, 4, 9}, {0, 3, 4, 12},
  {0, 3, 5, 10}, {0, 3, 5, 13}, {0, 4, 6, 11}, {0, 4, 6, 14},
  {1, 2, 3, 15}, {1, 2, 3, 16}, {1, 2, 4, 6}, {1, 2, 4, 15},
  {1, 2, 5, 7}, {1, 2, 5, 16}, {1, 2, 6, 8}, {1, 3, 4, 9},
  {1, 3, 4, 15}, {1, 3, 5, 10}, {1, 3, 5, 16}, {1, 4, 6, 11},
  {2, 3, 4, 12}, {2, 3, 4, 15}, {2, 3, 5, 13}, {2, 3, 5, 16},
  {2, 4, 6, 14}]

private def facets12 : Finset (Finset (Fin 18)) := list12.toFinset

private def list13 : List (Finset (Fin 18)) := [
  {0, 1, 2, 7}, {0, 1, 2, 8}, {0, 1, 3, 9}, {0, 1, 3, 10},
  {0, 1, 4, 9}, {0, 1, 4, 11}, {0, 1, 5, 7}, {0, 1, 5, 10},
  {0, 1, 6, 8}, {0, 1, 6, 11}, {0, 2, 3, 12}, {0, 2, 3, 13},
  {0, 2, 4, 12}, {0, 2, 4, 14}, {0, 2, 5, 7}, {0, 2, 5, 13},
  {0, 2, 6, 8}, {0, 2, 6, 14}, {0, 3, 4, 9}, {0, 3, 4, 12},
  {0, 3, 5, 10}, {0, 3, 5, 13}, {0, 4, 6, 11}, {0, 4, 6, 14},
  {1, 2, 3, 15}, {1, 2, 3, 16}, {1, 2, 4, 15}, {1, 2, 4, 17},
  {1, 2, 5, 7}, {1, 2, 5, 16}, {1, 2, 6, 8}, {1, 2, 6, 17},
  {1, 3, 4, 9}, {1, 3, 4, 15}, {1, 3, 5, 10}, {1, 3, 5, 16},
  {1, 4, 6, 11}, {1, 4, 6, 17}, {2, 3, 4, 12}, {2, 3, 4, 15},
  {2, 3, 5, 13}, {2, 3, 5, 16}, {2, 4, 6, 14}, {2, 4, 6, 17}]

private def facets13 : Finset (Finset (Fin 18)) := list13.toFinset

private theorem checkFacets {ls : List (Finset (Fin 18))}
    {p : Finset (Fin 18) → Prop} [DecidablePred p]
    (h : ls.all (fun t => decide (p t)) = true) :
    ∀ t ∈ ls.toFinset, p t := by
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp h t (List.mem_toFinset.mp ht))

private def list00 : List (Finset (Fin 18)) :=
  [{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}]

private theorem facets00_eq : facets00 = list00.toFinset := by decide
private noncomputable def stepSphere (F G : Finset (Finset (Fin 18)))
    (f : Finset (Fin 18)) (v : Fin 18) (hstep : G = stellate F f v)
    (hf : f ∈ F) (h : ∀ t ∈ F, t.card = 4 ∧ v ∉ t) :
    realization (faces G) ≃ₜ realization (faces F) :=
  hstep ▸ stellateHomeomorph hf (fun t ht => (h t ht).1) (fun t ht => (h t ht).2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private noncomputable def finalSphere : realization (faces facets13) ≃ₜ Sphere 3 :=
  (stepSphere facets12 facets13 {1, 2, 4, 6} 17 (by decide) (by decide)
    (checkFacets (by decide))).trans <|
  (stepSphere facets11 facets12 {1, 2, 3, 5} 16 (by decide) (by decide)
    (checkFacets (by decide))).trans <|
  (stepSphere facets10 facets11 {1, 2, 3, 4} 15 (by decide) (by decide)
    (checkFacets (by decide))).trans <|
  (stepSphere facets09 facets10 {0, 2, 4, 6} 14 (by decide) (by decide)
    (checkFacets (by decide))).trans <|
  (stepSphere facets08 facets09 {0, 2, 3, 5} 13 (by decide) (by decide)
    (checkFacets (by decide))).trans <|
  (stepSphere facets07 facets08 {0, 2, 3, 4} 12 (by decide) (by decide)
    (checkFacets (by decide))).trans <|
  (stepSphere facets06 facets07 {0, 1, 4, 6} 11 (by decide) (by decide)
    (checkFacets (by decide))).trans <|
  (stepSphere facets05 facets06 {0, 1, 3, 5} 10 (by decide) (by decide)
    (checkFacets (by decide))).trans <|
  (stepSphere facets04 facets05 {0, 1, 3, 4} 9 (by decide) (by decide)
    (checkFacets (by decide))).trans <|
  (stepSphere facets03 facets04 {0, 1, 2, 6} 8 (by decide) (by decide)
    (checkFacets (by decide))).trans <|
  (stepSphere facets02 facets03 {0, 1, 2, 5} 7 (by decide) (by decide)
    (checkFacets (by decide))).trans <|
  (stepSphere facets01 facets02 {0, 1, 2, 4} 6 (by decide) (by decide)
    (checkFacets (by decide))).trans <|
  (stepSphere facets00 facets01 {0, 1, 2, 3} 5 (by decide) (by decide)
    (by rw [facets00_eq]; exact checkFacets (by decide))).trans <|
  baseSphere

private def independentVertices : Finset (Fin 18) :=
  Finset.univ.filter (fun i => 7 ≤ i.val)

set_option maxRecDepth 10000 in
private theorem independent_final : Independent (faces facets13) independentVertices := by
  intro i hi j hj hij h
  obtain ⟨t, ht, htij⟩ := h
  have hab : {i, j} ⊆ t ∩ independentVertices := by
    intro k hk
    refine Finset.mem_inter.mpr ⟨htij hk, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  have hall : ∀ t ∈ facets13, (t ∩ independentVertices).card ≤ 1 := by
    exact checkFacets (by decide)
  have hle := Finset.card_le_card hab
  simp [hij] at hle
  have hcard := hall t ht
  omega

set_option maxRecDepth 10000 in
private theorem triangulates_final : TriangulatesThreeSphere (faces facets13) := by
  refine ⟨faces_pure ⟨{0, 1, 2, 7}, by decide⟩ ?_ ?_, ⟨finalSphere⟩⟩
  · exact checkFacets (by decide)
  · intro i
    exact Finset.mem_biUnion.mp (show i ∈ facets13.biUnion id by decide +revert)

section PlanarTopology

open Set Metric
open scoped unitInterval

private def RealLift {A : Type*} [TopologicalSpace A] (f : A → Circle) : Prop :=
  ∃ g : C(A, ℝ), ∀ x, Circle.exp (g x) = f x

private theorem RealLift.homotopy {A : Type*} [TopologicalSpace A] (H : C(I × A, Circle))
    (h : RealLift (fun a => H (0, a))) : RealLift (fun a => H (1, a)) := by
  obtain ⟨g, hg⟩ := h
  let L := Circle.isCoveringMap_exp.liftHomotopy H g (fun a => (hg a).symm)
  exact ⟨L.comp ((ContinuousMap.const A 1).prodMk (.id A)), fun a =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H g (fun a => (hg a).symm)) (1, a)⟩

private theorem no_odd_lift (f : Circle → Circle) (hf : ∀ z, f (-z) = -f z) :
    ¬ RealLift f := by
  rintro ⟨g, hg⟩
  let d (z : Circle) := g (-z) - g z
  have hd : Continuous d := (g.continuous.comp continuous_neg).sub g.continuous
  have he (z : Circle) : Circle.exp (d z) = -1 := by
    change Circle.exp (g (-z) - g z) = -1
    rw [Circle.exp_sub, hg, hg, hf]
    apply Circle.ext
    simp [neg_div]
  have hc := Circle.isCoveringMap_exp.const_of_comp hd
    (fun z w => (he z).trans (he w).symm) 1 (-1)
  have hd0 : d 1 = 0 := by
    have hh : d (-1) = -d 1 := by simp [d]
    linarith
  have hh := he 1
  rw [hd0, Circle.exp_zero] at hh
  exact Circle.neg_ne_self 1 hh.symm

private noncomputable def direction (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]⟩

private theorem direction_neg (z : ℂ) (hz : z ≠ 0) :
    direction (-z) (neg_ne_zero.mpr hz) = -direction z hz := by
  apply Circle.ext
  change -z / (‖-z‖ : ℂ) = -(z / (‖z‖ : ℂ))
  rw [norm_neg, neg_div]

private theorem continuous_direction {A : Type*} [TopologicalSpace A]
    {f : A → ℂ} (hf : Continuous f) (hn : ∀ a, f a ≠ 0) :
    Continuous (fun a => direction (f a) (hn a)) := by
  change Continuous (fun a => (⟨f a / (‖f a‖ : ℂ), _⟩ : Circle))
  apply Continuous.subtype_mk
  exact hf.div (Complex.continuous_ofReal.comp hf.norm)
    (fun a => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn a)))

private abbrev Disk := ↥(closedBall (0 : ℂ) 1)

private def diskCenter : Disk := ⟨0, mem_closedBall_self zero_le_one⟩

private def diskEdge (z : Circle) : Disk :=
  ⟨z, by simp [mem_closedBall, dist_zero_right, z.norm_coe]⟩

private noncomputable def diskPoint (z : Circle) (t : ℝ) (h : |t| ≤ 1) : Disk :=
  ⟨t • (z : ℂ), by
    simpa only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, z.norm_coe,
      mul_one] using h⟩

private theorem continuous_diskEdge : Continuous diskEdge :=
  continuous_subtype_val.subtype_mk _

private theorem continuous_diskPoint (negate : Bool) :
    Continuous (fun p : I × Circle => diskPoint p.2
      (if negate then -(p.1 : ℝ) else (p.1 : ℝ))
      (by cases negate <;> simp [abs_of_nonneg p.1.property.1, p.1.property.2])) := by
  apply Continuous.subtype_mk
  have ht : Continuous (fun p : I × Circle => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hz : Continuous (fun p : I × Circle => (p.2 : ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  cases negate
  · exact ht.smul hz
  · exact ht.neg.smul hz

private theorem disk_center_interior (f : C(Disk, ℂ)) (hf : Function.Injective f) :
    f diskCenter ∈ interior (range f) := by
  by_contra hc
  let c := f diskCenter
  have hn (z : Circle) : f (diskEdge z) ≠ c := by
    intro h
    have h0 := congrArg Subtype.val (hf h)
    exact z.coe_ne_zero h0
  let D (z : Circle) := ‖f (diskEdge z) - c‖
  have hD : Continuous D := ((f.continuous.comp continuous_diskEdge).sub continuous_const).norm
  obtain ⟨z₀, _, hz₀⟩ : ∃ z₀ ∈ (univ : Set Circle), IsMinOn D univ z₀ :=
    isCompact_univ.exists_isMinOn univ_nonempty hD.continuousOn
  have hδ : 0 < D z₀ := norm_pos_iff.mpr (sub_ne_zero.mpr (hn z₀))
  have hnot : ¬ ball c (D z₀) ⊆ range f := by
    intro h
    exact hc (mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (ball_mem_nhds _ hδ) h))
  obtain ⟨y, hy, hyf⟩ := not_subset.mp hnot
  have hyd : ‖c - y‖ < D z₀ := by
    simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hy
  have hA (p : I × Circle) :
      f (diskPoint p.2 p.1 (by simpa [abs_of_nonneg p.1.property.1] using p.1.property.2)) -
        y ≠ 0 := by
    intro he
    exact hyf ⟨_, sub_eq_zero.mp he⟩
  let H₁ : C(I × Circle, Circle) :=
    ⟨fun p => direction _ (hA p), continuous_direction
      ((f.continuous.comp (continuous_diskPoint false)).sub continuous_const) hA⟩
  have h₁ : RealLift (fun a => H₁ (1, a)) := by
    apply RealLift.homotopy
    have h0 : ∀ a : Circle, H₁ (0, a) = H₁ (0, 1) := by
      intro a
      have he (z : Circle) : diskPoint z (0 : I) (by norm_num) = diskCenter := by
        apply Subtype.ext
        change (0 : ℝ) • (z : ℂ) = 0
        simp
      have hEq : f (diskPoint a (0 : I) _) - y = f (diskPoint 1 (0 : I) _) - y :=
        congrArg (fun z => f z - y) ((he a).trans (he 1).symm)
      apply Circle.ext
      exact congrArg (fun z : ℂ => z / (‖z‖ : ℂ)) hEq
    obtain ⟨r, hr⟩ := Circle.exp_surjective (H₁ (0, 1))
    exact ⟨.const _ r, fun a => hr.trans (h0 a).symm⟩
  have hB (p : I × Circle) :
      f (diskEdge p.2) - (c + (1 - (p.1 : ℝ)) • (y - c)) ≠ 0 := by
    intro h
    have hh : D p.2 ≤ ‖y - c‖ := by
      have he : f (diskEdge p.2) - c = (1 - (p.1 : ℝ)) • (y - c) := by
        rw [sub_eq_zero.mp h]
        abel
      change ‖f (diskEdge p.2) - c‖ ≤ ‖y - c‖
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.1.property.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [p.1.property.1])
    exact (not_lt_of_ge ((hz₀ (mem_univ p.2)).trans hh))
      (by simpa [norm_sub_rev] using hyd)
  let H₂ : C(I × Circle, Circle) :=
    ⟨fun p => direction _ (hB p), continuous_direction
      ((f.continuous.comp (continuous_diskEdge.comp continuous_snd)).sub
        (continuous_const.add ((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).smul continuous_const))) hB⟩
  have h₂ : RealLift (fun a => H₂ (1, a)) := by
    apply RealLift.homotopy
    obtain ⟨g, hg⟩ := h₁
    refine ⟨g, fun a => (hg a).trans ?_⟩
    have he : diskPoint a (1 : I) (by norm_num) = diskEdge a := by
      apply Subtype.ext
      change (1 : ℝ) • (a : ℂ) = a
      simp
    apply Circle.ext
    change (f (diskPoint a (1 : I) _) - y) / (‖f (diskPoint a (1 : I) _) - y‖ : ℂ) =
      (f (diskEdge a) - (c + (1 - ((0 : I) : ℝ)) • (y - c))) /
        (‖f (diskEdge a) - (c + (1 - ((0 : I) : ℝ)) • (y - c))‖ : ℂ)
    rw [he]
    simp
  have hC (p : I × Circle) :
      f (diskEdge p.2) - f (diskPoint p.2 (- (p.1 : ℝ))
        (by simpa [abs_of_nonneg p.1.property.1] using p.1.property.2)) ≠ 0 := by
    intro h
    have he := congrArg Subtype.val (hf (sub_eq_zero.mp h))
    change (p.2 : ℂ) = (-(p.1 : ℝ)) • (p.2 : ℂ) at he
    have hz : (1 + (p.1 : ℝ)) • (p.2 : ℂ) = 0 := by
      have hneg : (p.2 : ℂ) = -((p.1 : ℝ) • (p.2 : ℂ)) := he.trans (neg_smul _ _)
      simpa only [add_smul, one_smul] using eq_neg_iff_add_eq_zero.mp hneg
    exact (smul_ne_zero (by linarith [p.1.property.1] : 1 + (p.1 : ℝ) ≠ 0) p.2.coe_ne_zero) hz
  let H₃ : C(I × Circle, Circle) :=
    ⟨fun p => direction _ (hC p), continuous_direction
      ((f.continuous.comp (continuous_diskEdge.comp continuous_snd)).sub
        (f.continuous.comp (continuous_diskPoint true))) hC⟩
  have h₃ : RealLift (fun a => H₃ (1, a)) := by
    apply RealLift.homotopy
    obtain ⟨g, hg⟩ := h₂
    refine ⟨g, fun a => (hg a).trans ?_⟩
    have he : diskPoint a (-((0 : I) : ℝ)) (by norm_num) = diskCenter := by
      apply Subtype.ext
      change (-(0 : ℝ)) • (a : ℂ) = 0
      simp
    apply Circle.ext
    change _ / _ = (f (diskEdge a) - f (diskPoint a (-((0 : I) : ℝ)) _)) /
      (‖f (diskEdge a) - f (diskPoint a (-((0 : I) : ℝ)) _)‖ : ℂ)
    rw [he]
    simp [c]
  apply no_odd_lift (fun a => H₃ (1, a)) ?_ h₃
  intro a
  have he (z : Circle) : diskPoint z (-((1 : I) : ℝ)) (by norm_num) = diskEdge (-z) := by
    apply Subtype.ext
    change (-(1 : ℝ)) • (z : ℂ) = ((-z : Circle) : ℂ)
    simp
  have hh (z : Circle) : H₃ (1, z) =
      direction (f (diskEdge z) - f (diskEdge (-z))) (by simpa only [← he] using hC (1, z)) := by
    apply Circle.ext
    change _ / _ = (f (diskEdge z) - f (diskEdge (-z))) / _
    simp only [he]
  rw [hh, hh]
  have e : f (diskEdge (-a)) - f (diskEdge (- -a)) =
      -(f (diskEdge a) - f (diskEdge (-a))) := by simp
  apply Circle.ext
  change (f (diskEdge (-a)) - f (diskEdge (- -a))) / _ = -(_ / _)
  rw [e, norm_neg, neg_div]

private theorem planar_open {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hc : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let g (z : Disk) : ℂ := x + (r / 2) • (z.val : ℂ)
  have hg (z : Disk) : g z ∈ U := by
    apply hball
    rw [mem_ball, dist_eq_norm]
    change ‖x + (r / 2) • z.val - x‖ < r
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hz : ‖z.val‖ ≤ 1 := by
      simpa only [mem_closedBall, dist_zero_right] using
        (show z.val ∈ closedBall (0 : ℂ) 1 from z.property)
    nlinarith
  have hgc : Continuous g := continuous_const.add (continuous_subtype_val.const_smul (r / 2))
  let F : C(Disk, ℂ) := ⟨f ∘ g, hc.comp_continuous hgc hg⟩
  have hFi : Function.Injective F := by
    intro a b h
    have he := hi (hg a) (hg b) h
    apply Subtype.ext
    apply (smul_right_injective ℂ (by positivity : (r / 2 : ℝ) ≠ 0))
    exact add_left_cancel he
  have hF := mem_interior_iff_mem_nhds.mp (disk_center_interior F hFi)
  have hFx : F diskCenter = f x := by
    change f (x + (r / 2) • (0 : ℂ)) = f x
    simp
  rw [hFx] at hF
  exact Filter.mem_of_superset hF (fun _ hz => by
    obtain ⟨a, rfl⟩ := hz
    exact ⟨g a, hg a, rfl⟩)

private abbrev HasPlaneCharts (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source

private theorem plane_hasCharts : HasPlaneCharts ℂ :=
  fun _ => ⟨OpenPartialHomeomorph.refl _, Set.mem_univ _⟩

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

private noncomputable def sphereChart (p : Sphere 2) : OpenPartialHomeomorph (Sphere 2) ℂ := by
  exact (stereographic' 2 p).transHomeomorph Complex.orthonormalBasisOneI.repr.symm.toHomeomorph

private theorem sphereChart_source (p : Sphere 2) : (sphereChart p).source = {p}ᶜ := by
  change (stereographic' 2 p).source = {p}ᶜ
  exact stereographic'_source (n := 2) p

private theorem sphereChart_target (p : Sphere 2) : (sphereChart p).target = univ := by
  simp [sphereChart, OpenPartialHomeomorph.transHomeomorph, stereographic'_target]

private theorem sphere_hasCharts : HasPlaneCharts (Sphere 2) := by
  intro p
  refine ⟨sphereChart (-p), ?_⟩
  rw [sphereChart_source]
  rintro he
  have hh : p.val = -p.val := congrArg Subtype.val he
  have h0 : p.val = 0 := by
    have he : (2 : ℝ) • p.val = 0 := by simpa [two_smul] using eq_neg_iff_add_eq_zero.mp hh
    exact (smul_eq_zero.mp he).resolve_left (by norm_num)
  have hp : ‖p.val‖ = 1 := by simpa using p.property
  simp [h0] at hp

private theorem charts_transfer {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (hB : HasPlaneCharts B) : HasPlaneCharts A := by
  intro x
  obtain ⟨c, hc⟩ := hB (e x)
  exact ⟨e.transOpenPartialHomeomorph c, hc⟩

private theorem charted_open {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (ha : HasPlaneCharts A) (hb : HasPlaneCharts B)
    {U : Set A} {f : A → B} (hU : IsOpen U) (hc : ContinuousOn f U)
    (hi : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨e, he⟩ := ha x
  obtain ⟨d, hd⟩ := hb (f x)
  let W := U ∩ f ⁻¹' d.source ∩ e.source
  have hW : IsOpen W := (hc.isOpen_inter_preimage hU d.open_source).inter e.open_source
  have hxW : x ∈ W := ⟨⟨hx, hd⟩, he⟩
  have hWe : W ⊆ e.source := inter_subset_right
  have hWf : MapsTo f W d.source := fun _ h => h.1.2
  have hWU : W ⊆ U := fun _ h => h.1.1
  let V := e '' W
  have hV : IsOpen V := e.isOpen_image_of_subset_source hW hWe
  have hVt : V ⊆ e.target := by rintro _ ⟨a, haW, rfl⟩; exact e.mapsTo (hWe haW)
  have hVinv : MapsTo e.symm V W := by
    rintro _ ⟨a, haW, rfl⟩
    simpa [e.left_inv (hWe haW)]
  let g := d ∘ f ∘ e.symm
  have hgc : ContinuousOn g V :=
    d.continuousOn.comp ((hc.mono hWU).comp (e.symm.continuousOn.mono hVt) hVinv)
      (hWf.comp hVinv)
  have hgi : InjOn g V := by
    intro p hp q hq hpq
    have h₁ := d.injOn (hWf (hVinv hp)) (hWf (hVinv hq)) hpq
    have h₂ := hi (hWU (hVinv hp)) (hWU (hVinv hq)) h₁
    exact e.symm.injOn (hVt hp) (hVt hq) h₂
  have hImg : g '' V = d '' (f '' W) := by
    ext y
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨f (e.symm b), ⟨e.symm b, hVinv hb, rfl⟩, rfl⟩
    · rintro ⟨b, ⟨a, haW, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, haW, rfl⟩, by simp [g, e.left_inv (hWe haW)]⟩
  have hopen : IsOpen (f '' W) :=
    (d.isOpen_image_iff_of_subset_source (image_subset_iff.mpr hWf)).mp
      (hImg ▸ planar_open hV hgc hgi)
  exact Filter.mem_of_superset (hopen.mem_nhds ⟨x, hxW, rfl⟩) (image_mono hWU)
end PlanarTopology
section TriangulatedSurface

open Set

private def baryFace {n : ℕ} (s : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∀ i, i ∉ s → x i = 0}

private def baryCell {n : ℕ} (s : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {x ∈ baryFace s | ∀ i ∈ s, 0 < x i}

private theorem baryFace_iff {n : ℕ} {s : Finset (Fin n)} {x : Fin n → ℝ} :
    x ∈ baryFace s ↔ (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ support x ⊆ s := by
  constructor
  · rintro ⟨hn, hs, h⟩
    refine ⟨hn, hs, fun i hi => ?_⟩
    by_contra his
    exact mem_support.mp hi (h i his)
  · rintro ⟨hn, hs, h⟩
    refine ⟨hn, hs, fun i hi => ?_⟩
    by_contra hxi
    exact hi (h (mem_support.mpr hxi))

private theorem support_of_cell {n : ℕ} {s : Finset (Fin n)} {x : Fin n → ℝ}
    (hx : x ∈ baryCell s) : support x = s := by
  exact Finset.Subset.antisymm (baryFace_iff.mp hx.1).2.2
    (fun i hi => mem_support.mpr (ne_of_gt (hx.2 i hi)))

private theorem cell_of_support {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hs : (∑ i, x i) = 1) :
    x ∈ baryCell (support x) :=
  ⟨baryFace_iff.mpr ⟨hx, hs, Finset.Subset.rfl⟩,
    fun i hi => lt_of_le_of_ne (hx i) (mem_support.mp hi).symm⟩

private theorem closed_baryFace {n : ℕ} (s : Finset (Fin n)) : IsClosed (baryFace s) := by
  change IsClosed ({x : Fin n → ℝ | ∀ i, 0 ≤ x i} ∩
    ({x | (∑ i, x i) = 1} ∩ {x | ∀ i, i ∉ s → x i = 0}))
  apply IsClosed.inter
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · apply IsClosed.inter
    · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const

private theorem baryFace_mono {n : ℕ} {s t : Finset (Fin n)} (hst : s ⊆ t) :
    baryFace s ⊆ baryFace t :=
  fun _ h => baryFace_iff.mpr ⟨h.1, h.2.1, (baryFace_iff.mp h).2.2.trans hst⟩

private theorem baryFace_convex {n : ℕ} (s : Finset (Fin n)) : Convex ℝ (baryFace s) := by
  intro x hx y hy a b ha hb hab
  exact ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), by
    change ∑ i, (a * x i + b * y i) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2.1, hy.2.1]
    simpa using hab, fun i hi => by
    change a * x i + b * y i = 0
    simp [hx.2.2 i hi, hy.2.2 i hi]⟩

private theorem baryCell_convex {n : ℕ} (s : Finset (Fin n)) : Convex ℝ (baryCell s) := by
  intro x hx y hy a b ha hb hab
  refine ⟨baryFace_convex s hx.1 hy.1 ha hb hab, fun i hi => ?_⟩
  change 0 < a * x i + b * y i
  rcases ha.eq_or_lt with rfl | ha
  · have h : b = 1 := by linarith
    simpa [h] using hy.2 i hi
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (hx.2 i hi))
      (mul_nonneg hb (hy.1.1 i))

private noncomputable def centroid {n : ℕ} (s : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ s then (s.card : ℝ)⁻¹ else 0

private theorem centroid_cell {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) :
    centroid s ∈ baryCell s := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  refine ⟨⟨fun i => by unfold centroid; split_ifs <;> positivity, ?_,
    fun i hi => by simp [centroid, hi]⟩, fun i hi => by simp [centroid, hi, hc]⟩
  unfold centroid
  rw [← Finset.sum_filter]
  simp [hc.ne']

private theorem baryFace_subset_closure {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) :
    baryFace s ⊆ closure (baryCell s) := by
  intro x hx
  let g (t : ℝ) := (1 - t) • x + t • centroid s
  have hg : Continuous g := (continuous_const.sub continuous_id).smul continuous_const
    |>.add (continuous_id.smul continuous_const)
  have h0 : g 0 = x := by simp [g]
  haveI : (nhdsWithin (0 : ℝ) (Ioo 0 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact ⟨le_rfl, zero_le_one⟩)
  rw [← h0]
  apply mem_closure_of_tendsto ((hg.continuousAt (x := 0)).continuousWithinAt (s := Ioo (0 : ℝ) 1))
  filter_upwards [self_mem_nhdsWithin (s := Ioo (0 : ℝ) 1) (a := 0)] with t ht
  have ht₁ : 0 < t := ht.1
  have ht₂ : 0 ≤ 1 - t := by linarith [ht.2]
  have hc := centroid_cell hs
  refine ⟨baryFace_convex s hx hc.1 ht₂ ht₁.le (by ring), fun i hi => ?_⟩
  exact add_pos_of_nonneg_of_pos (mul_nonneg ht₂ (hx.1 i)) (mul_pos ht₁ (hc.2 i hi))

private noncomputable def coordinatePlane {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) : ℂ :=
  ⟨x i, x j⟩

private theorem coordinatePlane_continuous {n : ℕ} (i j : Fin n) :
    Continuous (coordinatePlane i j) := by
  have hc := Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_apply (A := fun _ : Fin n => ℝ) i).prodMk (continuous_apply j))
  convert hc using 1
  funext x
  exact Complex.ext rfl rfl

private theorem coordinatePlane_inj {n : ℕ} {i j k : Fin n} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) : InjOn (coordinatePlane i j) (baryFace {i, j, k}) := by
  intro x hx y hy h
  have hi : x i = y i := congrArg Complex.re h
  have hj : x j = y j := congrArg Complex.im h
  have hsum (w : Fin n → ℝ) (hw : w ∈ baryFace {i, j, k}) :
      w i + w j + w k = 1 := by
    have hq : ∑ u ∈ ({i, j, k} : Finset _), w u = ∑ u, w u :=
      Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hw.2.2 u hu)
    simpa [Finset.sum_insert, hij, hik, hjk, hw.2.1, add_assoc] using hq
  have hk : x k = y k := by linarith [hsum x hx, hsum y hy]
  funext a
  by_cases hmem : a ∈ ({i, j, k} : Finset _)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> assumption
  · rw [hx.2.2 a hmem, hy.2.2 a hmem]

private noncomputable def planeTriangle {n : ℕ} (i j k : Fin n) (z : ℂ)
    (v : Fin n) : ℝ :=
  if v = i then z.re else if v = j then z.im else if v = k then 1 - z.re - z.im else 0

private def openTriangle : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1}

private theorem open_openTriangle : IsOpen openTriangle := by
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))

private theorem planeTriangle_continuous {n : ℕ} (i j k : Fin n) :
    Continuous (planeTriangle i j k) := by
  apply continuous_pi
  intro v
  unfold planeTriangle
  split_ifs
  · exact Complex.continuous_re
  · exact Complex.continuous_im
  · exact (continuous_const.sub Complex.continuous_re).sub Complex.continuous_im
  · exact continuous_const

private theorem planeTriangle_cell {n : ℕ} {i j k : Fin n} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    MapsTo (planeTriangle i j k) openTriangle (baryCell {i, j, k}) := by
  intro z hz
  have hzi : 0 < z.re := hz.1
  have hzj : 0 < z.im := hz.2.1
  have hzk : 0 < 1 - z.re - z.im := by linarith [hz.2.2]
  refine ⟨⟨fun v => ?_, ?_, fun v hv => ?_⟩, fun v hv => ?_⟩
  · unfold planeTriangle
    split_ifs <;> linarith
  · have hq : ∑ u ∈ ({i, j, k} : Finset _), planeTriangle i j k z u =
        ∑ u, planeTriangle i j k z u :=
      Finset.sum_subset (Finset.subset_univ _) (by
        intro a _ ha
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        simp [planeTriangle, ha.1, ha.2.1, ha.2.2])
    rw [← hq]
    simp [Finset.sum_insert, hij, hik, hjk, hij.symm, hik.symm, hjk.symm, planeTriangle] <;> ring
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [planeTriangle, hv.1, hv.2.1, hv.2.2]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · simpa [planeTriangle] using hzi
    · simpa [planeTriangle, hij.symm] using hzj
    · simpa [planeTriangle, hik.symm, hjk.symm] using hzk

private theorem planeTriangle_left {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (z : ℂ) :
    coordinatePlane i j (planeTriangle i j k z) = z := by
  apply Complex.ext <;> simp [coordinatePlane, planeTriangle, hij.symm]

private theorem planeTriangle_right {n : ℕ} {i j k : Fin n} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) {x : Fin n → ℝ} (hx : x ∈ baryCell {i, j, k}) :
    coordinatePlane i j x ∈ openTriangle ∧
      planeTriangle i j k (coordinatePlane i j x) = x := by
  have hi : 0 < x i := hx.2 i (by simp)
  have hj : 0 < x j := hx.2 j (by simp)
  have hk : 0 < x k := hx.2 k (by simp)
  have hq : ∑ u ∈ ({i, j, k} : Finset _), x u = ∑ u, x u :=
    Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => hx.1.2.2 a ha)
  have hsum : x i + x j + x k = 1 := by
    simpa [Finset.sum_insert, hij, hik, hjk, hx.1.2.1, add_assoc] using hq
  have hmem : coordinatePlane i j x ∈ openTriangle := ⟨hi, hj, by
    change x i + x j < 1
    linarith⟩
  exact ⟨hmem, coordinatePlane_inj hij hik hjk
    ((planeTriangle_cell hij hik hjk hmem).1) hx.1 (planeTriangle_left hij _)⟩

private theorem baryCell_open_in {n : ℕ} {S : Set (Fin n → ℝ)} (s : Finset (Fin n))
    (hs : s.card = 3) (hS : ∀ x ∈ S, (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
      (support x).card ≤ 3) :
    IsOpen (Subtype.val ⁻¹' (baryCell s) : Set S) := by
  have hset : (Subtype.val ⁻¹' (baryCell s) : Set S) =
      ⋂ i ∈ s, {x : S | 0 < x.val i} := by
    ext x
    simp only [mem_preimage, mem_iInter, mem_setOf_eq]
    constructor
    · exact fun h => h.2
    · intro h
      obtain ⟨hn, hsum, hc⟩ := hS x x.property
      have hsub : s ⊆ support x := fun i hi => mem_support.mpr (h i hi).ne'
      have he := Finset.eq_of_subset_of_card_le hsub (hs ▸ hc)
      exact ⟨baryFace_iff.mpr ⟨hn, hsum, he.ge⟩, h⟩
  rw [hset]
  exact s.finite_toSet.isOpen_biInter fun i _ =>
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)

private theorem triangle_in_S_of_meets {n : ℕ} {S : Set (Fin n → ℝ)}
    (hcharts : HasPlaneCharts S) (hclosed : IsClosed S)
    (hS : ∀ x ∈ S, (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ (support x).card ≤ 3)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hmeets : (S ∩ baryCell {i, j, k}).Nonempty) : baryFace {i, j, k} ⊆ S := by
  let A : Set S := Subtype.val ⁻¹' baryCell {i, j, k}
  let B : Set ℂ := planeTriangle i j k ⁻¹' S
  have hcard : ({i, j, k} : Finset (Fin n)).card = 3 := by
    simp [Finset.card_insert_of_notMem, hij, hik, hjk]
  have hopen : IsOpen A := baryCell_open_in _ hcard hS
  have himg : (fun x : S => coordinatePlane i j x.val) '' A = openTriangle ∩ B := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hu, h⟩ := planeTriangle_right hij hik hjk hx
      exact ⟨hu, by change planeTriangle i j k (coordinatePlane i j x.val) ∈ S; rw [h]; exact x.property⟩
    · rintro ⟨hz, hS⟩
      exact ⟨⟨_, hS⟩, planeTriangle_cell hij hik hjk hz, planeTriangle_left hij z⟩
  have hOB : IsOpen (openTriangle ∩ B) := himg ▸
    charted_open hcharts plane_hasCharts hopen
      ((coordinatePlane_continuous i j).comp continuous_subtype_val).continuousOn
      (fun x hx y hy h => Subtype.ext (coordinatePlane_inj hij hik hjk hx.1 hy.1 h))
  have hCB : IsClosed B := hclosed.preimage (planeTriangle_continuous i j k)
  have hconn : IsPreconnected openTriangle := by
    apply Convex.isPreconnected
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).re ∧ 0 < (a • x + b • y).im ∧ _
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul]
    obtain ⟨hx₁, hx₂, hx₃⟩ := hx
    obtain ⟨hy₁, hy₂, hy₃⟩ := hy
    rcases ha.eq_or_lt with rfl | ha
    · have he : b = 1 := by linarith
      simpa [he] using ⟨hy₁, hy₂, hy₃⟩
    · refine ⟨add_pos_of_pos_of_nonneg (mul_pos ha hx₁) (mul_nonneg hb hy₁.le),
        add_pos_of_pos_of_nonneg (mul_pos ha hx₂) (mul_nonneg hb hy₂.le), ?_⟩
      nlinarith [mul_pos ha (sub_pos.mpr hx₃), mul_nonneg hb (sub_nonneg.mpr hy₃.le)]
  have hall : openTriangle ⊆ B := by
    obtain ⟨x, hx, hx'⟩ := hmeets
    obtain ⟨hz, hzp⟩ := planeTriangle_right hij hik hjk hx'
    have hnon : (openTriangle ∩ B).Nonempty := ⟨coordinatePlane i j x, hz, by simpa [B, hzp] using hx⟩
    exact (hconn.subset_left_of_subset_union hOB hCB.isOpen_compl
      (Set.disjoint_left.mpr (fun _ hz hb => hb hz.2))
      (fun z hz => by by_cases hzB : z ∈ B; exacts [Or.inl ⟨hz, hzB⟩, Or.inr hzB])
      (by obtain ⟨z, hz⟩ := hnon; exact ⟨z, hz.1, hz⟩)).trans inter_subset_right
  have hsub : baryCell {i, j, k} ⊆ S := by
    intro x hx
    obtain ⟨hz, hp⟩ := planeTriangle_right hij hik hjk hx
    have h := hall hz
    change planeTriangle i j k (coordinatePlane i j x) ∈ S at h
    rwa [hp] at h
  exact (baryFace_subset_closure (by simp)).trans (closure_minimal hsub hclosed)

private theorem upperPlane_boundary {U : Set ℂ} (hU : IsOpen U)
    (hge : ∀ z ∈ U, 0 ≤ z.im) {z : ℂ} (hz : z ∈ U) : 0 < z.im := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
  let w := z - (r / 2 : ℝ) • Complex.I
  have hw : w ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖z - (r / 2 : ℝ) • Complex.I - z‖ < r
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hh := hge w (hball hw)
  change 0 ≤ (z - (r / 2 : ℝ) • Complex.I).im at hh
  simp only [Complex.sub_im, Complex.smul_im, Complex.I_im, smul_eq_mul, mul_one] at hh
  linarith

private theorem edge_inj {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    InjOn (fun x : Fin n → ℝ => (x i : ℂ)) (baryFace {i, j}) := by
  intro x hx y hy he
  have hi : x i = y i := Complex.ofReal_injective he
  have hsum (w : Fin n → ℝ) (hw : w ∈ baryFace {i, j}) : w i + w j = 1 := by
    have hq : ∑ u ∈ ({i, j} : Finset _), w u = ∑ u, w u :=
      Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hw.2.2 u hu)
    simpa [Finset.sum_insert, hij, hw.2.1] using hq
  have hj : x j = y j := by linarith [hsum x hx, hsum y hy]
  funext k
  by_cases hm : k ∈ ({i, j} : Finset _)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> assumption
  · rw [hx.2.2 k hm, hy.2.2 k hm]

private theorem edge_nowhereDense {n : ℕ} {S : Set (Fin n → ℝ)} (hcharts : HasPlaneCharts S)
    {s : Finset (Fin n)} (hs : s.card = 2) :
    IsNowhereDense (Subtype.val ⁻¹' baryFace s : Set S) := by
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hs
  let U : Set S := interior (Subtype.val ⁻¹' baryFace {i, j})
  apply ((closed_baryFace _).preimage continuous_subtype_val).isNowhereDense_iff.mpr
  refine eq_empty_iff_forall_notMem.mpr (fun x hx => ?_)
  let f (y : S) := (y.val i : ℂ)
  have hsub : U ⊆ (Subtype.val ⁻¹' baryFace {i, j} : Set S) := interior_subset
  have hopen := charted_open hcharts plane_hasCharts (U := U) isOpen_interior
    (f := f) (Complex.continuous_ofReal.comp ((continuous_apply i).comp
      continuous_subtype_val)).continuousOn (fun x hx y hy h =>
        Subtype.ext (edge_inj hij (hsub hx) (hsub hy) h))
  have hin : f x ∈ f '' U := ⟨x, hx, rfl⟩
  have hh := upperPlane_boundary hopen (by rintro z ⟨y, hy, rfl⟩; simp [f]) hin
  simpa [f] using hh

private noncomputable def surfaceTriangles {n : ℕ} (S : Set (Fin n → ℝ)) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (fun s => s.card = 3 ∧ (S ∩ baryCell s).Nonempty)

private theorem mem_surfaceTriangles {n : ℕ} {S : Set (Fin n → ℝ)} {s : Finset (Fin n)} :
    s ∈ surfaceTriangles S ↔ s.card = 3 ∧ (S ∩ baryCell s).Nonempty := by
  classical
  simp [surfaceTriangles]

private theorem triangle_subset_surface {n : ℕ} {S : Set (Fin n → ℝ)}
    (hcharts : HasPlaneCharts S) (hclosed : IsClosed S)
    (hS : ∀ x ∈ S, (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ (support x).card ≤ 3)
    {s : Finset (Fin n)} (hs : s ∈ surfaceTriangles S) : baryFace s ⊆ S := by
  obtain ⟨hc, hmeets⟩ := mem_surfaceTriangles.mp hs
  obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp hc
  exact triangle_in_S_of_meets hcharts hclosed hS hij hik hjk hmeets

private theorem surface_eq_triangles {n : ℕ} (hn : 2 ≤ n) {S : Set (Fin n → ℝ)}
    (hcharts : HasPlaneCharts S) (hcompact : IsCompact S)
    (hS : ∀ x ∈ S, (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ (support x).card ≤ 3) :
    S = realization (faces (surfaceTriangles S)) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hcompact
  let L : Set S := ⋃ s : {t : Finset (Fin n) // t.card = 2}, Subtype.val ⁻¹' baryFace s.val
  have hL : IsMeagre L := isMeagre_iUnion fun s => (edge_nowhereDense hcharts s.property).isMeagre
  let V : Set S := ⋃ s ∈ surfaceTriangles S, Subtype.val ⁻¹' baryFace s
  have hV : IsClosed V := (surfaceTriangles S).finite_toSet.isClosed_biUnion
    (fun s _ => (closed_baryFace s).preimage continuous_subtype_val)
  have hLV : Lᶜ ⊆ V := by
    intro x hx
    obtain ⟨hpos, hsum, hc⟩ := hS x x.property
    have h3 : (support x.val).card = 3 := by
      by_contra hne
      obtain ⟨t, hsub, _, hcard⟩ :=
        Finset.exists_subsuperset_card_eq (Finset.subset_univ (support x.val))
          (show (support x.val).card ≤ 2 by omega) (by simpa using hn)
      apply hx
      exact mem_iUnion.mpr ⟨⟨t, hcard⟩, baryFace_iff.mpr ⟨hpos, hsum, hsub⟩⟩
    have hcell := cell_of_support hpos hsum
    exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr
      ⟨mem_surfaceTriangles.mpr ⟨h3, ⟨x, x.property, hcell⟩⟩, hcell.1⟩⟩
  have hd : Dense Lᶜ := dense_of_mem_residual hL
  have hfull : V = univ := eq_univ_iff_forall.mpr (fun x =>
    closure_minimal hLV hV (hd x))
  ext x
  rw [mem_realization]
  constructor
  · intro hx
    have h : (⟨x, hx⟩ : S) ∈ V := hfull ▸ mem_univ _
    obtain ⟨t, ht, hxt⟩ := by
      simpa only [V, mem_iUnion, mem_preimage] using h
    obtain ⟨hp, hs, hsub⟩ := baryFace_iff.mp hxt
    exact ⟨hp, hs, t, ht, hsub⟩
  · rintro ⟨hp, hs, t, ht, hxt⟩
    exact triangle_subset_surface hcharts hcompact.isClosed hS ht
      (baryFace_iff.mpr ⟨hp, hs, hxt⟩)
private noncomputable def edgeTips {n : ℕ} (F : Finset (Finset (Fin n))) (i j : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun k => {i, j, k} ∈ F)

private theorem mem_edgeTips {n : ℕ} {F : Finset (Finset (Fin n))} {i j k : Fin n} :
    k ∈ edgeTips F i j ↔ {i, j, k} ∈ F := by
  classical
  simp [edgeTips]

private theorem tip_distinct {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : ∀ s ∈ F, s.card = 3) {i j k : Fin n} (hk : k ∈ edgeTips F i j) :
    k ≠ i ∧ k ≠ j := by
  have hc := hF _ (mem_edgeTips.mp hk)
  have hc₂ : ({i, j} : Finset (Fin n)).card ≤ 2 := by
    have h := Finset.card_insert_le (a := i) (s := {j})
    simpa using h
  constructor
  · intro heq
    subst k
    have he : ({i, j, i} : Finset (Fin n)) = {i, j} := by ext; simp; tauto
    rw [he] at hc
    omega
  · intro heq
    subst k
    simp at hc
    omega

private theorem triangle_tip {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : ∀ s ∈ F, s.card = 3) {i j : Fin n} (hij : i ≠ j)
    {t : Finset (Fin n)} (ht : t ∈ F) (hi : i ∈ t) (hj : j ∈ t) :
    ∃ k ∈ edgeTips F i j, t = {i, j, k} := by
  have hsub : ({i, j} : Finset (Fin n)) ⊆ t := by simp [Finset.insert_subset, hi, hj]
  have hne : ¬ t ⊆ ({i, j} : Finset (Fin n)) := by
    intro hh
    have hc := Finset.card_le_card hh
    simp [Finset.card_insert_of_notMem, hij, hF _ ht] at hc
  obtain ⟨k, hk, hout⟩ := Finset.not_subset.mp hne
  have hki : k ≠ i := fun e => hout (by simp [e])
  have hkj : k ≠ j := fun e => hout (by simp [e])
  have hsub₃ : ({i, j, k} : Finset (Fin n)) ⊆ t := by
    simp [Finset.insert_subset, hi, hj, hk]
  have he : ({i, j, k} : Finset (Fin n)) = t := Finset.eq_of_subset_of_card_le hsub₃ (by
    simp [hF _ ht, Finset.card_insert_of_notMem, hij, hki.symm, hkj.symm])
  exact ⟨k, mem_edgeTips.mpr (he ▸ ht), he.symm⟩

private theorem edge_two_or_more {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : ∀ s ∈ F, s.card = 3) (hcharts : HasPlaneCharts (realization (faces F)))
    {i j : Fin n} (hij : i ≠ j) (hne : (edgeTips F i j).Nonempty) :
    2 ≤ (edgeTips F i j).card := by
  by_contra! h
  have hc := hne.card_pos
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (show (edgeTips F i j).card = 1 by omega)
  obtain ⟨hki, hkj⟩ := tip_distinct hF (show k ∈ edgeTips F i j by simp [hk])
  let S := realization (faces F)
  let U : Set S := {x | 0 < x.val i ∧ 0 < x.val j}
  have hU : IsOpen U := (isOpen_lt continuous_const ((continuous_apply i).comp
    continuous_subtype_val)).inter (isOpen_lt continuous_const ((continuous_apply j).comp
      continuous_subtype_val))
  have hsub {x : S} (hx : x ∈ U) : x.val ∈ baryFace {i, j, k} := by
    obtain ⟨hn, hs, t, ht, hxt⟩ := mem_realization.mp x.property
    obtain ⟨l, hl, rfl⟩ := triangle_tip hF hij ht
      (hxt (mem_support.mpr (ne_of_gt hx.1))) (hxt (mem_support.mpr (ne_of_gt hx.2)))
    have he : l = k := by simpa [hk] using hl
    exact baryFace_iff.mpr ⟨hn, hs, he ▸ hxt⟩
  let f (x : S) : ℂ := coordinatePlane i k x.val
  have hopen : IsOpen (f '' U) := charted_open hcharts plane_hasCharts hU
    ((coordinatePlane_continuous i k).comp continuous_subtype_val).continuousOn
    (fun x hx y hy hxy => by
      have he : ({i, k, j} : Finset (Fin n)) = {i, j, k} := by ext; simp; tauto
      exact Subtype.ext (coordinatePlane_inj hki.symm hij hkj
        (he.symm ▸ hsub hx) (he.symm ▸ hsub hy) hxy))
  let m := centroid ({i, j} : Finset (Fin n))
  have hm : m ∈ baryCell {i, j} := centroid_cell (by simp)
  have hmS : m ∈ S := mem_realization.mpr ⟨hm.1.1, hm.1.2.1, {i, j, k},
    mem_edgeTips.mp (by simp [hk]), (support_of_cell hm).le.trans
      (by simp [Finset.insert_subset])⟩
  have hmU : (⟨m, hmS⟩ : S) ∈ U := ⟨hm.2 i (by simp), hm.2 j (by simp)⟩
  have hpos := upperPlane_boundary hopen (by
    rintro _ ⟨x, hx, rfl⟩
    exact (hsub hx).1 k) (show f ⟨m, hmS⟩ ∈ f '' U from ⟨_, hmU, rfl⟩)
  have hzero := hm.1.2.2 k (by simp [hki, hkj])
  exact hpos.ne' hzero

private def fanDomain : Set ℂ := {z | 0 < z.re ∧ z.re + |z.im| < 1}

private noncomputable def fanPoint {n : ℕ} (i j k l : Fin n) (z : ℂ) (v : Fin n) : ℝ :=
  if v = i then z.re else if v = j then 1 - z.re - |z.im|
  else if v = k then max z.im 0 else if v = l then max (-z.im) 0 else 0

private theorem continuous_fanPoint {n : ℕ} (i j k l : Fin n) :
    Continuous (fanPoint i j k l) := by
  apply continuous_pi
  intro v
  unfold fanPoint
  split_ifs
  · exact Complex.continuous_re
  · exact (continuous_const.sub Complex.continuous_re).sub Complex.continuous_im.abs
  · exact Complex.continuous_im.max continuous_const
  · exact Complex.continuous_im.neg.max continuous_const
  · exact continuous_const

private theorem fan_mem_faces {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {z : ℂ} (hz : 0 < z.re ∧ 0 ≤ z.im ∧ z.re + z.im < 1) :
    planeTriangle i k j z ∈ baryFace {i, j, k} := by
  have hn : 0 ≤ 1 - z.re - z.im := by linarith [hz.2.2]
  refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
  · unfold planeTriangle
    split_ifs
    · exact hz.1.le
    · exact hz.2.1
    · exact hn
    · exact le_rfl
  · have hq : ∑ u ∈ ({i, j, k} : Finset _), planeTriangle i k j z u =
        ∑ u, planeTriangle i k j z u :=
      Finset.sum_subset (Finset.subset_univ _) (by
        intro a _ ha
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        simp [planeTriangle, ha.1, ha.2.1, ha.2.2])
    rw [← hq]
    simp [Finset.sum_insert, hij, hik, hjk, hij.symm, hik.symm, hjk.symm, planeTriangle] <;> ring
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [planeTriangle, hv.1, hv.2.1, hv.2.2]

private theorem fan_in_realization {n : ℕ} {F : Finset (Finset (Fin n))}
    {i j k l : Fin n} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hli : l ≠ i) (hlj : l ≠ j) (hkl : k ≠ l)
    (hk : k ∈ edgeTips F i j) (hl : l ∈ edgeTips F i j)
    {z : ℂ} (hz : z ∈ fanDomain) : fanPoint i j k l z ∈ realization (faces F) := by
  obtain ⟨hr, hs⟩ := hz
  by_cases hp : 0 ≤ z.im
  · have he : fanPoint i j k l z = planeTriangle i k j z := by
      funext v
      by_cases hvi : v = i
      · simp [fanPoint, planeTriangle, hvi]
      by_cases hvj : v = j
      · simp [fanPoint, planeTriangle, hvi, hvj, hkj.symm, abs_of_nonneg hp]
      simp [fanPoint, planeTriangle, hvi, hvj, max_eq_left hp, max_eq_right (neg_nonpos.mpr hp)]
    have hf := baryFace_iff.mp (fan_mem_faces hij hki.symm hkj.symm
      (z := z) ⟨hr, hp, by simpa [abs_of_nonneg hp] using hs⟩)
    rw [he]
    exact mem_realization.mpr ⟨hf.1, hf.2.1, _, mem_edgeTips.mp hk, hf.2.2⟩
  · have hp' : z.im ≤ 0 := (lt_of_not_ge hp).le
    let w : ℂ := ⟨z.re, -z.im⟩
    have he : fanPoint i j k l z = planeTriangle i l j w := by
      funext v
      by_cases hvi : v = i
      · simp [fanPoint, planeTriangle, hvi, w]
      by_cases hvj : v = j
      · simp [fanPoint, planeTriangle, hvi, hvj, hlj.symm, w, abs_of_nonpos hp']
      by_cases hvk : v = k
      · simp [fanPoint, planeTriangle, hvk, hki, hkj, hkl, max_eq_right hp']
      simp [fanPoint, planeTriangle, hvi, hvj, hvk, w, max_eq_right hp',
        max_eq_left (neg_nonneg.mpr hp')]
    have hf := baryFace_iff.mp (fan_mem_faces hij hli.symm hlj.symm (z := w)
      ⟨hr, by exact neg_nonneg.mpr hp', by simpa [w, abs_of_nonpos hp'] using hs⟩)
    rw [he]
    exact mem_realization.mpr ⟨hf.1, hf.2.1, _, mem_edgeTips.mp hl, hf.2.2⟩

private theorem edge_two_or_less {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : ∀ s ∈ F, s.card = 3) (hcharts : HasPlaneCharts (realization (faces F)))
    {i j : Fin n} (hij : i ≠ j) : (edgeTips F i j).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨s, hsub, hc⟩ := Finset.exists_subset_card_eq (show 3 ≤ (edgeTips F i j).card by omega)
  obtain ⟨k, l, p, hkl, hkp, hlp, rfl⟩ := Finset.card_eq_three.mp hc
  have hk := hsub (show k ∈ ({k, l, p} : Finset _) by simp)
  have hl := hsub (show l ∈ ({k, l, p} : Finset _) by simp)
  have hp := hsub (show p ∈ ({k, l, p} : Finset _) by simp)
  obtain ⟨hki, hkj⟩ := tip_distinct hF hk
  obtain ⟨hli, hlj⟩ := tip_distinct hF hl
  obtain ⟨hpi, hpj⟩ := tip_distinct hF hp
  let S := realization (faces F)
  have hdom : IsOpen fanDomain :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (Complex.continuous_re.add Complex.continuous_im.abs) continuous_const)
  have hfmem := @fan_in_realization n F i j k l hij hki hkj hli hlj hkl hk hl
  let f : ℂ → S := fun z => if hz : z ∈ fanDomain then ⟨fanPoint i j k l z, hfmem hz⟩
    else ⟨centroid {i, j, k}, by
      obtain ⟨hn, hs, hsub⟩ := baryFace_iff.mp (centroid_cell
        (s := ({i, j, k} : Finset _)) (by simp)).1
      exact mem_realization.mpr ⟨hn, hs, _, mem_edgeTips.mp hk, hsub⟩⟩
  have hfval {z} (hz : z ∈ fanDomain) : (f z).val = fanPoint i j k l z := by simp [f, hz]
  have hfc : ContinuousOn f fanDomain := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_induced_rng.mpr
    change Continuous (fun z : fanDomain => (f z.val).val)
    exact ((continuous_fanPoint i j k l).comp continuous_subtype_val).congr
      (fun z => (hfval z.property).symm)
  have hfi : InjOn f fanDomain := by
    intro x hx y hy he
    have hh := (hfval hx).symm.trans ((congrArg Subtype.val he).trans (hfval hy))
    apply Complex.ext
    · have hi := congrFun hh i
      simpa [fanPoint] using hi
    · have h₁ := congrFun hh k
      have h₂ := congrFun hh l
      simp [fanPoint, hki, hkj, hli, hlj, hkl.symm] at h₁ h₂
      rcases le_total 0 x.im with hx' | hx' <;> rcases le_total 0 y.im with hy' | hy' <;>
        simp [max_eq_left, max_eq_right, hx', hy', neg_nonpos, neg_nonneg] at h₁ h₂ <;> linarith
  have huv : IsOpen (f '' fanDomain) := charted_open plane_hasCharts hcharts hdom hfc hfi
  let b : ℂ := ⟨1 / 2, 0⟩
  have hb : b ∈ fanDomain := by norm_num [b, fanDomain]
  let g (t : ℝ) := planeTriangle i p j ⟨1 / 2, t⟩
  have hgm (t : ℝ) (ht : t ∈ Ico 0 (1 / 2 : ℝ)) : g t ∈ S := by
    have htri : (⟨1 / 2, t⟩ : ℂ).re + (⟨1 / 2, t⟩ : ℂ).im < 1 := by linarith [ht.2]
    have hface := baryFace_iff.mp (fan_mem_faces hij hpi.symm hpj.symm
      (z := ⟨1 / 2, t⟩) ⟨by norm_num, ht.1, htri⟩)
    exact mem_realization.mpr ⟨hface.1, hface.2.1, _, mem_edgeTips.mp hp, hface.2.2⟩
  let G : Ico 0 (1 / 2 : ℝ) → S := fun t => ⟨g t.val, hgm _ t.property⟩
  let z₀ : Ico 0 (1 / 2 : ℝ) := ⟨0, by norm_num⟩
  have hG : Continuous G := by
    apply Continuous.subtype_mk
    exact (planeTriangle_continuous i p j).comp
      (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk continuous_subtype_val))
  have hGb : G z₀ = f b := by
    apply Subtype.ext
    rw [hfval hb]
    funext v
    change planeTriangle i p j ⟨1 / 2, 0⟩ v = fanPoint i j k l b v
    by_cases hvi : v = i
    · simp [planeTriangle, fanPoint, b, hvi]
    by_cases hvj : v = j
    · simp [planeTriangle, fanPoint, b, hvi, hvj, hpj.symm]
    simp [planeTriangle, fanPoint, b, hvi, hvj]
  have hGa : IsOpen (G ⁻¹' (f '' fanDomain)) := huv.preimage hG
  have hGz : z₀ ∈ G ⁻¹' (f '' fanDomain) := by
    show G z₀ ∈ f '' fanDomain
    rw [hGb]
    exact ⟨b, hb, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hGa z₀ hGz
  let t : Ico 0 (1 / 2 : ℝ) := ⟨min (r / 2) (1 / 4), by
    exact ⟨le_min (by positivity) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩⟩
  have ht : 0 < t.val := lt_min (by positivity) (by norm_num)
  have htball : t ∈ Metric.ball z₀ r := by
    change dist t.val (0 : ℝ) < r
    rw [dist_zero_right, Real.norm_of_nonneg ht.le]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨z, hz, he⟩ := hball htball
  have he' := congrFun ((hfval hz).symm.trans (congrArg Subtype.val he)) p
  change fanPoint i j k l z p = planeTriangle i p j ⟨1 / 2, t.val⟩ p at he'
  simp [fanPoint, planeTriangle, hpi, hpj, hkp.symm, hlp.symm] at he'
  linarith
end TriangulatedSurface
section PuncturedSurface

open Set
open scoped unitInterval

private noncomputable def puncturedPlane {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ Sphere 2) (x : X) : ↥({x}ᶜ : Set X) ≃ₜ ℂ := by
  let c := sphereChart (e x)
  have hsource : e '' ({x}ᶜ : Set X) = c.source := by
    rw [sphereChart_source]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact fun he => hz (e.injective he)
    · intro h
      exact ⟨e.symm y, fun hy => h (by simpa using congrArg e hy), e.apply_symm_apply y⟩
  exact ((e.image _).trans (Homeomorph.setCongr hsource)).trans
    (c.toHomeomorphSourceTarget.trans ((Homeomorph.setCongr (sphereChart_target _)).trans
      (Homeomorph.Set.univ _)))

private theorem addCircle_puncture_lift {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ Sphere 2) (x : X) (f : C(↥({x}ᶜ : Set X), AddCircle (1 : ℝ))) :
    ∃ g : C(↥({x}ᶜ : Set X), ℝ), ∀ y, (g y : AddCircle (1 : ℝ)) = f y := by
  let p := puncturedPlane e x
  let P := ↥({x}ᶜ : Set X)
  let H : C(I × P, AddCircle (1 : ℝ)) := ⟨fun z => f (p.symm ((z.1 : ℝ) • p z.2)), by
    apply f.continuous.comp (p.symm.continuous.comp _)
    exact (continuous_subtype_val.comp continuous_fst).smul (p.continuous.comp continuous_snd)⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : AddCircle (1 : ℝ)) = f (p.symm 0) :=
    QuotientAddGroup.mk_surjective (f (p.symm 0))
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let L := cov.liftHomotopy H (.const P r) (fun a => by
    change f (p.symm (((0 : I) : ℝ) • p a)) = (r : AddCircle (1 : ℝ))
    simpa using hr.symm)
  refine ⟨L.comp ((ContinuousMap.const P 1).prodMk (.id P)), fun a => ?_⟩
  have h := congrFun (cov.liftHomotopy_lifts H (.const P r) (fun a => by
    change f (p.symm (((0 : I) : ℝ) • p a)) = (r : AddCircle (1 : ℝ))
    simpa using hr.symm)) (1, a)
  change ((L (1, a) : ℝ) : AddCircle (1 : ℝ)) = f (p.symm (((1 : I) : ℝ) • p a)) at h
  change ((L (1, a) : ℝ) : AddCircle (1 : ℝ)) = f a
  simpa using h

private noncomputable def cutMin {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty)
    (x : Fin n → ℝ) : ℝ := s.inf' hs x

private noncomputable def trimFace {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty)
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (x i - if i ∈ s then cutMin s hs x else 0) / (1 - 3 * cutMin s hs x)

private theorem cutMin_nonneg {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ cutMin s hs x :=
  Finset.le_inf' _ _ (fun i _ => hx i)

private theorem trimFace_eq {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hm : ¬ s ⊆ support x) :
    trimFace s hs x = x := by
  obtain ⟨i, hi, hix⟩ := Finset.not_subset.mp hm
  have hz : x i = 0 := by simpa [mem_support] using hix
  have hmin : cutMin s hs x ≤ x i := Finset.inf'_le x hi
  have hzero : cutMin s hs x = 0 :=
    le_antisymm (hz ▸ hmin) (cutMin_nonneg hs hx)
  funext j
  simp [trimFace, hzero]

private theorem trimFace_props {n : ℕ} {s : Finset (Fin n)}
    (hs : s.Nonempty) (hs₃ : s.card = 3)
    {x : Fin n → ℝ} (hn : ∀ i, 0 ≤ x i) (hsum : (∑ i, x i) = 1)
    (hne : x ≠ centroid s) :
    0 < 1 - 3 * cutMin s hs x ∧
      (∀ i, 0 ≤ trimFace s hs x i) ∧ (∑ i, trimFace s hs x i) = 1 ∧
      support (trimFace s hs x) ⊆ support x ∧ ¬ s ⊆ support (trimFace s hs x) := by
  let m := cutMin s hs x
  let w (i : Fin n) := x i - if i ∈ s then m else 0
  have hmin (i : Fin n) (hi : i ∈ s) : m ≤ x i := Finset.inf'_le x hi
  have hnon (i : Fin n) : 0 ≤ w i := by
    by_cases hi : i ∈ s
    · simpa [w, hi] using sub_nonneg.mpr (hmin i hi)
    · simpa [w, hi] using hn i
  have hw : ∑ i, w i = 1 - 3 * m := by
    simp only [w, Finset.sum_sub_distrib, hsum]
    rw [← Finset.sum_filter]
    simp [hs₃]
  have hwpos : 0 < 1 - 3 * m := by
    apply lt_of_le_of_ne
    · rw [← hw]
      exact Finset.sum_nonneg (fun i _ => hnon i)
    · intro h
      have hzero : ∀ i, w i = 0 := by
        intro i
        exact le_antisymm ((hw.trans h.symm) ▸ Finset.single_le_sum (f := w)
          (fun j _ => hnon j) (Finset.mem_univ i)) (hnon i)
      have hm : m = 1 / 3 := by linarith
      apply hne
      funext i
      by_cases hi : i ∈ s
      · have he := hzero i
        simp only [w, if_pos hi, sub_eq_zero] at he
        rw [he, hm]
        norm_num [centroid, hi, hs₃]
      · simpa [w, centroid, hi] using hzero i
  refine ⟨hwpos, fun i => div_nonneg (hnon i) hwpos.le, ?_, ?_, ?_⟩
  · change (∑ i, w i / (1 - 3 * m)) = 1
    rw [← Finset.sum_div, hw, div_self hwpos.ne']
  · intro i hi
    by_contra h
    have hz : x i = 0 := by simpa [mem_support] using h
    have hwz : w i = 0 := by
      by_cases his : i ∈ s
      · have hmz : m = 0 := le_antisymm (hz ▸ hmin i his) (cutMin_nonneg hs hn)
        simp [w, hz, his, hmz]
      · simp [w, hz, his]
    exact mem_support.mp hi (show w i / (1 - 3 * m) = 0 by simp [hwz])
  · obtain ⟨i, hi, hmi⟩ := Finset.exists_mem_eq_inf' hs x
    intro h
    exact mem_support.mp (h hi) (by simp [trimFace, hi, cutMin, hmi])

private theorem trimFace_continuousOn {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty)
    {U : Set (Fin n → ℝ)} (hU : ∀ x ∈ U, 0 < 1 - 3 * cutMin s hs x) :
    ContinuousOn (trimFace s hs) U := by
  rw [continuousOn_pi]
  intro i
  have hm : Continuous (cutMin s hs) := by
    have he := Continuous.finset_inf' hs
      (fun j _ => (continuous_apply j : Continuous (fun x : Fin n → ℝ => x j)))
    exact he.congr (fun x => by simp [cutMin, Finset.inf'_apply])
  unfold trimFace
  have hnum : Continuous (fun x : Fin n → ℝ => x i - if i ∈ s then cutMin s hs x else 0) := by
    apply Continuous.sub (continuous_apply i)
    split_ifs
    · exact hm
    · exact continuous_const
  exact hnum.continuousOn.div (continuous_const.sub (hm.const_mul 3)).continuousOn
    (fun x hx => (hU x hx).ne')

end PuncturedSurface
section EdgeIntegration

open Set
open scoped unitInterval

private noncomputable def potential {n : ℕ} (a : Fin n → Fin n → ℤ)
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, x j * (a i j : ℝ)

private theorem potential_shift {n : ℕ} {a : Fin n → Fin n → ℤ} {x : Fin n → ℝ}
    (hsum : (∑ j, x j) = 1) {i j : Fin n}
    (h : ∀ k ∈ support x, a i k = a i j + a j k) :
    potential a x i - potential a x j = (a i j : ℝ) := by
  rw [potential, potential, ← Finset.sum_sub_distrib]
  have he (k : Fin n) : x k * (a i k : ℝ) - x k * (a j k : ℝ) =
      x k * (a i j : ℝ) := by
    by_cases hk : k ∈ support x
    · rw [h k hk, Int.cast_add]; ring
    · have hz : x k = 0 := by simpa [mem_support] using hk
      simp [hz]
  simp_rw [he]
  rw [← Finset.sum_mul, hsum, one_mul]

private theorem potential_coe_eq {n : ℕ} {a : Fin n → Fin n → ℤ} {x : Fin n → ℝ}
    (hsum : (∑ j, x j) = 1) {i j : Fin n}
    (h : ∀ k ∈ support x, a i k = a i j + a j k) :
    (potential a x i : AddCircle (1 : ℝ)) = (potential a x j : AddCircle (1 : ℝ)) := by
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub, potential_shift hsum h, AddCircle.coe_eq_zero_iff]
  exact ⟨a i j, by simp [zsmul_eq_mul]⟩

private theorem empty_support_sum {n : ℕ} {x : Fin n → ℝ}
    (hs : (∑ i, x i) = 1) : (support x).Nonempty := by
  by_contra hn
  have he (i : Fin n) : x i = 0 := by
    by_contra hx
    exact hn ⟨i, mem_support.mpr hx⟩
  simp [he] at hs

private noncomputable def segmentPoint {n : ℕ} (i j : Fin n) (t : ℝ) : Fin n → ℝ :=
  (1 - t) • centroid {i} + t • centroid {j}

private theorem segmentPoint_mem {n : ℕ} {i j : Fin n} {t : ℝ} (ht : t ∈ I) :
    segmentPoint i j t ∈ baryFace {i, j} := by
  have hi : centroid {i} ∈ baryFace {i, j} :=
    baryFace_mono (by simp [Finset.singleton_subset_iff]) (centroid_cell (by simp)).1
  have hj : centroid {j} ∈ baryFace {i, j} :=
    baryFace_mono (by simp [Finset.singleton_subset_iff]) (centroid_cell (by simp)).1
  exact baryFace_convex _ hi hj (by linarith [ht.2]) ht.1 (by ring)

private theorem integrate_edges {n : ℕ} {F : Finset (Finset (Fin n))}
    {s : Finset (Fin n)} (hs₃ : s.card = 3) (hs : s ∈ F)
    (e : realization (faces F) ≃ₜ Sphere 2)
    (hF : ∀ t ∈ F, t.card = 3)
    (hverts : ∀ i : Fin n, centroid {i} ∈ realization (faces F))
    (a : Fin n → Fin n → ℤ) (haa : ∀ i, a i i = 0) (has : ∀ i j, a i j = -a j i)
    (hrel : ∀ t ∈ F, t ≠ s → ∀ i ∈ t, ∀ j ∈ t, ∀ k ∈ t, a i k = a i j + a j k) :
    ∃ b : Fin n → ℝ, ∀ i j, (edgeTips F i j).Nonempty → b j - b i = (a i j : ℝ) := by
  let S := realization (faces F)
  have hsn : s.Nonempty := Finset.card_pos.mp (by omega)
  let c : S := ⟨centroid s, by
    obtain ⟨hn, ht, hsub⟩ := baryFace_iff.mp (centroid_cell hsn).1
    exact mem_realization.mpr ⟨hn, ht, s, hs, hsub⟩⟩
  let P := ↥({c}ᶜ : Set S)
  let q (x : P) := trimFace s hsn x.val.val
  have hprops (x : P) := trimFace_props hsn hs₃ x.val.property.1 x.val.property.2.1
    (fun he => x.property (Subtype.ext he))
  have hqc : Continuous q := by
    have hcont := trimFace_continuousOn hsn
      (U := {x : Fin n → ℝ | 0 < 1 - 3 * cutMin s hsn x}) (fun _ h => h)
    exact hcont.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      (fun x => (hprops x).1)
  have hrelq (x : P) {i j k : Fin n} (hi : i ∈ support (q x)) (hj : j ∈ support (q x))
      (hk : k ∈ support (q x)) : a i k = a i j + a j k := by
    by_cases hij : i = j
    · simp [hij, haa]
    by_cases hik : i = k
    · subst k
      rw [haa, has i j]
      ring
    by_cases hjk : j = k
    · simp [hjk, haa]
    obtain ⟨hn, hsum, t, ht, hxt⟩ := mem_realization.mp x.val.property
    have hsub := (hprops x).2.2.2.1
    have h₁ : ({i, j, k} : Finset (Fin n)) ⊆ support (q x) := by
      simp [Finset.insert_subset, hi, hj, hk]
    have h₂ := h₁.trans (hsub.trans hxt)
    have hcard : ({i, j, k} : Finset (Fin n)).card = 3 := by
      simp [Finset.card_insert_of_notMem, hij, hik, hjk]
    have htcard : t.card = 3 := hF t ht
    have he : {i, j, k} = t := Finset.eq_of_subset_of_card_le h₂ (hcard ▸ htcard.le)
    have hts : t ≠ s := fun h => (hprops x).2.2.2.2
      (show s ⊆ support (q x) from (he.trans h) ▸ h₁)
    exact hrel t ht hts i (hxt (hsub hi)) j (hxt (hsub hj)) k (hxt (hsub hk))
  let pick (x : P) : Fin n := (empty_support_sum (hprops x).2.2.1).choose
  have hpick (x : P) : pick x ∈ support (q x) :=
    (empty_support_sum (hprops x).2.2.1).choose_spec
  let g (x : P) : AddCircle (1 : ℝ) := potential a (q x) (pick x)
  have hloc (i : Fin n) : Continuous (fun x : P => potential a (q x) i) :=
    continuous_finsetSum _ (fun j _ => ((continuous_apply j).comp hqc).mul continuous_const)
  have hg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    have hO : IsOpen {y : P | 0 < q y (pick x)} :=
      isOpen_lt continuous_const ((continuous_apply (pick x)).comp hqc)
    have hx : x ∈ {y : P | 0 < q y (pick x)} := lt_of_le_of_ne
      ((hprops x).2.1 _) (mem_support.mp (hpick x)).symm
    apply (((AddCircle.isCoveringMap_coe (1 : ℝ)).continuous).comp (hloc (pick x))).continuousAt.congr
    filter_upwards [hO.mem_nhds hx] with y hy
    apply potential_coe_eq (hprops y).2.2.1
    exact fun k hk => hrelq y (mem_support.mpr (ne_of_gt hy)) (hpick y) hk
  obtain ⟨b, hb⟩ := addCircle_puncture_lift e c ⟨g, hg⟩
  have hsmall {x : Fin n → ℝ} (hx : (support x).card ≤ 2) : x ≠ centroid s := by
    intro h
    rw [h, support_of_cell (centroid_cell hsn), hs₃] at hx
    omega
  let v (i : Fin n) : P := ⟨⟨centroid {i}, hverts i⟩, fun he =>
    hsmall (x := centroid {i}) (by rw [support_of_cell (centroid_cell (by simp))]; simp)
      (congrArg Subtype.val he)⟩
  refine ⟨fun i => b (v i), fun i j he => ?_⟩
  by_cases hij : i = j
  · simp [hij, haa]
  obtain ⟨k, hk⟩ := he
  have hcard : ({i, j} : Finset (Fin n)).card = 2 := by
    simp [Finset.card_insert_of_notMem, hij]
  have hm (t : I) := baryFace_iff.mp (segmentPoint_mem (i := i) (j := j) t.property)
  let p (t : I) : P := ⟨⟨segmentPoint i j t, mem_realization.mpr
    ⟨(hm t).1, (hm t).2.1, {i, j, k}, mem_edgeTips.mp hk,
      (hm t).2.2.trans (by simp [Finset.insert_subset])⟩⟩,
    fun he => hsmall ((Finset.card_le_card (hm t).2.2).trans hcard.le)
      (congrArg Subtype.val he)⟩
  have hp : Continuous p := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have hq (t : I) : q (p t) = segmentPoint i j t := by
    apply trimFace_eq hsn (hm t).1
    intro hh
    have hc := Finset.card_le_card (hh.trans (hm t).2.2)
    omega
  have hl (t : I) : (potential a (q (p t)) i : AddCircle (1 : ℝ)) = g (p t) := by
    apply potential_coe_eq (hprops (p t)).2.2.1
    intro l hl
    change l ∈ support (q (p t)) at hl
    have hsub := (hm t).2.2
    have h₁ := hsub (hq t ▸ hpick (p t))
    have h₂ := hsub (hq t ▸ hl)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with h₁ | h₁
    · simp [h₁, haa]
    · rcases h₂ with h₂ | h₂
      · rw [h₁, h₂, haa, has i j]
        ring
      · simp [h₁, h₂, haa]
  let d (t : I) := b (p t) - potential a (q (p t)) i
  have hd : Continuous d := (b.continuous.comp hp).sub ((hloc i).comp hp)
  have hdc (t : I) : (d t : AddCircle (1 : ℝ)) = 0 := by
    change ((b (p t) - potential a (q (p t)) i : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [AddCircle.coe_sub, hb, hl]
    exact sub_self _
  have he := (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp hd
    (fun t u => (hdc t).trans (hdc u).symm) 0 1
  have hp₀ : p 0 = v i := by
    apply Subtype.ext
    apply Subtype.ext
    change segmentPoint i j 0 = centroid {i}
    simp [segmentPoint]
  have hp₁ : p 1 = v j := by
    apply Subtype.ext
    apply Subtype.ext
    change segmentPoint i j 1 = centroid {j}
    simp [segmentPoint]
  have hval (l : Fin n) : potential a (centroid {l}) i = (a i l : ℝ) := by
    unfold potential
    simp only [centroid, Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, inv_one]
    simp_rw [ite_mul, one_mul, zero_mul]
    simp
  change b (p 0) - potential a (q (p 0)) i = b (p 1) - potential a (q (p 1)) i at he
  rw [hq, hq, hp₀, hp₁] at he
  have ht₀ : segmentPoint i j 0 = centroid {i} := by simp [segmentPoint]
  have ht₁ : segmentPoint i j 1 = centroid {j} := by simp [segmentPoint]
  change b (v i) - potential a (segmentPoint i j 0) i =
    b (v j) - potential a (segmentPoint i j 1) i at he
  rw [ht₀, ht₁, hval, hval, haa, Int.cast_zero, sub_zero] at he
  linarith

end EdgeIntegration
section EulerCount

private def surfaceEdges {n : ℕ} (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  F.biUnion (fun t => t.powersetCard 2)

private theorem edge_of_tips {n : ℕ} {F : Finset (Finset (Fin n))} {i j : Fin n}
    (hij : i ≠ j) (h : (edgeTips F i j).Nonempty) : {i, j} ∈ surfaceEdges F := by
  obtain ⟨k, hk⟩ := h
  exact Finset.mem_biUnion.mpr ⟨{i, j, k}, mem_edgeTips.mp hk,
    Finset.mem_powersetCard.mpr ⟨by simp [Finset.insert_subset],
      by simp [Finset.card_insert_of_notMem, hij]⟩⟩

private theorem edge_card {n : ℕ} {F : Finset (Finset (Fin n))} {e : Finset (Fin n)}
    (he : e ∈ surfaceEdges F) : e.card = 2 := by
  obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp he
  exact (Finset.mem_powersetCard.mp h).2

private structure OrderedEdge {n : ℕ} (s : Finset (Fin n)) where
  left : Fin n
  right : Fin n
  lt : left < right
  eq_pair : s = {left, right}

private noncomputable def orderedEdge {n : ℕ} {F : Finset (Finset (Fin n))}
    (e : surfaceEdges F) : OrderedEdge e.val := by
  apply Classical.choice
  obtain ⟨i, j, hij, h⟩ := Finset.card_eq_two.mp (edge_card e.property)
  rcases lt_or_gt_of_ne hij with hi | hi
  · exact ⟨⟨i, j, hi, h⟩⟩
  · exact ⟨⟨j, i, hi, h.trans (by ext; simp; tauto)⟩⟩

private noncomputable def signedEdge {n : ℕ} {F : Finset (Finset (Fin n))} (i j : Fin n) :
    ((surfaceEdges F) → ℚ) →ₗ[ℚ] ℚ :=
  if he : {i, j} ∈ surfaceEdges F then
    if i < j then LinearMap.proj ⟨_, he⟩ else -LinearMap.proj ⟨_, he⟩
  else 0

private theorem signedEdge_diag {n : ℕ} {F : Finset (Finset (Fin n))}
    (b : surfaceEdges F → ℚ) (i : Fin n) : signedEdge i i b = 0 := by
  have hm : ({i} : Finset (Fin n)) ∉ surfaceEdges F := by
    intro h
    have hc := edge_card h
    simp at hc
  simp [signedEdge, hm]

private theorem signedEdge_anti {n : ℕ} {F : Finset (Finset (Fin n))}
    (b : surfaceEdges F → ℚ) (i j : Fin n) : signedEdge i j b = -signedEdge j i b := by
  by_cases hij : i = j
  · simp [hij, signedEdge_diag]
  have he : ({i, j} : Finset (Fin n)) = {j, i} := by ext; simp; tauto
  by_cases hm : ({i, j} : Finset (Fin n)) ∈ surfaceEdges F
  · have hm' := he ▸ hm
    have hv : b ⟨_, hm⟩ = b ⟨_, hm'⟩ := congrArg b (Subtype.ext he)
    rcases lt_or_gt_of_ne hij with h | h
    · simp [signedEdge, hm, hm', h, h.not_gt, hv]
    · simp [signedEdge, hm, hm', h, h.not_gt, hv]
  · have hm' : ({j, i} : Finset (Fin n)) ∉ surfaceEdges F := he ▸ hm
    simp [signedEdge, hm, hm']

private structure TriangleOrder {n : ℕ} (s : Finset (Fin n)) where
  a : Fin n
  b : Fin n
  c : Fin n
  eq_triple : s = {a, b, c}

private noncomputable def orderTriangle {n : ℕ} {s : Finset (Fin n)} (h : s.card = 3) :
    TriangleOrder s := by
  apply Classical.choice
  obtain ⟨a, b, c, _, _, _, h⟩ := Finset.card_eq_three.mp h
  exact ⟨⟨a, b, c, h⟩⟩

private noncomputable def edgeCurvature {n : ℕ} {F : Finset (Finset (Fin n))}
    (hs : ∀ t ∈ F, t.card = 3) (s : Finset (Fin n)) :
    (surfaceEdges F → ℚ) →ₗ[ℚ] (F.erase s → ℚ) :=
  LinearMap.pi fun t =>
    let v := orderTriangle (hs t.val (Finset.mem_erase.mp t.property).2)
    signedEdge v.a v.b + signedEdge v.b v.c - signedEdge v.a v.c

private noncomputable def vertexDifference {n : ℕ} (F : Finset (Finset (Fin n))) :
    (Fin n → ℚ) →ₗ[ℚ] (surfaceEdges F → ℚ) :=
  LinearMap.pi fun e => LinearMap.proj (R := ℚ) (φ := fun _ : Fin n => ℚ) (orderedEdge e).right -
    LinearMap.proj (R := ℚ) (φ := fun _ : Fin n => ℚ) (orderedEdge e).left

private theorem rational_curvature_zero {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : ∀ t ∈ F, t.card = 3) {s : Finset (Fin n)} (q : surfaceEdges F → ℚ)
    (hq : edgeCurvature hF s q = 0)
    (t : Finset (Fin n)) (ht : t ∈ F) (hts : t ≠ s)
    (i : Fin n) (hi : i ∈ t) (j : Fin n) (hj : j ∈ t) (k : Fin n) (hk : k ∈ t) :
    signedEdge i k q = signedEdge i j q + signedEdge j k q := by
  let v := orderTriangle (hF t ht)
  have ht' : t ∈ F.erase s := Finset.mem_erase.mpr ⟨hts, ht⟩
  have hc := congrFun hq ⟨t, ht'⟩
  change signedEdge v.a v.b q + signedEdge v.b v.c q - signedEdge v.a v.c q = 0 at hc
  rw [v.eq_triple] at hi hj hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj hk
  have h₁ := signedEdge_anti q v.a v.b
  have h₂ := signedEdge_anti q v.a v.c
  have h₃ := signedEdge_anti q v.b v.c
  rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
    rcases hk with hk | hk | hk <;>
    rw [hi, hj, hk] <;> (try simp [signedEdge_diag]) <;> linarith

private theorem curvature_ker_le {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : ∀ t ∈ F, t.card = 3) {s : Finset (Fin n)} (hs : s ∈ F)
    (e : realization (faces F) ≃ₜ Sphere 2)
    (hverts : ∀ i : Fin n, centroid {i} ∈ realization (faces F)) :
    LinearMap.ker (edgeCurvature hF s) ≤ LinearMap.range (vertexDifference F) := by
  intro q hq
  let A : Matrix (Fin n) (Fin n) ℚ := fun i j => signedEdge i j q
  have hden : (A.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr A.den_ne_zero
  have hval (i j : Fin n) : (A.num i j : ℚ) = signedEdge i j q * A.den :=
    (div_eq_iff hden).mp (A.num_div_den i j)
  have hd (i : Fin n) : A.num i i = 0 := by
    have h : (A.num i i : ℚ) = 0 := by rw [hval, signedEdge_diag, zero_mul]
    exact_mod_cast h
  have ha (i j : Fin n) : A.num i j = -A.num j i := by
    have h : (A.num i j : ℚ) = -(A.num j i : ℚ) := by
      rw [hval, hval, signedEdge_anti q i j, neg_mul]
    exact_mod_cast h
  have hr (t) (ht : t ∈ F) (hts : t ≠ s) i (hi : i ∈ t) j (hj : j ∈ t) k (hk : k ∈ t) :
      A.num i k = A.num i j + A.num j k := by
    have h : (A.num i k : ℚ) = (A.num i j : ℚ) + (A.num j k : ℚ) := by
      simp only [hval]
      rw [rational_curvature_zero hF q hq t ht hts i hi j hj k hk, add_mul]
    exact_mod_cast h
  obtain ⟨b, hb⟩ := integrate_edges (hF s hs) hs e hF hverts A.num hd ha hr
  let emb : ℚ →ₗ[ℚ] ℝ := Algebra.linearMap ℚ ℝ
  obtain ⟨L, hL⟩ := emb.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective ℚ ℝ))
  have hcomp (r : ℚ) : L (r : ℝ) = r := DFunLike.congr_fun hL r
  let D (i : Fin n) := L (b i) / (A.den : ℚ)
  refine LinearMap.mem_range.mpr ⟨D, ?_⟩
  funext k
  let v := orderedEdge k
  have hm : ({v.left, v.right} : Finset (Fin n)) ∈ surfaceEdges F := v.eq_pair ▸ k.property
  obtain ⟨t, ht, he⟩ := Finset.mem_biUnion.mp hm
  have hsub := (Finset.mem_powersetCard.mp he).1
  obtain ⟨m, hm', _⟩ := triangle_tip hF v.lt.ne ht (hsub (by simp)) (hsub (by simp))
  have hv := hb v.left v.right ⟨m, hm'⟩
  have hdq : L (b v.right) - L (b v.left) = (A.num v.left v.right : ℚ) := by
    rw [← map_sub, hv]
    exact hcomp (A.num v.left v.right : ℚ)
  change D v.right - D v.left = q k
  simp only [D, ← sub_div, hdq]
  rw [A.num_div_den]
  change signedEdge v.left v.right q = q k
  have heq : (⟨_, hm⟩ : surfaceEdges F) = k := Subtype.ext v.eq_pair.symm
  simp [signedEdge, hm, v.lt, heq]

private theorem euler_rank_bound {n : ℕ} {F : Finset (Finset (Fin n))}
    (hn : 0 < n) (hF : ∀ t ∈ F, t.card = 3) {s : Finset (Fin n)} (hs : s ∈ F)
    (e : realization (faces F) ≃ₜ Sphere 2)
    (hverts : ∀ i : Fin n, centroid {i} ∈ realization (faces F)) :
    (surfaceEdges F).card + 2 ≤ n + F.card := by
  let δ := vertexDifference F
  let d := edgeCurvature hF s
  have hsub := curvature_ker_le hF hs e hverts
  have hk : Module.finrank ℚ (LinearMap.ker d) ≤ Module.finrank ℚ (LinearMap.range δ) :=
    Submodule.finrank_mono hsub
  have hδ : Module.finrank ℚ (LinearMap.range δ) + Module.finrank ℚ (LinearMap.ker δ) = n := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using δ.finrank_range_add_finrank_ker
  have hd : Module.finrank ℚ (LinearMap.range d) + Module.finrank ℚ (LinearMap.ker d) =
      (surfaceEdges F).card := by
    simpa only [Module.finrank_pi, Fintype.card_coe] using d.finrank_range_add_finrank_ker
  have hd₁ : Module.finrank ℚ (LinearMap.range d) ≤ (F.erase s).card := by
    simpa only [Module.finrank_pi, Fintype.card_coe] using (LinearMap.range d).finrank_le
  have hδ₁ : 0 < Module.finrank ℚ (LinearMap.ker δ) := by
    apply Submodule.one_le_finrank_iff.mpr
    let z : Fin n → ℚ := fun _ => 1
    have hz : z ∈ LinearMap.ker δ := by ext k; simp [δ, vertexDifference, z]
    intro h
    have hzero : z = 0 := by
      simpa using (show z ∈ (⊥ : Submodule ℚ (Fin n → ℚ)) from h ▸ hz)
    have h0 := congrFun hzero ⟨0, hn⟩
    norm_num [z] at h0
  have hs' : (F.erase s).card + 1 = F.card := Finset.card_erase_add_one hs
  omega

end EulerCount
section IncidenceCount

private theorem count_incidence {A B : Type*} (X : Finset A) (Y : Finset B)
    (R : A → B → Prop) [∀ a b, Decidable (R a b)] :
    (∑ a ∈ X, (Y.filter (R a)).card) =
      ∑ b ∈ Y, (X.filter (fun a => R a b)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

private theorem tip_fiber_card {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : ∀ t ∈ F, t.card = 3) {i j : Fin n} (hij : i ≠ j) :
    (edgeTips F i j).card = (F.filter (fun t => {i, j} ⊆ t)).card := by
  apply Finset.card_bij (fun k _ => {i, j, k})
  · intro k hk
    exact Finset.mem_filter.mpr ⟨mem_edgeTips.mp hk, by simp [Finset.insert_subset]⟩
  · intro k hk l hl h
    obtain ⟨hki, hkj⟩ := tip_distinct hF hk
    have hm : k ∈ ({i, j, l} : Finset (Fin n)) := h ▸ (by simp)
    simpa [hki, hkj] using hm
  · intro t ht
    obtain ⟨ht, hsub⟩ := Finset.mem_filter.mp ht
    obtain ⟨k, hk, h⟩ := triangle_tip hF hij ht (hsub (by simp)) (hsub (by simp))
    exact ⟨k, hk, h.symm⟩

private theorem count_surface_edges {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : ∀ t ∈ F, t.card = 3) (hcharts : HasPlaneCharts (realization (faces F))) :
    3 * F.card = 2 * (surfaceEdges F).card := by
  let E := surfaceEdges F
  have h₁ (t : Finset (Fin n)) (ht : t ∈ F) :
      (E.filter (fun e => e ⊆ t)).card = 3 := by
    have he : E.filter (fun e => e ⊆ t) = t.powersetCard 2 := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ⟨hr, hs⟩ => ⟨hs, edge_card hr⟩,
        fun ⟨hs, hc⟩ => ⟨Finset.mem_biUnion.mpr
          ⟨t, ht, Finset.mem_powersetCard.mpr ⟨hs, hc⟩⟩, hs⟩⟩
    rw [he, Finset.card_powersetCard, hF _ ht]
    decide
  have h₂ (a : Finset (Fin n)) (ha : a ∈ E) :
      (F.filter (fun t => a ⊆ t)).card = 2 := by
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (edge_card ha)
    obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.mp ha
    have he := (Finset.mem_powersetCard.mp h).1
    obtain ⟨k, hk, _⟩ := triangle_tip hF hij ht (he (by simp)) (he (by simp))
    rw [← tip_fiber_card hF hij]
    exact le_antisymm (edge_two_or_less hF hcharts hij)
      (edge_two_or_more hF hcharts hij ⟨k, hk⟩)
  calc
    3 * F.card = ∑ t ∈ F, (E.filter (fun e => e ⊆ t)).card := by
      rw [Finset.sum_congr rfl h₁]
      simp [Nat.mul_comm]
    _ = ∑ e ∈ E, (F.filter (fun t => e ⊆ t)).card :=
      count_incidence F E (fun t e => e ⊆ t)
    _ = 2 * E.card := by rw [Finset.sum_congr rfl h₂]; simp [Nat.mul_comm]

private theorem extra_tip {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : ∀ t ∈ F, t.card = 3) (hcharts : HasPlaneCharts (realization (faces F)))
    {i j k : Fin n} (hij : i ≠ j) (hk : k ∈ edgeTips F i j) :
    ∃ l, l ∈ edgeTips F i j ∧ l ∉ ({i, j, k} : Finset (Fin n)) := by
  have hc := edge_two_or_more hF hcharts hij ⟨k, hk⟩
  have hnot : ¬ edgeTips F i j ⊆ {k} := by
    intro h
    have he := Finset.card_le_card h
    simp at he
    omega
  obtain ⟨l, hl, hne⟩ := Finset.not_subset.mp hnot
  obtain ⟨hli, hlj⟩ := tip_distinct hF hl
  exact ⟨l, hl, by simp [hli, hlj, show l ≠ k by simpa using hne]⟩

private theorem count_vertex_triangles {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : ∀ t ∈ F, t.card = 3) (hcharts : HasPlaneCharts (realization (faces F)))
    {i : Fin n} (hi : centroid {i} ∈ realization (faces F)) :
    3 ≤ (F.filter (fun t => i ∈ t)).card := by
  obtain ⟨_, _, t, ht, hxt⟩ := mem_realization.mp hi
  have hi' : i ∈ t := hxt (by rw [support_of_cell (centroid_cell (by simp))]; simp)
  have hc : (t.erase i).card = 2 := by
    rw [Finset.card_erase_of_mem hi', hF _ ht]
  obtain ⟨j, k, hjk, he⟩ := Finset.card_eq_two.mp hc
  have hji : j ≠ i := (Finset.mem_erase.mp (he.symm ▸ (by simp : j ∈ ({j, k} : Finset _)))).1
  have hki : k ≠ i := (Finset.mem_erase.mp (he.symm ▸ (by simp : k ∈ ({j, k} : Finset _)))).1
  have htt : t = {i, j, k} := by rw [← he, Finset.insert_erase hi']
  have hk : k ∈ edgeTips F i j := mem_edgeTips.mpr (htt ▸ ht)
  have hj : j ∈ edgeTips F i k := mem_edgeTips.mpr (show {i, k, j} ∈ F by
    have heq : ({i, k, j} : Finset (Fin n)) = t := (show ({i, k, j} : Finset (Fin n)) =
      {i, j, k} by ext; simp; tauto).trans htt.symm
    rwa [heq])
  obtain ⟨l, hl, hlnot⟩ := extra_tip hF hcharts hji.symm hk
  obtain ⟨m, hm, hmnot⟩ := extra_tip hF hcharts hki.symm hj
  have ha : ({i, j, k} : Finset (Fin n)) ≠ {i, j, l} := by
    intro h
    exact hlnot (h.symm ▸ (by simp))
  have hb : ({i, j, k} : Finset (Fin n)) ≠ {i, k, m} := by
    intro h
    exact hmnot (by
      have hh : m ∈ ({i, j, k} : Finset (Fin n)) := h.symm ▸ (by simp)
      simp at hh ⊢
      tauto)
  have hab : ({i, j, l} : Finset (Fin n)) ≠ {i, k, m} := by
    intro h
    have hh : j ∈ ({i, k, m} : Finset (Fin n)) := h ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with hji' | hjk' | hjm
    · exact hji hji'
    · exact hjk hjk'
    · exact hmnot (by simp [← hjm])
  have hsub : ({({i, j, k} : Finset _), {i, j, l}, {i, k, m}} : Finset _) ⊆
      F.filter (fun t => i ∈ t) := by
    simp [Finset.insert_subset, Finset.mem_filter, htt ▸ ht, mem_edgeTips.mp hl, mem_edgeTips.mp hm]
  have hcard := Finset.card_le_card hsub
  simpa [Finset.card_insert_of_notMem, ha, hb, hab] using hcard

private theorem obstruction :
    ∀ (n : ℕ) (K : Complex n), TriangulatesThreeSphere K → SpansWithSphere K →
      ∀ I : Finset (Fin n), Independent K I → I.card + 4 ≤ 2 * (n - I.card) := by
  intro n K hK hSp I hI
  obtain ⟨_, _, hdown, ⟨t, _, hct⟩, _⟩ := hK.1
  have hn : 4 ≤ n := by
    have h := Finset.card_le_univ t
    simpa [hct] using h
  obtain ⟨S, hsub, hv, ⟨e⟩⟩ := hSp
  have hcharts := charts_transfer e sphere_hasCharts
  have hcompact : IsCompact S := by
    have h := (isCompact_univ (X := Sphere 2)).image
      (continuous_subtype_val.comp e.symm.continuous)
    have he : (fun x : Sphere 2 => (e.symm x).val) '' Set.univ = S := by
      ext z
      constructor
      · rintro ⟨x, _, rfl⟩
        exact (e.symm x).property
      · intro hz
        exact ⟨e ⟨z, hz⟩, Set.mem_univ _, congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)⟩
    change IsCompact ((fun x : Sphere 2 => (e.symm x).val) '' Set.univ) at h
    rwa [he] at h
  have hS (x : Fin n → ℝ) (hx : x ∈ S) :
      (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ (support x).card ≤ 3 :=
    ⟨(hsub hx).1, (hsub hx).2.1, (hsub hx).2.2.2⟩
  let F := surfaceTriangles S
  have hSF : S = realization (faces F) := surface_eq_triangles (by omega) hcharts hcompact hS
  let eF := (Homeomorph.setCongr hSF).symm.trans e
  have hFcharts := charts_transfer eF sphere_hasCharts
  have hF (t) (ht : t ∈ F) : t.card = 3 := (mem_surfaceTriangles.mp ht).1
  have hv' (i : Fin n) : centroid {i} ∈ realization (faces F) := by
    rw [← hSF]
    have he : centroid {i} = fun j => if j = i then 1 else 0 := by
      funext j
      simp [centroid]
    rw [he]
    exact hv i
  obtain ⟨_, _, f₀, hf₀, _⟩ := mem_realization.mp (hv' ⟨0, by omega⟩)
  have hEuler := euler_rank_bound (by omega) hF hf₀ eF hv'
  have hEdges := count_surface_edges hF hFcharts
  have hF_K (t) (ht : t ∈ F) : K t := by
    obtain ⟨x, hxs, hxt⟩ := (mem_surfaceTriangles.mp ht).2
    have h := (hsub hxs).2.2.1
    exact support_of_cell hxt ▸ h
  have hthin (t : Finset (Fin n)) (ht : t ∈ F) : (I.filter (fun i => i ∈ t)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hne
    obtain ⟨hiI, hit⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjI, hjt⟩ := Finset.mem_filter.mp hj
    exact hI i hiI j hjI hne (hdown _ _ (by simp [Finset.insert_subset, hit, hjt]) (hF_K t ht))
  have hcount : 3 * I.card ≤ F.card := calc
    3 * I.card = ∑ i ∈ I, (3 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ I, (F.filter (fun t => i ∈ t)).card :=
      Finset.sum_le_sum (fun i _ => count_vertex_triangles hF hFcharts (hv' i))
    _ = ∑ t ∈ F, (I.filter (fun i => i ∈ t)).card := count_incidence I F (fun i t => i ∈ t)
    _ ≤ ∑ _ ∈ F, (1 : ℕ) := Finset.sum_le_sum hthin
    _ = F.card := by simp
  have hI_le := Finset.card_le_univ I
  simp only [Fintype.card_fin] at hI_le
  omega

end IncidenceCount

end OMA.Mo404709

open OMA.Mo404709 in
theorem OMA.solution : type_of% @OMA.S_mo_404709.main := by
  refine ⟨obstruction, faces facets13, independentVertices, triangulates_final,
    by decide, independent_final, ?_⟩
  intro h
  have hbound := obstruction 18 _ triangulates_final h _ independent_final
  exact (by decide : ¬ independentVertices.card + 4 ≤ 2 * (18 - independentVertices.card)) hbound
