import OMAStatements.S_mo_362652
/- References:
Jürgen Bokowski, Günter Ewald and Peter Kleinschmidt, On combinatorial and affine automorphisms of polytopes (1984), https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Bokowski/Bokowsk1.pdf
Moritz Firsching, Realizability and inscribability for simplicial polytopes via nonlinear optimization (2017), Section 3.4, https://arxiv.org/abs/1508.02531
Thiago Holleben and Yirong Yang, Polytopal Bier spheres and nonrealizable central symmetries (2026), Section 3.3, https://arxiv.org/abs/2608.07233
-/
open Set
open scoped BigOperators

namespace Mo362652
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*}
variable (v : ι → E)

/-- The index set of the vertices at a specified supporting level. -/
def Supported (s : Set ι) : Prop :=
  ∃ (f : E →L[ℝ] ℝ) (c : ℝ),
    (∀ i, f (v i) ≤ c) ∧ (∀ i, f (v i) = c ↔ i ∈ s)

theorem all_supported : Supported v univ :=
  ⟨0, 0, by simp, by simp⟩

theorem empty_supported : Supported v ∅ :=
  ⟨0, 1, by simp, by simp⟩

theorem inter_supported {s t : Set ι} (hs : Supported v s) (ht : Supported v t) :
    Supported v (s ∩ t) := by
  obtain ⟨f, a, hf, hsf⟩ := hs
  obtain ⟨g, b, hg, htg⟩ := ht
  refine ⟨f + g, a + b, fun i => add_le_add (hf i) (hg i), fun i => ?_⟩
  change f (v i) + g (v i) = a + b ↔ i ∈ s ∧ i ∈ t
  rw [← hsf, ← htg]
  constructor
  · intro h
    constructor <;> linarith [hf i, hg i]
  · rintro ⟨h, h'⟩
    rw [h, h']

theorem level_convexHull (f : E →L[ℝ] ℝ) (c : ℝ) (h : ∀ i, f (v i) ≤ c) :
    {x ∈ convexHull ℝ (range v) | f x = c} =
      convexHull ℝ (v '' {i | f (v i) = c}) := by
  have hle : ∀ x ∈ convexHull ℝ (range v), f x ≤ c := by
    have hsub : range v ⊆ f ⁻¹' Iic c := by
      rintro _ ⟨i, rfl⟩
      exact h i
    exact convexHull_min hsub ((convex_Iic c).linear_preimage f.toLinearMap)
  apply Subset.antisymm
  · rintro x ⟨hx, heq⟩
    obtain ⟨J, _, w, z, hw, hsum, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
    have hzle (j : J) : f (z j) ≤ c := hle _ (subset_convexHull ℝ _ (hz j))
    have hzero : ∑ j, w j * (c - f (z j)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
      simp only [map_sum, map_smul, smul_eq_mul] at heq
      rw [heq, sub_self]
    have hgood (j : J) (hj : 0 < w j) : ∃ i, f (v i) = c ∧ v i = z j := by
      obtain ⟨i, hi⟩ := hz j
      refine ⟨i, ?_, hi⟩
      have hvan := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => mul_nonneg (hw k) (sub_nonneg.mpr (hzle k)))).mp hzero j (Finset.mem_univ j)
      rw [hi]
      exact (sub_eq_zero.mp (mul_eq_zero.mp hvan |>.resolve_left hj.ne')).symm
    let t := Finset.univ.filter (fun j => 0 < w j)
    have hfilter : ∑ j ∈ t, w j = 1 := by
      rw [← hsum]
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj => by
        simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        exact le_antisymm hj (hw j))
    refine mem_convexHull_of_exists_fintype (fun j : t => w j) (fun j : t => z j)
      (fun j => hw j) ?_ (fun j => ?_) ?_
    · simpa only [← Finset.attach_eq_univ, Finset.sum_attach] using hfilter
    · exact hgood j (by simpa only [t, Finset.mem_filter, Finset.mem_univ, true_and] using j.property)
    · rw [← Finset.attach_eq_univ, Finset.sum_attach t (fun j => w j • z j)]
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj => by
        simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        rw [le_antisymm hj (hw j), zero_smul])
  · apply convexHull_min
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨subset_convexHull ℝ _ (mem_range_self _), hi⟩
    · exact (convex_convexHull ℝ _).inter ((convex_singleton c).linear_preimage f.toLinearMap)

theorem support_face {s : Set ι} (hs : Supported v s) :
    IsExposed ℝ (convexHull ℝ (range v)) (convexHull ℝ (v '' s)) := by
  obtain ⟨f, c, hle, heq⟩ := hs
  have hs' : {i | f (v i) = c} = s := Set.ext heq
  have hlevel := level_convexHull v f c hle
  rw [hs'] at hlevel
  intro h
  obtain ⟨x, hx⟩ := h
  have hx' := (show x ∈ {x ∈ convexHull ℝ (range v) | f x = c} from hlevel ▸ hx)
  have hbound : ∀ y ∈ convexHull ℝ (range v), f y ≤ c := by
    have hsub : range v ⊆ f ⁻¹' Iic c := by
      rintro _ ⟨i, rfl⟩
      exact hle i
    exact convexHull_min hsub ((convex_Iic c).linear_preimage f.toLinearMap)
  refine ⟨f, ?_⟩
  rw [← hlevel]
  ext y
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hy, hy'⟩
    exact ⟨hy, fun z hz => hy' ▸ hbound z hz⟩
  · rintro ⟨hy, hy'⟩
    exact ⟨hy, le_antisymm (hbound y hy) (hx'.2 ▸ hy' x hx'.1)⟩

theorem face_support {F : Set E} (hF : IsExposed ℝ (convexHull ℝ (range v)) F) :
    Supported v (v ⁻¹' F) ∧ convexHull ℝ (v '' (v ⁻¹' F)) = F := by
  by_cases h : F.Nonempty
  · obtain ⟨x, hx⟩ := h
    obtain ⟨f, hF⟩ := hF ⟨x, hx⟩
    rw [hF] at hx
    have hle (i) : f (v i) ≤ f x := hx.2 _ (subset_convexHull ℝ _ (mem_range_self _))
    have heq (i) : f (v i) = f x ↔ v i ∈ F := by
      rw [hF]
      constructor
      · intro hi
        exact ⟨subset_convexHull ℝ _ (mem_range_self _), fun z hz => hi ▸ hx.2 z hz⟩
      · intro hi
        exact le_antisymm (hle i) (hi.2 _ hx.1)
    refine ⟨⟨f, f x, hle, heq⟩, ?_⟩
    have hs' : {i | f (v i) = f x} = v ⁻¹' F := Set.ext heq
    rw [← hs', ← level_convexHull v f (f x) hle, hF]
    ext y
    exact and_congr_right (fun hy => ⟨fun he z hz => he ▸ hx.2 _ hz,
      fun he => le_antisymm (hx.2 _ hy) (he _ hx.1)⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    simpa using empty_supported v

theorem supported_preimage {s : Set ι} (hs : Supported v s) :
    v ⁻¹' (convexHull ℝ (v '' s)) = s := by
  obtain ⟨f, c, hle, heq⟩ := hs
  have hs' : {i | f (v i) = c} = s := Set.ext heq
  rw [← hs', ← level_convexHull v f c hle]
  ext i
  exact ⟨And.right, fun hi => ⟨subset_convexHull ℝ _ (mem_range_self _), hi⟩⟩

/-- Each exposed face is determined by the generating points it contains. -/
noncomputable def faceLabels :
    {s : Set ι // Supported v s} ≃o {F : Set E // IsExposed ℝ (convexHull ℝ (range v)) F} where
  toFun s := ⟨convexHull ℝ (v '' s.val), support_face v s.property⟩
  invFun F := ⟨v ⁻¹' F.val, (face_support v F.property).1⟩
  left_inv s := Subtype.ext (supported_preimage v s.property)
  right_inv F := Subtype.ext (face_support v F.property).2
  map_rel_iff' := by
    intro s t
    change convexHull ℝ (v '' s.val) ⊆ convexHull ℝ (v '' t.val) ↔ s.val ⊆ t.val
    refine ⟨fun h => ?_, fun h => convexHull_mono (image_mono h)⟩
    have := preimage_mono (f := v) h
    rwa [supported_preimage v s.property, supported_preimage v t.property] at this

end
end Mo362652

open OMA.S_mo_362652
namespace Mo362652

theorem convexHull_level_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {v : ι → E} {s : Set ι} (f : E →L[ℝ] ℝ) {c : ℝ}
    (h : ∀ i ∈ s, f (v i) = c) : convexHull ℝ (v '' s) ⊆ f ⁻¹' {c} := by
  apply convexHull_min _ ((convex_singleton c).linear_preimage f.toLinearMap)
  rintro _ ⟨i, hi, rfl⟩
  exact h i hi

/-- A functional on a face extends to an exposing functional on the whole hull.
The existing support functional penalizes vertices outside the face. -/
theorem restricted_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {v : ι → E} {s : Set ι} (hs : Supported v s)
    (g : E →L[ℝ] ℝ) (d : ℝ) (hg : ∀ i ∈ s, g (v i) ≤ d) :
    Supported v {i | i ∈ s ∧ g (v i) = d} := by
  classical
  obtain ⟨f, c, hle, heq⟩ := hs
  let a (i : ι) := max 0 ((g (v i) - d) / (c - f (v i)))
  let k := 1 + ∑ i, a i
  have hbig (i : ι) : (g (v i) - d) / (c - f (v i)) < k := by
    have hsum : a i ≤ ∑ j, a j :=
      Finset.single_le_sum (f := a) (fun j _ => le_max_left 0 _) (Finset.mem_univ i)
    exact ((le_max_right 0 _).trans hsum).trans_lt (by dsimp only [k]; linarith)
  have hstrict (i : ι) (hi : i ∉ s) : k * f (v i) + g (v i) < k * c + d := by
    have hp := sub_pos.mpr (lt_of_le_of_ne (hle i) (fun h => hi ((heq i).mp h)))
    have hh := (div_lt_iff₀ hp).mp (hbig i)
    linarith
  refine ⟨k • f + g, k * c + d, fun i => ?_, fun i => ?_⟩
  · change k * f (v i) + g (v i) ≤ k * c + d
    by_cases hi : i ∈ s
    · rw [(heq i).mpr hi]
      exact add_le_add_right (hg i hi) _
    · exact (hstrict i hi).le
  · change k * f (v i) + g (v i) = k * c + d ↔ i ∈ s ∧ g (v i) = d
    by_cases hi : i ∈ s
    · rw [(heq i).mpr hi, add_left_cancel_iff, and_iff_right hi]
    · simp [hi, (hstrict i hi).ne]

theorem hull_affineSpan {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Set E) :
    affineSpan ℝ (convexHull ℝ s) = affineSpan ℝ s := by
  apply le_antisymm _ (affineSpan_mono ℝ (subset_convexHull ℝ s))
  exact affineSpan_le.mpr (convexHull_min (subset_affineSpan ℝ s) (affineSpan ℝ s).convex)

theorem face_rank_lt {d : ℕ} {S : Set (Ambient d)}
    {A B : {F // IsExposed ℝ S F}}
    (hn : A.val.Nonempty) (h : A < B) :
    Module.finrank ℝ (affineSpan ℝ A.val).direction <
      Module.finrank ℝ (affineSpan ℝ B.val).direction := by
  obtain ⟨y, hy⟩ := hn
  obtain ⟨f, hf⟩ := A.property ⟨y, hy⟩
  have hy' := hy
  rw [hf] at hy'
  have hle : A.val ⊆ B.val := h.le
  have hns : ¬ B.val ⊆ A.val := h.not_ge
  obtain ⟨x, hxb, hxa⟩ := Set.not_subset.mp hns
  have hxf : f x ≠ f y := by
    intro hx
    apply hxa
    rw [hf]
    exact ⟨B.property.subset hxb, fun z hz => hx ▸ hy'.2 z hz⟩
  have hconstant : affineSpan ℝ A.val ≤ (affineSpan ℝ ({f y} : Set ℝ)).comap f.toLinearMap.toAffineMap := by
    apply affineSpan_le.mpr
    intro z hz
    have hz' := hz
    rw [hf] at hz'
    change f z ∈ affineSpan ℝ ({f y} : Set ℝ)
    exact subset_affineSpan ℝ _ (le_antisymm (hy'.2 _ hz'.1) (hz'.2 _ hy'.1))
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (AffineSubspace.direction_le (affineSpan_mono ℝ hle)) ?_
  intro hdir
  have hmem : x - y ∈ (affineSpan ℝ B.val).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hxb) (subset_affineSpan ℝ _ (hle hy))
  have hpx := AffineSubspace.vadd_mem_of_mem_direction (hdir hmem) (subset_affineSpan ℝ _ hy)
  change x - y + y ∈ affineSpan ℝ A.val at hpx
  rw [sub_add_cancel] at hpx
  apply hxf
  have hh := hconstant hpx
  change f x ∈ affineSpan ℝ ({f y} : Set ℝ) at hh
  simpa using hh

theorem vertex_singleton {d : ℕ} (P : Polytope d) {x : Ambient d} (hx : x ∈ P.vertices) :
    IsExposed ℝ P.body {x} := by
  let s := (P.vertices : Set (Ambient d)) \ {x}
  have hsnot : x ∉ convexHull ℝ s := by
    intro h
    have hsub : convexHull ℝ s ⊆ P.body := convexHull_mono Set.sdiff_subset
    have hext : x ∈ (P.body).extremePoints ℝ := by
      change x ∈ (convexHull ℝ (P.vertices : Set (Ambient d))).extremePoints ℝ
      rw [P.vertexSet]
      exact hx
    have hext' : x ∈ (convexHull ℝ s).extremePoints ℝ :=
      ⟨h, fun _ h₁ _ h₂ hseg => hext.2 (hsub h₁) (hsub h₂) hseg⟩
    exact (extremePoints_convexHull_subset hext').2 rfl
  have hc : IsCompact (convexHull ℝ s) :=
    ((P.vertices.finite_toSet).sdiff).isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨f, c, hlt, hcx⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ s) hc.isClosed hsnot
  let v := (Subtype.val : P.vertices → Ambient d)
  have hr : Set.range v = (P.vertices : Set (Ambient d)) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact i.property
    · intro hy
      exact ⟨⟨y, hy⟩, rfl⟩
  let i : P.vertices := ⟨x, hx⟩
  have hlt' (j : P.vertices) (hj : j ≠ i) : f (v j) < f x := by
    apply (hlt (v j) (subset_convexHull ℝ _ ?_)).trans hcx
    exact ⟨j.property, fun eq => hj (Subtype.ext eq)⟩
  have hs : Supported v {i} := by
    refine ⟨f, f x, ?_, ?_⟩ <;> intro j <;> by_cases hj : j = i
    · subst j
      exact le_rfl
    · exact (hlt' j hj).le
    · subst j
      simp [v, i]
    · simp [hj, (hlt' j hj).ne]
  have hface := support_face v hs
  simpa [hr, v, i, Polytope.body] using hface

end Mo362652

open OMA.S_mo_362652
namespace Mo362652

section
variable {ι κ : Type*} {E D : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {v : ι → E} {w : κ → D}
variable (e : {s : Set ι // Supported v s} ≃o {s : Set κ // Supported w s})

theorem maps_empty :
    e ⟨∅, empty_supported v⟩ = ⟨∅, empty_supported w⟩ := by
  apply Subtype.ext
  apply Set.subset_empty_iff.mp
  have h : (⟨∅, empty_supported v⟩ : {s : Set ι // Supported v s}) ≤
      e.symm ⟨∅, empty_supported w⟩ := Set.empty_subset _
  have hsub := e.monotone h
  rw [OrderIso.apply_symm_apply] at hsub
  exact hsub

theorem maps_nonempty (s : {s : Set ι // Supported v s}) (h : s.val.Nonempty) :
    (e s).val.Nonempty := by
  by_contra hn
  have he : e s = e ⟨∅, empty_supported v⟩ := by
    rw [maps_empty e]
    exact Subtype.ext (Set.not_nonempty_iff_eq_empty.mp hn)
  have hs := congrArg Subtype.val (e.injective he)
  rw [hs] at h
  exact h.ne_empty rfl

theorem maps_singleton (hv : ∀ i : ι, Supported v {i})
    (hw : ∀ j : κ, Supported w {j}) (i : ι) :
    ∃ j : κ, e ⟨{i}, hv i⟩ = ⟨{j}, hw j⟩ := by
  obtain ⟨j, hj⟩ := maps_nonempty e ⟨{i}, hv i⟩ (Set.singleton_nonempty i)
  refine ⟨j, ?_⟩
  apply e.symm.injective
  rw [OrderIso.symm_apply_apply]
  apply Subtype.ext
  have hle : (⟨{j}, hw j⟩ : {s : Set κ // Supported w s}) ≤ e ⟨{i}, hv i⟩ :=
    Set.singleton_subset_iff.mpr hj
  have ha := e.symm.monotone hle
  rw [OrderIso.symm_apply_apply] at ha
  have hsub : (e.symm ⟨{j}, hw j⟩).val ⊆ {i} := ha
  obtain ⟨i', hi'⟩ := maps_nonempty e.symm ⟨{j}, hw j⟩ (Set.singleton_nonempty j)
  have heq : i' = i := hsub hi'
  exact Set.Subset.antisymm (Set.singleton_subset_iff.mpr (heq ▸ hi')) hsub

theorem realize_index_order (hv : ∀ i : ι, Supported v {i})
    (hw : ∀ j : κ, Supported w {j}) :
    ∃ q : ι ≃ κ, ∀ (s : {s : Set ι // Supported v s}) (i : ι),
      q i ∈ (e s).val ↔ i ∈ s.val := by
  classical
  choose q hq using maps_singleton e hv hw
  choose r hr using maps_singleton e.symm hw hv
  have hleft (i : ι) : r (q i) = i := by
    have heq := (hr (q i))
    rw [← hq i, OrderIso.symm_apply_apply] at heq
    have h := congrArg Subtype.val heq
    simpa using h.symm
  have hright (j : κ) : q (r j) = j := by
    have heq := (hq (r j))
    rw [← hr j, OrderIso.apply_symm_apply] at heq
    have h := congrArg Subtype.val heq
    simpa using h.symm
  refine ⟨⟨q, r, hleft, hright⟩, fun s i => ?_⟩
  change q i ∈ (e s).val ↔ i ∈ s.val
  have h : e ⟨{i}, hv i⟩ ≤ e s ↔ (⟨{i}, hv i⟩ : {s : Set ι // Supported v s}) ≤ s :=
    e.map_rel_iff
  rw [hq] at h
  exact Set.singleton_subset_iff.symm.trans (h.trans Set.singleton_subset_iff)

end

theorem vertices_from_labels {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ι → E}
    (hv : ∀ i : ι, Supported v {i}) {d : ℕ} (P : Polytope d)
    (labels : {s : Set ι // Supported v s} ≃o P.Face) :
    ∃ x : ι → Ambient d, Set.range x = (P.vertices : Set (Ambient d)) ∧
      (∀ (s : {s : Set ι // Supported v s}) i, x i ∈ (labels s).val ↔ i ∈ s.val) ∧
      ∀ i, (labels ⟨{i}, hv i⟩).val = {x i} := by
  let w : P.vertices → Ambient d := Subtype.val
  have hw_range : Set.range w = (P.vertices : Set (Ambient d)) := by
    ext z
    exact ⟨fun ⟨j, hj⟩ => hj ▸ j.property, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
  have hw (i : P.vertices) : Supported w {i} := by
    have hface := vertex_singleton P i.property
    have hface' : IsExposed ℝ (convexHull ℝ (Set.range w)) {w i} := by
      simpa [hw_range, Polytope.body] using hface
    have hpre : w ⁻¹' {w i} = {i} := by
      ext j
      exact ⟨fun h => Set.mem_singleton_iff.mpr (Subtype.ext h), fun h => congrArg w h⟩
    simpa [hpre] using (face_support w hface').1
  have hbody : P.body = convexHull ℝ (Set.range w) := by rw [hw_range]; rfl
  let eface : P.Face ≃o {F : Set (Ambient d) // IsExposed ℝ (convexHull ℝ (Set.range w)) F} :=
    { toFun := fun F => ⟨F.val, hbody ▸ F.property⟩
      invFun := fun F => ⟨F.val, hbody.symm ▸ F.property⟩
      left_inv := fun F => Subtype.ext rfl
      right_inv := fun F => Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  let e := (labels.trans eface).trans (faceLabels w).symm
  obtain ⟨q, hq⟩ := realize_index_order e hv hw
  let x : ι → Ambient d := w ∘ q
  have he (s : {s : Set ι // Supported v s}) : (e s).val = w ⁻¹' (labels s).val := by
    rfl
  have hm (s : {s : Set ι // Supported v s}) i : x i ∈ (labels s).val ↔ i ∈ s.val := by
    change w (q i) ∈ (labels s).val ↔ i ∈ s.val
    rw [← Set.mem_preimage, ← he]
    exact hq s i
  refine ⟨x, ?_, hm, fun i => ?_⟩
  · rw [Set.range_comp, q.surjective.range_eq, Set.image_univ, hw_range]
  · have hl : IsExposed ℝ (convexHull ℝ (Set.range w)) (labels ⟨{i}, hv i⟩).val :=
      hbody ▸ (labels ⟨{i}, hv i⟩).property
    have hset : w '' (w ⁻¹' (labels ⟨{i}, hv i⟩).val) = {x i} := by
      ext y
      constructor
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨k, rfl⟩ := q.surjective j
        have hk : k = i := (hm ⟨{i}, hv i⟩ k).mp hj
        subst k
        rfl
      · intro hy
        subst y
        exact ⟨q i, (hm ⟨{i}, hv i⟩ i).mpr rfl, rfl⟩
    rw [← (face_support w hl).2, hset, convexHull_singleton]

end Mo362652

open Set
open scoped BigOperators

namespace Mo362652
abbrev I := Fin 10
abbrev K := Fin 21
abbrev F := Fin 28

/- Firsching gives the coordinates as rationals. Here they are multiplied by a
common denominator, then centered and scaled by 10. -/
def positions : I → Fin 4 → ℤ :=
  ![
  ![(-10218978587321), (-1992889667923), 14776462783923, 6431981158843],
  ![(-21759465621761), 36223912835957, (-21400495764717), (-3953525736557)],
  ![(-19088841265361), 38182370697317, 19371036076323, (-2173109498957)],
  ![(-43933066180871), (-30296888841373), (-1942029967947), (-785868513827)],
  ![(-7805735071001), 6804224778197, (-26968240467237), 2232857266243],
  ![18001151914879, 16251565601117, 43302546198843, (-2480910272237)],
  ![1542577022119, (-27250340703883), 15766900529883, 4903803578563],
  ![15045694489959, (-36524459843883), (-11832878030757), 1045770016323],
  ![43609981441159, (-14229477431323), (-29305318490517), (-7115454826877)],
  ![24606681858199, 12831982575797, (-1767982867797), 1894456828483]]

def facets : F → Finset I :=
  ![
  {0, 1, 2, 3},
  {0, 1, 2, 4},
  {0, 1, 3, 4},
  {0, 2, 3, 5},
  {0, 2, 4, 9},
  {0, 2, 5, 9},
  {0, 3, 4, 6},
  {0, 3, 5, 6},
  {0, 4, 6, 7},
  {0, 4, 7, 9},
  {0, 5, 6, 9},
  {0, 6, 7, 9},
  {1, 2, 3, 8},
  {1, 2, 4, 9},
  {1, 2, 5, 8},
  {1, 2, 5, 9},
  {1, 3, 4, 8},
  {1, 4, 8, 9},
  {1, 5, 8, 9},
  {2, 3, 5, 8},
  {3, 4, 6, 7},
  {3, 4, 7, 8},
  {3, 5, 6, 7},
  {3, 5, 7, 8},
  {4, 7, 8, 9},
  {5, 6, 7, 8},
  {5, 6, 8, 9},
  {6, 7, 8, 9}]

def normals : F → Fin 4 → ℤ :=
  ![
  ![(-31419), 14271, (-2884), 97474],
  ![(-75), 27690, (-6815), 125717],
  ![(-63830), 26341, (-23128), 248423],
  ![(-59805), (-4440), 89762, 88843],
  ![4701, 101226, (-24151), 454861],
  ![111657, 309657, 128717, 1399354],
  ![(-39132), (-54908), (-70245), 560805],
  ![(-276496), (-142610), 547071, 583559],
  ![1123, (-2926), (-5901), 53179],
  ![4314, (-697), (-4736), 48101],
  ![796813, 119309, 545997, 4514590],
  ![198833, (-37850), (-175467), 2042165],
  ![(-2599), (-736), 2289, (-47710)],
  ![429, 8538, (-2087), 37757],
  ![(-2), 8, 8, (-189)],
  ![5766, 9276, (-524), (-6853)],
  ![(-3361), (-2173), (-9429), (-11239)],
  ![12161, 16607, (-19153), 34308],
  ![13497, 19267, (-1803), (-23891)],
  ![(-3), (-1), 3, (-57)],
  ![(-997), (-1666), (-2065), 15288],
  ![(-339), (-721), (-1541), 143],
  ![1862, (-16932), 13123, (-46661)],
  ![3163, (-24183), 17117, (-91639)],
  ![1523, (-79), (-1819), 9009],
  ![9538, (-4248), 4352, 12461],
  ![90877, (-25521), 31853, 170973],
  ![36632, (-10620), 10880, 75907]]

def levels : F → ℤ :=
  ![876965172592338016, 653491089963091391, 1855884720642623132, 2517795799045895500, 2319019361333791831, 9144467794685270905, 3078429221493638936, 14946927463759208016, 249205701372963489, 196707768449687352, 28725277512045392421, 8585945912420087211, 169529029389389744, 195334520467447127, 909322632022715, 248855308344600035, 240637951680884876, 611199793452329523, 537277398349343340, 201064502768284, 86271817836479184, 39617655273074268, 442367704087659000, 632483852298071940, 56745372250875204, 260196394445590365, 2176281808958921404, 889683195752609349]

/- Each row is an affine dependence. If its positive indices all achieve the
supporting level, its negative indices must achieve it as well. -/
def relations : K → I → ℤ :=
  ![
  ![(-104011864), (-3010428), 0, 0, 50742411, 0, 123622044, (-76775769), 0, 9433606],
  ![(-57845260), 0, 41358610, (-18970128), 0, (-28366374), 69121129, 0, (-5297977), 0],
  ![(-41095670), (-62608161), 54511003, 4150872, 53093214, (-8051258), 0, 0, 0, 0],
  ![(-10855460), (-16915374), 13636428, 0, 17443200, 0, 0, 117369, 0, (-3426163)],
  ![0, (-17445774), (-3985862), 23561280, 0, 0, (-21984515), (-13050261), 0, 32905132],
  ![0, (-3124056), 4336002, 0, 0, (-2607210), 0, (-175959), 1352875, 218348],
  ![0, (-486438), 650138, 0, 0, 0, (-1357615), 1520883, (-574488), 247520],
  ![0, (-345576), 490318, (-15168), 9559, (-285678), 0, 0, 146545, 0],
  ![0, 0, (-109312), (-17664), 172457, 135936, 0, (-52353), 0, (-129064)],
  ![0, 0, (-82106), 0, 0, 1332810, (-4457180), 5083155, (-2577691), 701012],
  ![0, 0, 0, (-1083648), 1783741, 0, 3680768, (-3319029), 1931392, (-2993224)],
  ![0, 0, 0, 4652928, (-5840865), (-20776496), 58679936, (-71539335), 34823832, 0],
  ![0, 0, 3236416, (-1233024), (-2361073), (-2360944), 0, 3041577, (-322952), 0],
  ![0, 345576, (-490318), 15168, (-9559), 285678, 0, 0, (-146545), 0],
  ![0, 4584900, (-3171756), (-764544), (-2940617), 0, 3836714, (-1544697), 0, 0],
  ![0, 8163264, (-2331664), (-3166080), (-6974515), 0, 0, 8693811, (-4384816), 0],
  ![10855460, 16915374, (-13636428), 0, (-17443200), 0, 0, (-117369), 0, 3426163],
  ![31584608, 38604450, (-39675742), 0, (-31448241), 9629744, (-8694819), 0, 0, 0],
  ![34644192, (-1213392), 0, 2341632, (-16548367), 0, (-43735664), 24511599, 0, 0],
  ![51525540, (-1353234), (-13894092), 0, 0, 0, 0, (-43656921), 37212160, (-29833453)],
  ![226054752, 0, 0, 0, (-102149133), 49017200, (-428477672), 344956941, (-89402088), 0]]

def positive : K → Finset I :=
  ![
  {4, 6, 9},
  {2, 6},
  {2, 3, 4},
  {2, 4, 7},
  {3, 9},
  {2, 8, 9},
  {2, 7, 9},
  {2, 4, 8},
  {4, 5},
  {5, 7, 9},
  {4, 6, 8},
  {3, 6, 8},
  {2, 7},
  {1, 3, 5},
  {1, 6},
  {1, 7},
  {0, 1, 9},
  {0, 1, 5},
  {0, 3, 7},
  {0, 8},
  {0, 5, 7}]

def negative : K → Finset I :=
  ![
  {0, 1, 7},
  {0, 3, 5, 8},
  {0, 1, 5},
  {0, 1, 9},
  {1, 2, 6, 7},
  {1, 5, 7},
  {1, 6, 8},
  {1, 3, 5},
  {2, 3, 7, 9},
  {2, 6, 8},
  {3, 7, 9},
  {4, 5, 7},
  {3, 4, 5, 8},
  {2, 4, 8},
  {2, 3, 4, 7},
  {2, 3, 4, 8},
  {2, 4, 7},
  {2, 4, 6},
  {1, 4, 6},
  {1, 2, 7, 9},
  {4, 6, 8}]

def centralPerm : Equiv.Perm I :=
  ((Equiv.swap 0 8) * (Equiv.swap 1 6) * (Equiv.swap 2 7) *
    (Equiv.swap 3 9) * (Equiv.swap 4 5))

theorem center_int : ∀ j : Fin 4, ∑ i : I, positions i j = 0 := by decide

theorem supports_int (k : F) :
    ∀ i : I, dotProduct (normals k) (positions i) ≤ levels k ∧
      (dotProduct (normals k) (positions i) = levels k ↔ i ∈ facets k) := by
  fin_cases k <;> decide

theorem relation_sum (k : K) : ∑ i : I, relations k i = 0 := by
  fin_cases k <;> decide

theorem relation_pos (k : K) : ∀ i : I, 0 < relations k i ↔ i ∈ positive k := by
  fin_cases k <;> decide

theorem relation_neg (k : K) : ∀ i : I, relations k i < 0 ↔ i ∈ negative k := by
  fin_cases k <;> decide

theorem relation_van (k : K) :
    ∀ j : Fin 4, ∑ i : I, relations k i * positions i j = 0 := by
  fin_cases k <;> decide

theorem facet_erase (k : F) :
    ∀ i : I, i ∈ facets k → ∃ m : F, facets k ∩ facets m = (facets k).erase i := by
  fin_cases k <;> decide

theorem facet_perm (k : F) : ∃ m : F, (facets k).image centralPerm = facets m := by
  fin_cases k <;> decide

theorem orbit_nonface (i : I) : ∀ k : F, ¬ (i ∈ facets k ∧ centralPerm i ∈ facets k) := by
  fin_cases i <;> decide

theorem centralPerm_apply_inv : ∀ i : I, centralPerm (centralPerm i) = i := by decide

theorem singleton_in_facet (i : I) : ∃ k : F, i ∈ facets k := by
  fin_cases i <;> decide

def Valid (s : Finset I) : Prop := s = Finset.univ ∨ ∃ k : F, s ⊆ facets k

instance (s : Finset I) : Decidable (Valid s) := by
  unfold Valid
  infer_instance

def Closed (s : Finset I) : Prop := ∀ k : K, positive k ⊆ s → negative k ⊆ s

instance (s : Finset I) : Decidable (Closed s) := by
  unfold Closed
  infer_instance

def bitSet (a b : Fin 32) : Finset I :=
  Finset.univ.filter (fun i => (if i.val < 5 then a.val.testBit i.val
    else b.val.testBit (i.val - 5)) = true)

theorem encode_bits (a : Fin 5 → Bool) :
    ∃ n : Fin 32, ∀ i : Fin 5, n.val.testBit i.val = a i := by
  have ha : a = ![a 0, a 1, a 2, a 3, a 4] := by
    ext j
    fin_cases j <;> rfl
  rw [ha]
  cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> cases a 4 <;> decide

/- Check all sets of ten indices in blocks of 32. -/
set_option maxRecDepth 4096 in
theorem certify_bitSet (a : Fin 32) :
    ∀ b : Fin 32, Closed (bitSet a b) → Valid (bitSet a b) := by
  fin_cases a <;> decide

theorem certify (s : Finset I) (h : Closed s) : Valid s := by
  obtain ⟨a, ha⟩ := encode_bits (fun i => decide (Fin.castAdd 5 i ∈ s))
  obtain ⟨b, hb⟩ := encode_bits (fun i => decide (Fin.natAdd 5 i ∈ s))
  have hs : bitSet a b = s := by
    ext i
    refine Fin.addCases (m := 5) (n := 5) (fun i => ?_) (fun i => ?_) i
    · have hi : i.val < 5 := i.isLt
      simp [bitSet, hi, ha i]
    · simp [bitSet, hb i]
  rw [← hs] at h ⊢
  exact certify_bitSet a b h

end Mo362652

open OMA.S_mo_362652
namespace Mo362652

noncomputable def base (i : I) : Ambient 4 :=
  WithLp.toLp 2 (fun j => (positions i j : ℝ))

noncomputable def coord {J : Type*} [Fintype J] (j : J) :
    EuclideanSpace ℝ J →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.proj j).comp
    (EuclideanSpace.equiv J ℝ).toLinearEquiv.toLinearMap)

theorem coord_apply {J : Type*} [Fintype J] (j : J) (x : EuclideanSpace ℝ J) :
    coord j x = x j := rfl

noncomputable def normal (k : F) : Ambient 4 →L[ℝ] ℝ :=
  ∑ j, (normals k j : ℝ) • coord j

theorem normal_base (k : F) (i : I) :
    normal k (base i) = (dotProduct (normals k) (positions i) : ℤ) := by
  simp [normal, coord_apply, base, dotProduct]

theorem base_centered : (∑ i, base i) = 0 := by
  ext j
  have hh : (∑ i : I, (positions i j : ℝ)) = 0 := by exact_mod_cast center_int j
  change coord j (∑ i, base i) = coord j 0
  rw [map_sum, map_zero]
  exact hh

theorem facet_supported (k : F) : Supported base (facets k : Set I) := by
  refine ⟨normal k, (levels k : ℝ), fun i => ?_, fun i => ?_⟩
  · rw [normal_base]
    exact_mod_cast (supports_int k i).1
  · rw [normal_base, Int.cast_inj]
    exact (supports_int k i).2

/-- A subset of a listed facet can be exposed by successive facet intersections. -/
theorem subfacet_supported (k : F) (s : Finset I) (hs : s ⊆ facets k) :
    Supported base (s : Set I) := by
  classical
  have h (t : Finset I) : Supported base ((facets k : Set I) \ (t : Set I)) := by
    induction t using Finset.induction_on with
    | empty => simpa using facet_supported k
    | @insert i t hi ih =>
      by_cases hif : i ∈ facets k
      · obtain ⟨m, hm⟩ := facet_erase k i hif
        have eq : (facets k : Set I) \ (↑(insert i t) : Set I) =
            ((facets k : Set I) \ (t : Set I)) ∩ (facets m : Set I) := by
          ext j
          have hmj := Finset.ext_iff.mp hm j
          simp only [Finset.mem_inter, Finset.mem_erase] at hmj
          simp only [Set.mem_sdiff, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_insert]
          tauto
        rw [eq]
        exact inter_supported base ih (facet_supported m)
      · have eq : (facets k : Set I) \ (↑(insert i t) : Set I) =
            (facets k : Set I) \ (t : Set I) := by
          ext j
          simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_insert]
          constructor
          · rintro ⟨hj, h⟩
            exact ⟨hj, fun h' => h (Or.inr h')⟩
          · rintro ⟨hj, h⟩
            refine ⟨hj, ?_⟩
            rintro (rfl | hh)
            · exact hif hj
            · exact h hh
        rwa [eq]
  have eq : (facets k : Set I) \ (↑(facets k \ s) : Set I) = (s : Set I) := by
    ext i
    have hi : i ∈ s → i ∈ facets k := fun hi => hs hi
    simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_sdiff]
    tauto
  rw [← eq]
  exact h (facets k \ s)

theorem cert_sound {s : Finset I} (hs : Supported base (s : Set I)) : Closed s := by
  obtain ⟨f, t, hle, heq⟩ := hs
  intro k hp i hi
  let a (j : I) : ℝ := relations k j
  have hc : ∑ j, a j = 0 := by
    dsimp [a]
    exact_mod_cast relation_sum k
  have hv : (∑ j, a j • base j) = 0 := by
    ext m
    have hm : ∑ j, (relations k j : ℝ) * (positions j m : ℝ) = 0 := by
      exact_mod_cast relation_van k m
    change coord m (∑ j, a j • base j) = coord m 0
    rw [map_sum, map_zero]
    simp only [map_smul, smul_eq_mul]
    exact hm
  have hlin := congrArg f hv
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hlin
  have hsum : ∑ j, a j * (f (base j) - t) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc, hlin, zero_mul, sub_self]
  have hnonneg (j : I) : 0 ≤ a j * (f (base j) - t) := by
    by_cases hj : 0 < relations k j
    · rw [(heq j).mpr (hp ((relation_pos k j).mp hj)), sub_self, mul_zero]
    · have hn : a j ≤ 0 := by
        dsimp [a]
        exact_mod_cast le_of_not_gt hj
      exact mul_nonneg_of_nonpos_of_nonpos hn (sub_nonpos.mpr (hle j))
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp hsum i (Finset.mem_univ i)
  have hai : a i < 0 := by
    dsimp [a]
    exact_mod_cast (relation_neg k i).mpr hi
  exact (heq i).mp (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hai.ne))

theorem valid_iff {s : Finset I} : Supported base (s : Set I) ↔ Valid s := by
  constructor
  · intro hs
    exact certify s (cert_sound hs)
  · rintro (rfl | ⟨k, hk⟩)
    · simpa using all_supported base
    · exact subfacet_supported k s hk

theorem supported_iff {s : Set I} :
    Supported base s ↔ s = univ ∨ ∃ k : F, s ⊆ (facets k : Set I) := by
  classical
  let t := s.toFinite.toFinset
  have ht : (t : Set I) = s := s.toFinite.coe_toFinset
  rw [← ht, valid_iff, Valid]
  simp

theorem base_singleton (i : I) : Supported base {i} := by
  obtain ⟨k, hk⟩ := singleton_in_facet i
  exact supported_iff.mpr (Or.inr ⟨k, Set.singleton_subset_iff.mpr hk⟩)

theorem central_image {s : Set I} (hs : Supported base s) :
    Supported base (centralPerm '' s) := by
  rcases supported_iff.mp hs with rfl | ⟨k, hk⟩
  · simpa only [Set.image_univ, centralPerm.surjective.range_eq] using all_supported base
  · obtain ⟨m, hm⟩ := facet_perm k
    apply supported_iff.mpr
    refine Or.inr ⟨m, ?_⟩
    have he : centralPerm '' (facets k : Set I) = (facets m : Set I) := by
      rw [← hm, Finset.coe_image]
    rw [← he]
    exact Set.image_mono hk

end Mo362652

open OMA.S_mo_362652
namespace Mo362652

abbrev J := (Bool × Fin 4) ⊕ Unit
abbrev JoinSpace := EuclideanSpace ℝ J
abbrev V := Bool × I
noncomputable def height (b : Bool) : ℝ := if b then -1 else 1

noncomputable def blockIn (b : Bool) : Ambient 4 →L[ℝ] JoinSpace :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 fun
      | Sum.inl (c, j) => if c = b then x j else 0
      | Sum.inr _ => 0
    map_add' := by
      intro x y
      ext a
      rcases a with ⟨c, j⟩ | _
      · by_cases h : c = b <;> simp [h]
      · simp
    map_smul' := by
      intro t x
      ext a
      rcases a with ⟨c, j⟩ | _
      · by_cases h : c = b <;> simp [h]
      · simp }

noncomputable def blockOut (b : Bool) : JoinSpace →L[ℝ] Ambient 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 fun j => x (Sum.inl (b, j))
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; rfl }

noncomputable def tall : JoinSpace :=
  WithLp.toLp 2 (Sum.elim (fun _ => 0) (fun _ => 1))

noncomputable def joinPos (a : V) : JoinSpace :=
  blockIn a.1 (base a.2) + height a.1 • tall

@[simp] theorem blockOut_join (b c : Bool) (i : I) :
    blockOut b (joinPos (c, i)) = if b = c then base i else 0 := by
  ext j
  change (if b = c then base i j else 0) + height c * 0 = _
  by_cases h : b = c <;> simp [h]

@[simp] theorem height_join (b : Bool) (i : I) :
    coord (Sum.inr () : J) (joinPos (b, i)) = height b := by
  change 0 + height b * 1 = height b
  ring

def slice (s : Set V) (b : Bool) : Set I := {i | (b,i) ∈ s}

/-- The two copies of the hull occupy independent coordinate blocks at heights
one and minus one. Their supporting levels can be adjusted independently. -/
theorem join_support {s : Set V} :
    Supported joinPos s ↔ ∀ b, Supported base (slice s b) := by
  constructor
  · rintro ⟨f, t, hle, heq⟩ b
    refine ⟨f.comp (blockIn b), t - height b * f tall, fun i => ?_, fun i => ?_⟩
    · have hi := hle (b,i)
      simp only [joinPos, map_add, map_smul, smul_eq_mul] at hi
      change f (blockIn b (base i)) ≤ _
      linarith
    · have hi := heq (b,i)
      simp only [joinPos, map_add, map_smul, smul_eq_mul] at hi
      unfold slice
      change f (blockIn b (base i)) = _ ↔ (b,i) ∈ s
      rw [← hi]
      constructor <;> intro h <;> linarith
  · intro h
    obtain ⟨f, a, hf, hfa⟩ := h false
    obtain ⟨g, b, hg, hgb⟩ := h true
    let T := (a+b)/2
    let A := (b-a)/2
    let l := f.comp (blockOut false) + g.comp (blockOut true) + A • coord (Sum.inr () : J)
    have h₀ (i : I) : l (joinPos (false,i)) = f (base i) + A := by
      simp [l, height]
    have h₁ (i : I) : l (joinPos (true,i)) = g (base i) - A := by
      simp [l, height, sub_eq_add_neg]
    refine ⟨l,T,?_,?_⟩
    · rintro ⟨_|_,i⟩
      · rw [h₀]
        dsimp [T,A]
        linarith [hf i]
      · rw [h₁]
        dsimp [T,A]
        linarith [hg i]
    · rintro ⟨_|_,i⟩
      · rw [h₀]
        change f (base i) + A = T ↔ i ∈ slice s false
        rw [← hfa]
        dsimp [T,A]
        constructor <;> intro h <;> linarith
      · rw [h₁]
        change g (base i) - A = T ↔ i ∈ slice s true
        rw [← hgb]
        dsimp [T,A]
        constructor <;> intro h <;> linarith

theorem support_equiv {ι : Type*} {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] (e : E ≃ₗᵢ[ℝ] D) (v : ι → E) (s : Set ι) :
    Supported (fun i => e (v i)) s ↔ Supported v s := by
  constructor
  · rintro ⟨f, a, h, h'⟩
    exact ⟨f.comp e.toContinuousLinearEquiv.toContinuousLinearMap, a, h, h'⟩
  · rintro ⟨f, a, h, h'⟩
    refine ⟨f.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap, a, ?_, ?_⟩
    · intro i
      simpa only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using h i
    · intro i
      simpa only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using h' i

noncomputable def joinMap : JoinSpace ≃ₗᵢ[ℝ] Ambient 9 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ((Fintype.equivFin J).trans (finCongr (by decide)))

noncomputable def pv (a : V) : Ambient 9 := joinMap (joinPos a)

theorem pv_support {s : Set V} :
    Supported pv s ↔ ∀ b, Supported base (slice s b) :=
  (support_equiv joinMap joinPos s).trans join_support

theorem pv_singleton (a : V) : Supported pv {a} := by
  apply pv_support.mpr
  intro b
  rcases a with ⟨c,i⟩
  by_cases h : b = c
  · subst b
    have eq : slice ({(c,i)} : Set V) c = {i} := by ext j; simp [slice]
    rw [eq]
    exact base_singleton i
  · have eq : slice ({(c,i)} : Set V) b = ∅ := by ext j; simp [slice,h]
    rw [eq]
    exact empty_supported base

theorem pv_injective : Function.Injective pv := by
  intro a b hab
  obtain ⟨l, t, _, ht⟩ := pv_singleton b
  exact (ht a).mp (hab ▸ (ht b).mpr rfl)

theorem join_centered : (∑ a, joinPos a) = 0 := by
  rw [Fintype.sum_prod_type]
  have hsum (b : Bool) : (∑ i : I, joinPos (b,i)) = (10 * height b) • tall := by
    simp only [joinPos, Finset.sum_add_distrib, ← map_sum, base_centered, map_zero, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_ofNat]
  simp only [hsum, Fintype.sum_bool, height]
  norm_num

theorem pv_centered : (∑ a, pv a) = 0 := by
  simp only [pv, ← map_sum, join_centered, map_zero]

def flip : Equiv.Perm V where
  toFun a := (!a.1, a.2)
  invFun a := (!a.1, a.2)
  left_inv a := by simp
  right_inv a := by simp

def twist : Equiv.Perm V where
  toFun a := (a.1, if a.1 then centralPerm a.2 else a.2)
  invFun a := (a.1, if a.1 then centralPerm a.2 else a.2)
  left_inv := by
    rintro ⟨_|_,i⟩
    · rfl
    · simp [centralPerm_apply_inv]
  right_inv := by
    rintro ⟨_|_,i⟩
    · rfl
    · simp [centralPerm_apply_inv]

theorem equiv_image_iff {T : Type*} (e : Equiv.Perm T) (s : Set T) (x : T) :
    x ∈ e '' s ↔ e.symm x ∈ s := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa only [Equiv.symm_apply_apply] using hy
  · intro h
    exact ⟨e.symm x,h,e.apply_symm_apply x⟩

theorem flip_invol : Function.Involutive flip := flip.left_inv

theorem twist_invol : Function.Involutive twist := twist.left_inv

theorem flip_slice (s : Set V) (b : Bool) :
    slice (flip '' s) b = slice s (!b) := by
  ext i
  change (b,i) ∈ flip '' s ↔ (!b,i) ∈ s
  rw [equiv_image_iff]
  rfl

theorem twist_slice (s : Set V) (b : Bool) :
    slice (twist '' s) b = if b then centralPerm '' slice s b else slice s b := by
  ext i
  change (b,i) ∈ twist '' s ↔ _
  rw [equiv_image_iff]
  cases b
  · rfl
  · simp only [if_true, equiv_image_iff]
    have he : centralPerm.symm i = centralPerm i := centralPerm.injective (by
      rw [Equiv.apply_symm_apply, centralPerm_apply_inv])
    rw [he]
    rfl

theorem flip_preserves {s : Set V} (hs : Supported pv s) : Supported pv (flip '' s) := by
  apply pv_support.mpr
  intro b
  rw [flip_slice]
  exact pv_support.mp hs (!b)

theorem twist_preserves {s : Set V} (hs : Supported pv s) : Supported pv (twist '' s) := by
  apply pv_support.mpr
  intro b
  rw [twist_slice]
  cases b
  · simpa using pv_support.mp hs false
  · simpa using central_image (pv_support.mp hs true)

abbrev Labels := {s : Set V // Supported pv s}

noncomputable def permLabels (e : Equiv.Perm V) (hinv : Function.Involutive e)
    (h : ∀ {s : Set V}, Supported pv s → Supported pv (e '' s)) : Labels ≃o Labels where
  toFun s := ⟨e '' s.val, h s.property⟩
  invFun s := ⟨e '' s.val, h s.property⟩
  left_inv s := by
    apply Subtype.ext
    change e '' (e '' s.val) = s.val
    rw [Set.image_image, show (fun x => e (e x)) = id from funext hinv, Set.image_id]
  right_inv s := by
    apply Subtype.ext
    change e '' (e '' s.val) = s.val
    rw [Set.image_image, show (fun x => e (e x)) = id from funext hinv, Set.image_id]
  map_rel_iff' := by
    intro s t
    exact Set.image_subset_image_iff e.injective

noncomputable def flipLabel : Labels ≃o Labels :=
  permLabels flip flip_invol flip_preserves

noncomputable def twistLabel : Labels ≃o Labels :=
  permLabels twist twist_invol twist_preserves

end Mo362652

open OMA.S_mo_362652
namespace Mo362652

def shape (s t : Set I) : Set V :=
  {p | if p.1 then p.2 ∈ t else p.2 ∈ s}

theorem shape_supported {s t : Set I} (hs : Supported base s) (ht : Supported base t) :
    Supported pv (shape s t) := by
  apply pv_support.mpr
  intro b
  cases b
  · simpa [slice, shape] using hs
  · simpa [slice, shape] using ht

def flag (n : ℕ) : Set I := if 5 ≤ n then univ else {i | i.val < n}

theorem flag_supported (n : ℕ) : Supported base (flag n) := by
  by_cases h : 5 ≤ n
  · simpa [flag,h] using all_supported base
  · apply supported_iff.mpr
    refine Or.inr ⟨0, ?_⟩
    intro i hi
    have hh : i.val < n := by simpa [flag,h] using hi
    have hhi : i.val < 4 := by omega
    exact (show ∀ j : I, j.val < 4 → j ∈ facets (0 : F) by decide) i hhi

theorem flag_mono : Monotone flag := by
  intro n m hnm i hi
  by_cases h : 5 ≤ m
  · simp [flag,h]
  · have h' : ¬ 5 ≤ n := by omega
    simp only [flag, h, h', if_false] at hi ⊢
    exact hi.trans_le hnm

theorem flag_next {n : ℕ} (h : n < 5) :
    ∃ i : I, i ∈ flag (n + 1) ∧ i ∉ flag n := by
  refine ⟨⟨n, by omega⟩, ?_, ?_⟩
  · by_cases hi : 5 ≤ n+1 <;> simp [flag,hi]
  · simp [flag, show ¬ 5 ≤ n by omega]

/-- A flag through the first copy and then through the whole join. -/
def chain (n : ℕ) : Labels :=
  ⟨shape (flag (n+1)) (flag (n-4)), shape_supported (flag_supported _) (flag_supported _)⟩

theorem chain_step (n : ℕ) (hn : n < 9) : chain n < chain (n+1) := by
  refine lt_of_le_not_ge ?_ ?_
  · intro x hx
    rcases x with ⟨_|_,i⟩
    · exact flag_mono (by omega) hx
    · exact flag_mono (by omega) hx
  · intro h
    by_cases hh : n < 4
    · obtain ⟨i, hi, hni⟩ := flag_next (n := n+1) (by omega)
      exact hni (h (a := (false,i)) hi)
    · obtain ⟨i, hi, hni⟩ := flag_next (n := n-4) (by omega)
      have eq : n + 1 - 4 = n - 4 + 1 := by omega
      have hmem : (true,i) ∈ (chain (n+1)).val := by
        change i ∈ flag (n+1-4)
        rwa [eq]
      exact hni (h hmem)

theorem chain_nonempty (n : ℕ) : (chain n).val.Nonempty := by
  refine ⟨(false,0), ?_⟩
  change (0 : I) ∈ flag (n+1)
  by_cases h : 5 ≤ n+1 <;> simp [flag,h]

theorem chain_nine : (chain 9).val = univ := by
  ext p
  rcases p with ⟨_|_,i⟩ <;> simp [chain,shape,flag]

theorem rank_advance {S : Set (Ambient 9)}
    (lab : Labels ≃o {F // IsExposed ℝ S F})
    (hne : ∀ n, (lab (chain n)).val.Nonempty)
    {i j : ℕ} (hij : i + j ≤ 9) :
    Module.finrank ℝ (affineSpan ℝ (lab (chain i)).val).direction + j ≤
      Module.finrank ℝ (affineSpan ℝ (lab (chain (i+j))).val).direction := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := ih (by omega)
    have hlt := face_rank_lt (hne (i+j)) (lab.strictMono (chain_step (i+j) (by omega)))
    exact Nat.le_trans (Nat.succ_le_succ h) hlt

theorem finrank_ambient (d : ℕ) : Module.finrank ℝ (Ambient d) = d := by
  rw [(EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv.finrank_eq, Module.finrank_pi]
  simp

noncomputable def vertices : Finset (Ambient 9) := by
  classical
  exact Finset.univ.image pv

theorem vertices_range : (vertices : Set (Ambient 9)) = range pv := by
  classical
  simp [vertices]

theorem vertices_full : affineSpan ℝ (vertices : Set (Ambient 9)) = ⊤ := by
  let e := faceLabels pv
  have hn (i : ℕ) : (e (chain i)).val.Nonempty := by
    obtain ⟨a, ha⟩ := chain_nonempty i
    exact ⟨pv a, subset_convexHull ℝ _ ⟨a, ha, rfl⟩⟩
  have hr := rank_advance e hn (i := 0) (j := 9) (by decide)
  have he : (e (chain (0+9))).val = convexHull ℝ (range pv) := by
    change convexHull ℝ (pv '' (chain 9).val) = _
    rw [chain_nine, Set.image_univ]
  rw [he, hull_affineSpan] at hr
  have htop : (affineSpan ℝ (range pv)).direction = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_ambient]
    exact le_antisymm (by simpa only [finrank_ambient] using
      Submodule.finrank_le (affineSpan ℝ (range pv)).direction) (by omega)
  rw [vertices_range]
  apply top_unique
  intro x _
  have hp : pv (false,0) ∈ affineSpan ℝ (range pv) :=
    subset_affineSpan ℝ _ (mem_range_self _)
  have hd : x - pv (false,0) ∈ (affineSpan ℝ (range pv)).direction := by rw [htop]; trivial
  have hx := AffineSubspace.vadd_mem_of_mem_direction hd hp
  change x - pv (false,0) + pv (false,0) ∈ affineSpan ℝ (range pv) at hx
  rwa [sub_add_cancel] at hx

theorem vertices_extreme : (convexHull ℝ (vertices : Set (Ambient 9))).extremePoints ℝ =
    (vertices : Set (Ambient 9)) := by
  rw [vertices_range]
  apply Set.Subset.antisymm extremePoints_convexHull_subset
  rintro _ ⟨a, rfl⟩
  have h := support_face pv (pv_singleton a)
  rw [Set.image_singleton, convexHull_singleton] at h
  exact isExtreme_singleton.mp h.isExtreme

noncomputable def joinPoly : Polytope 9 where
  vertices := vertices
  nonempty := by
    have h : pv (false,0) ∈ (vertices : Set (Ambient 9)) := by
      rw [vertices_range]
      exact mem_range_self _
    exact ⟨_, h⟩
  fullDimensional := vertices_full
  vertexSet := vertices_extreme
  centered := by
    classical
    change ∑ x ∈ Finset.univ.image pv, x = 0
    rw [Finset.sum_image (fun a _ b _ hab => pv_injective hab)]
    exact pv_centered

theorem joinPoly_body : joinPoly.body = convexHull ℝ (range pv) := by
  change convexHull ℝ (vertices : Set (Ambient 9)) = _
  rw [vertices_range]

noncomputable def joinLabels : Labels ≃o joinPoly.Face :=
  (faceLabels pv).trans {
    toFun := fun F => ⟨F.val, joinPoly_body.symm ▸ F.property⟩
    invFun := fun F => ⟨F.val, joinPoly_body ▸ F.property⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl
    map_rel_iff' := Iff.rfl }

end Mo362652

open OMA.S_mo_362652
namespace Mo362652

def boolFlip : Equiv.Perm Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

def swapCoord : Equiv.Perm J :=
  Equiv.sumCongr (Equiv.prodCongr boolFlip (Equiv.refl _)) (Equiv.refl _)

noncomputable def swapSign : JoinSpace ≃ₗᵢ[ℝ] JoinSpace :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i : J =>
    match i with
    | Sum.inl _ => LinearIsometryEquiv.refl ℝ ℝ
    | Sum.inr _ => LinearIsometryEquiv.neg ℝ)

noncomputable def flipMap : JoinSpace ≃ₗᵢ[ℝ] JoinSpace :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ swapCoord).trans swapSign

theorem flipMap_pos (a : V) : flipMap (joinPos a) = joinPos (flip a) := by
  rcases a with ⟨b,i⟩
  ext j
  rcases j with ⟨c,j⟩ | j
  · change (if (!c) = b then base i j else 0) + height b * 0 =
      (if c = !b then base i j else 0) + height (!b) * 0
    cases b <;> cases c <;> simp
  · change -(0 + height b * 1) = 0 + height (!b) * 1
    cases b <;> norm_num [height]

noncomputable def geoFlip : Ambient 9 ≃ₗᵢ[ℝ] Ambient 9 :=
  joinMap.symm.trans (flipMap.trans joinMap)

theorem geoFlip_act (a : V) : geoFlip (pv a) = pv (flip a) := by
  change joinMap (flipMap (joinMap.symm (joinMap (joinPos a)))) = _
  rw [joinMap.symm_apply_apply, flipMap_pos]
  rfl

theorem geoFlip_face (s : Set V) :
    geoFlip '' convexHull ℝ (pv '' s) = convexHull ℝ (pv '' (flip '' s)) := by
  rw [show ⇑geoFlip = ⇑geoFlip.toLinearEquiv.toLinearMap from rfl, LinearMap.image_convexHull]
  congr 1
  simp only [Set.image_image]
  congr 1
  exact funext geoFlip_act

theorem geoFlip_body (x : Ambient 9) : x ∈ joinPoly.body ↔ geoFlip x ∈ joinPoly.body := by
  have h := geoFlip_face univ
  have eh : flip '' (univ : Set V) = univ := by
    rw [Set.image_univ, flip.surjective.range_eq]
  rw [eh, Set.image_univ, ← joinPoly_body] at h
  conv_rhs => rw [← h]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    exact geoFlip.injective hyx ▸ hy

theorem geoFlip_label (a : Labels) (x : Ambient 9) :
    x ∈ (joinLabels a).val ↔ geoFlip x ∈ (joinLabels (flipLabel a)).val := by
  change x ∈ convexHull ℝ (pv '' a.val) ↔ geoFlip x ∈ convexHull ℝ (pv '' (flip '' a.val))
  rw [← geoFlip_face]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    exact geoFlip.injective hyx ▸ hy

/-- Relabel only the upper copy, then use the same orthogonal swap. -/
noncomputable def otherLabels : Labels ≃o joinPoly.Face := twistLabel.trans joinLabels

noncomputable def otherFlip : Labels ≃o Labels := twistLabel * flipLabel * twistLabel

theorem twistLabel_twice (a : Labels) : twistLabel (twistLabel a) = a := twistLabel.left_inv a

theorem otherFlip_act (a : Labels) :
    twistLabel (otherFlip a) = flipLabel (twistLabel a) := by
  change twistLabel (twistLabel (flipLabel (twistLabel a))) = _
  exact twistLabel_twice _

theorem flip_in_group : flipLabel ∈ inducedGroup joinPoly joinLabels :=
  ⟨geoFlip, geoFlip_body, geoFlip_label⟩

theorem otherFlip_in_group : otherFlip ∈ inducedGroup joinPoly otherLabels := by
  refine ⟨geoFlip, geoFlip_body, fun a x => ?_⟩
  change x ∈ (joinLabels (twistLabel a)).val ↔
    geoFlip x ∈ (joinLabels (twistLabel (otherFlip a))).val
  rw [otherFlip_act]
  exact geoFlip_label _ x

noncomputable def joinedAction : Labels ≃o Labels := flipLabel * otherFlip

theorem joinedAction_sing (b : Bool) (i : I) :
    joinedAction ⟨{(b,i)},pv_singleton (b,i)⟩ =
      ⟨{(b,centralPerm i)},pv_singleton (b,centralPerm i)⟩ := by
  apply Subtype.ext
  change flip '' (twist '' (flip '' (twist '' ({(b,i)} : Set V)))) =
    {(b,centralPerm i)}
  simp only [Set.image_singleton]
  cases b <;> rfl

theorem joinedAction_in_group :
    joinedAction ∈ inducedGroup joinPoly joinLabels ⊔ inducedGroup joinPoly otherLabels := by
  let G := inducedGroup joinPoly joinLabels
  let H := inducedGroup joinPoly otherLabels
  exact (G ⊔ H).mul_mem ((le_sup_left : G ≤ G ⊔ H) flip_in_group)
    ((le_sup_right : H ≤ G ⊔ H) otherFlip_in_group)

end Mo362652

open OMA.S_mo_362652
namespace Mo362652

theorem support_transport {P : Polytope 9} (lab : Labels ≃o P.Face)
    {x : V → Ambient 9} (hr : range x = (P.vertices : Set (Ambient 9)))
    (hm : ∀ s : Labels, ∀ a, x a ∈ (lab s).val ↔ a ∈ s.val)
    (s : Set V) : Supported x s ↔ Supported pv s := by
  have hb : convexHull ℝ (range x) = P.body := by rw [hr]; rfl
  constructor
  · intro hs
    let F : P.Face := ⟨convexHull ℝ (x '' s), hb ▸ support_face x hs⟩
    let t := lab.symm F
    have ht : t.val = s := by
      rw [← supported_preimage x hs]
      ext a
      rw [← hm t a]
      change x a ∈ (lab (lab.symm F)).val ↔ x a ∈ F.val
      rw [lab.apply_symm_apply]
    exact ht ▸ t.property
  · intro hs
    have hf : IsExposed ℝ (convexHull ℝ (range x)) (lab ⟨s,hs⟩).val :=
      hb.symm ▸ (lab ⟨s,hs⟩).property
    have hpre : x ⁻¹' (lab ⟨s,hs⟩).val = s := Set.ext (hm ⟨s,hs⟩)
    simpa only [hpre] using (face_support x hf).1

noncomputable def midpointPair (x : V → Ambient 9) (i : I) : Ambient 9 :=
  (2 : ℝ)⁻¹ • (x (false,i) + x (false,centralPerm i))

/-- Averaging a functional with its pullback gives one that is constant on
each pair. A proper exposed face of the lower copy cannot contain such a pair. -/
theorem midpoint_constant {x : V → Ambient 9} (hs : ∀ s, Supported x s ↔ Supported pv s)
    (g : Ambient 9 ≃ₗᵢ[ℝ] Ambient 9)
    (hg : ∀ i, g (x (false,i)) = x (false,centralPerm i)) :
    ∀ i, midpointPair x i = midpointPair x 0 := by
  intro i
  by_contra hn
  obtain ⟨j, hj⟩ : ∃ j : Fin 9, coord j (midpointPair x i) ≠ coord j (midpointPair x 0) := by
    by_contra h
    push Not at h
    exact hn (by ext j; exact h j)
  let f := coord j + (coord j).comp g.toContinuousLinearEquiv.toContinuousLinearMap
  have feval (k : I) : f (x (false,k)) =
      coord j (x (false,k)) + coord j (x (false,centralPerm k)) := by
    change coord j (x (false,k)) + coord j (g (x (false,k))) = _
    rw [hg]
  have hinv (k : I) : f (x (false,centralPerm k)) = f (x (false,k)) := by
    rw [feval, feval, centralPerm_apply_inv, add_comm]
  obtain ⟨k, hk⟩ := Finite.exists_max (fun k : I => f (x (false,k)))
  let t := f (x (false,k))
  let half := shape univ ∅
  have hhalf : Supported x half :=
    (hs _).mpr (shape_supported (all_supported base) (empty_supported base))
  have hb : ∀ a ∈ half, f (x a) ≤ t := by
    rintro ⟨_|_,j⟩ h
    · exact hk j
    · exact False.elim h
  let face := {a | a ∈ half ∧ f (x a) = t}
  have hface : Supported x face := restricted_support hhalf f t hb
  have hcut : Supported base (slice face false) := pv_support.mp ((hs _).mp hface) false
  rcases supported_iff.mp hcut with hall | ⟨l, hl⟩
  · have hval (j : I) : f (x (false,j)) = t := (show j ∈ slice face false by rw [hall]; trivial).2
    apply hj
    have hi := hval i
    have h0 := hval 0
    rw [feval] at hi h0
    unfold midpointPair
    simp only [map_smul, map_add, smul_eq_mul]
    linarith
  · have hk₀ : k ∈ slice face false := ⟨trivial, rfl⟩
    have hk₁ : centralPerm k ∈ slice face false := ⟨trivial, hinv k⟩
    exact orbit_nonface k l ⟨hl hk₀, hl hk₁⟩

def representative (i : Fin 5) : I := Fin.castAdd 5 i

def chosen (s : Fin 5 → Bool) (i : Fin 5) : I :=
  if s i then centralPerm (representative i) else representative i

noncomputable def signReal (s : Fin 5 → Bool) (i : Fin 5) : ℝ :=
  if s i then -1 else 1

def pairIndex : I → Fin 5 := ![0,1,2,3,4,4,1,2,0,3]

theorem pairIndex_lemmas : ∀ i : Fin 5, pairIndex (representative i) = i ∧
    pairIndex (centralPerm (representative i)) = i := by decide

theorem chosen_injective (s : Fin 5 → Bool) : Function.Injective (chosen s) := by
  have h : Function.LeftInverse pairIndex (chosen s) := by
    intro i
    unfold chosen
    split
    · exact (pairIndex_lemmas i).2
    · exact (pairIndex_lemmas i).1
  exact h.injective

noncomputable def signedTotal (s : Fin 5 → Bool) (j : Fin 5) (c : Fin 5 → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.erase j, signReal s i * c i

def FacetSigns (k : F) (j : Fin 5) (s : Fin 5 → Bool) : Prop :=
  (∀ i : Fin 5, chosen s i ∈ facets k ↔ i ≠ j) ∧
    centralPerm (chosen s j) ∉ facets k

instance (k : F) (j : Fin 5) (s : Fin 5 → Bool) : Decidable (FacetSigns k j s) := by
  unfold FacetSigns
  infer_instance

/-- Apply the facet functional to a dependence among the five opposite pairs.
Deleting one vertex from the facet shows that the omitted coefficient is nonzero. -/
theorem strict_bound {x : V → Ambient 9} (hs : ∀ A, Supported x A ↔ Supported pv A)
    (m : Ambient 9) {u : Fin 5 → Ambient 9}
    (hu : ∀ i, x (false,representative i) - m = u i)
    (hopp : ∀ i, x (false,centralPerm (representative i)) - m = -u i)
    (c : Fin 5 → ℝ) (hc : (∑ i, c i • u i) = 0) (hn : ∃ i, c i ≠ 0)
    (k : F) (j : Fin 5) (s : Fin 5 → Bool) (hF : FacetSigns k j s) :
    |signedTotal s j c| < |c j| := by
  let p (i : Fin 5) := x (false,chosen s i)
  let a (i : Fin 5) := signReal s i * c i
  have hp (i : Fin 5) : p i - m = signReal s i • u i := by
    by_cases hi : s i
    · simpa [p,chosen,signReal,hi] using hopp i
    · simpa [p,chosen,signReal,hi] using hu i
  have hpair (i : Fin 5) : p i - m + (x (false,centralPerm (chosen s i)) - m) = 0 := by
    by_cases hi : s i
    · simp [p,chosen,hi,centralPerm_apply_inv,hopp,hu]
    · simp [p,chosen,hi,hopp,hu]
  have hmap (f : Ambient 9 →L[ℝ] ℝ) : ∑ i, a i * (f (p i) - f m) = 0 := by
    have h := congrArg f hc
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_sub, hp, map_smul, smul_eq_mul]
    by_cases hi : s i <;> simp [a,signReal,hi]
  obtain ⟨f,t,hle,heq⟩ := (hs _).mpr
    (shape_supported (facet_supported k) (empty_supported base))
  have hlev (i : Fin 5) (hi : i ≠ j) : f (p i) = t :=
    (heq _).mpr ((hF.1 i).mpr hi)
  have hlow : f (p j) < t := lt_of_le_of_ne (hle _) (fun eq => ((hF.1 j).mp ((heq _).mp eq)) rfl)
  have hlow' : f (x (false,centralPerm (chosen s j))) < t :=
    lt_of_le_of_ne (hle _) (fun eq => hF.2 ((heq _).mp eq))
  have hsum := congrArg f (hpair j)
  simp only [map_add, map_sub, map_zero] at hsum
  have ht : 0 < t - f m := by linarith
  have ha : signedTotal s j c * (t - f m) + a j * (f (p j) - f m) = 0 := by
    have he : (∑ i ∈ Finset.univ.erase j, a i * (f (p i) - f m)) + a j * (f (p j) - f m) = 0 :=
      by
        rw [Finset.sum_erase_add Finset.univ (fun i : Fin 5 => a i * (f (p i) - f m))
          (Finset.mem_univ j)]
        exact hmap f
    have hsumEq : ∑ i ∈ Finset.univ.erase j, a i * (f (p i) - f m) =
        ∑ i ∈ Finset.univ.erase j, a i * (t - f m) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hlev i (Finset.mem_erase.mp hi).1]
    rw [hsumEq, ← Finset.sum_mul] at he
    exact he
  have hnz : c j ≠ 0 := by
    intro hj
    have haj : a j = 0 := by simp [a,hj]
    rw [haj, zero_mul, add_zero] at ha
    have htotal := (mul_eq_zero.mp ha).resolve_right ht.ne'
    have hz : (∑ i, a i) = 0 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), haj, add_zero]
      exact htotal
    obtain ⟨i, hi⟩ := hn
    have hij : i ≠ j := fun eq => hi (eq ▸ hj)
    have hsub : (facets k).erase (chosen s i) ⊆ facets k := Finset.erase_subset _ _
    obtain ⟨g,r,hg,heg⟩ := (hs _).mpr
      (shape_supported (subfacet_supported k _ hsub) (empty_supported base))
    have hdiff : ∑ l, a l * (g (p l) - r) = 0 := by
      have hm := hmap g
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, sub_zero] at hm ⊢
      exact hm
    rw [Finset.sum_eq_single i] at hdiff
    · have hgi : g (p i) < r :=
        lt_of_le_of_ne (hg _) (fun he => (Finset.notMem_erase _ _) ((heg _).mp he))
      have hai := (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hgi.ne)
      exact hi ((mul_eq_zero.mp hai).resolve_left (by
        unfold signReal
        split <;> norm_num))
    · intro l _ hli
      by_cases hlj : l = j
      · subst l
        rw [haj,zero_mul]
      · have hmem : chosen s l ∈ (facets k).erase (chosen s i) :=
          Finset.mem_erase.mpr ⟨fun eq => hli (chosen_injective s eq), (hF.1 l).mpr hlj⟩
        rw [(heg _).mpr hmem,sub_self,mul_zero]
    · simp
  have habs : |f (p j) - f m| < t - f m :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have haj : |a j| = |c j| := by
    rw [show a j = signReal s j * c j from rfl, abs_mul]
    unfold signReal
    split <;> simp
  have hh : |signedTotal s j c| * (t - f m) = |c j| * |f (p j) - f m| := by
    have he : signedTotal s j c * (t - f m) = -(a j * (f (p j) - f m)) := by linarith
    have hh := congrArg abs he
    simpa only [abs_mul, abs_neg, abs_of_pos ht, haj] using hh
  by_contra hno
  have hge := mul_le_mul_of_nonneg_right (le_of_not_gt hno) ht.le
  rw [hh] at hge
  exact (not_lt_of_ge hge) (mul_lt_mul_of_pos_left habs (abs_pos.mpr hnz))

end Mo362652

namespace Mo362652

theorem signedTotal_eq (s : Fin 5 → Bool) (j : Fin 5) (c : Fin 5 → ℝ) :
    signedTotal s j c = (∑ i, signReal s i * c i) - signReal s j * c j := by
  apply eq_sub_iff_add_eq.mpr
  exact Finset.sum_erase_add _ _ (Finset.mem_univ j)

theorem signs_contradiction (c : Fin 5 → ℝ)
    (h0 : |c 0 + c 1 + c 2 + c 3| < |c 4|)
    (h1 : |c 0 + c 1 + c 2 + c 4| < |c 3|)
    (h2 : |c 0 + c 1 + c 3 + c 4| < |c 2|)
    (h3 : |c 0 + c 2 + c 3 - c 4| < |c 1|)
    (h6 : |c 0 - c 1 + c 3 + c 4| < |c 2|)
    (h8 : |c 0 - c 1 - c 2 + c 4| < |c 3|) : False := by
  rw [abs_lt] at h0 h1 h2 h3 h6 h8
  rcases le_total 0 (c 1) with ha | ha <;>
    rcases le_total 0 (c 2) with hb | hb <;>
    rcases le_total 0 (c 3) with hd | hd <;>
    rcases le_total 0 (c 4) with he | he <;>
    simp only [abs_of_nonneg, abs_of_nonpos, ha,hb,hd,he] at h0 h1 h2 h3 h6 h8 <;>
    linarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h6.1,h6.2,h8.1,h8.2]

theorem impossible_relabeling (P : Polytope 9) (lab : Labels ≃o P.Face) :
    joinedAction ∉ inducedGroup P lab := by
  rintro ⟨g, _, hg⟩
  obtain ⟨x, hr, hm, hx⟩ := vertices_from_labels pv_singleton P lab
  have hact (i : I) : g (x (false,i)) = x (false,centralPerm i) := by
    have h := hg ⟨{(false,i)},pv_singleton (false,i)⟩ (x (false,i))
    rw [joinedAction_sing, hx, hx] at h
    exact h.mp rfl
  have hs := support_transport lab hr hm
  have hmid := midpoint_constant hs g hact
  let A := (lab (chain 4)).val
  let W := (affineSpan ℝ A).direction
  have hne (n : ℕ) : (lab (chain n)).val.Nonempty := by
    obtain ⟨a, ha⟩ := chain_nonempty n
    exact ⟨x a,(hm _ _).mpr ha⟩
  have hn := rank_advance lab hne (i := 4) (j := 5) (by decide)
  have hdim : Module.finrank ℝ W ≤ 4 := by
    have hle : Module.finrank ℝ (affineSpan ℝ (lab (chain (4+5))).val).direction ≤ 9 := by
      exact (Submodule.finrank_le _).trans_eq (finrank_ambient 9)
    change Module.finrank ℝ W + 5 ≤ _ at hn
    omega
  have hleft (i : I) : x (false,i) ∈ A := by
    apply (hm _ _).mpr
    change i ∈ flag 5
    simp [flag]
  let m := midpointPair x 0
  have hmem : m ∈ A := by
    have hc := (lab (chain 4)).property.convex (convex_convexHull ℝ _)
    have h := hc (hleft 0) (hleft (centralPerm 0))
      (a := (2 : ℝ)⁻¹) (b := (2 : ℝ)⁻¹) (by norm_num) (by norm_num) (by norm_num)
    simpa only [m, midpointPair, smul_add] using h
  let u (i : Fin 5) := x (false,representative i) - m
  let uW (i : Fin 5) : W := ⟨u i, AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ _ (hleft _)) (subset_affineSpan ℝ _ hmem)⟩
  have hnli : ¬ LinearIndependent ℝ uW := by
    intro hh
    have hz := hh.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hz
    omega
  rw [Fintype.linearIndependent_iff] at hnli
  push Not at hnli
  obtain ⟨c, hcw, hnc⟩ := hnli
  have hc : (∑ i, c i • u i) = 0 := by
    have hh := congrArg W.subtype hcw
    simp only [map_sum, map_smul, map_zero] at hh
    exact hh
  have hop (i : Fin 5) : x (false, centralPerm (representative i)) - m = -u i := by
    change _ - midpointPair x 0 = -(x (false,representative i) - midpointPair x 0)
    rw [← hmid (representative i)]
    unfold midpointPair
    module
  have strict := strict_bound hs m (u := u) (fun _ => rfl) hop c hc hnc
  have t0 := strict 0 4 ![false,false,false,false,false] (by decide)
  have t1 := strict 1 3 ![false,false,false,false,false] (by decide)
  have t2 := strict 2 2 ![false,false,false,false,false] (by decide)
  have t3 := strict 3 1 ![false,false,false,false,true] (by decide)
  have t6 := strict 6 2 ![false,true,false,false,false] (by decide)
  have t8 := strict 8 3 ![false,true,true,false,false] (by decide)
  rw [signedTotal_eq, Fin.sum_univ_five] at t0 t1 t2 t3 t6 t8
  change |1*c 0 + 1*c 1 + 1*c 2 + 1*c 3 + 1*c 4 - 1*c 4| < |c 4| at t0
  change |1*c 0 + 1*c 1 + 1*c 2 + 1*c 3 + 1*c 4 - 1*c 3| < |c 3| at t1
  change |1*c 0 + 1*c 1 + 1*c 2 + 1*c 3 + 1*c 4 - 1*c 2| < |c 2| at t2
  change |1*c 0 + 1*c 1 + 1*c 2 + 1*c 3 + (-1)*c 4 - 1*c 1| < |c 1| at t3
  change |1*c 0 + (-1)*c 1 + 1*c 2 + 1*c 3 + 1*c 4 - 1*c 2| < |c 2| at t6
  change |1*c 0 + (-1)*c 1 + (-1)*c 2 + 1*c 3 + 1*c 4 - 1*c 3| < |c 3| at t8
  apply signs_contradiction c
  · convert t0 using 2
    ring
  · convert t1 using 2
    ring
  · convert t2 using 2
    ring
  · convert t3 using 2
    ring
  · convert t6 using 2
    ring
  · convert t8 using 2
    ring

end Mo362652

open Mo362652

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362652.main) := by
  intro h
  obtain ⟨P, lab, hsub⟩ := h 9 Labels joinPoly joinPoly joinLabels otherLabels
  exact impossible_relabeling P lab (hsub joinedAction_in_group)
