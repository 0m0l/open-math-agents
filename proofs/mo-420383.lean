import OMAStatements.S_mo_420383

open Set Filter Topology Metric
open scoped BigOperators

namespace MO420383Proof

open OMA.S_mo_420383

variable {n : ℕ}

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Section 1: Polytope faces, relative interiors, and radial boundary hits -/

private lemma isPolytope_convex {Q : Set (E n)} (hQ : IsPolytope Q) : Convex ℝ Q := by
  rcases hQ with ⟨S, _, rfl⟩
  exact convex_convexHull ℝ _

private lemma isPolytope_nonempty {Q : Set (E n)} (hQ : IsPolytope Q) : Q.Nonempty := by
  rcases hQ with ⟨S, hS, rfl⟩
  exact (Finset.coe_nonempty.mpr hS).convexHull

private lemma isPolytope_isCompact {Q : Set (E n)} (hQ : IsPolytope Q) : IsCompact Q := by
  rcases hQ with ⟨S, _, rfl⟩
  exact S.finite_toSet.isCompact_convexHull ℝ

private lemma isPolytope_isClosed {Q : Set (E n)} (hQ : IsPolytope Q) : IsClosed Q :=
  (isPolytope_isCompact hQ).isClosed

private lemma isExposed_exists_le_eq {Q F : Set (E n)} (hF : IsExposed ℝ Q F) (hne : F.Nonempty) :
    ∃ (l : StrongDual ℝ (E n)) (c : ℝ), (∀ x ∈ Q, l x ≤ c) ∧ F = {x ∈ Q | l x = c} := by
  obtain ⟨l, rfl⟩ := hF hne
  obtain ⟨w, hw⟩ := hne
  refine ⟨l, l w, fun x hx => hw.2 x hx, ?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨hx.1, le_antisymm (hw.2 x hx.1) (hx.2 w hw.1)⟩
  · rintro ⟨hxQ, hlx⟩
    exact ⟨hxQ, fun y hy => hlx ▸ hw.2 y hy⟩

private lemma isExposed_convex {Q F : Set (E n)} (hQ : Convex ℝ Q) (hF : IsExposed ℝ Q F) :
    Convex ℝ F := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact convex_empty
  · obtain ⟨l, c, _, rfl⟩ := isExposed_exists_le_eq hF hne
    intro x hx y hy a b ha hb hab
    refine ⟨hQ hx.1 hy.1 ha hb hab, ?_⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx.2, hy.2]
    linear_combination c * hab

private lemma isPolytope_of_isExposed {Q F : Set (E n)} (hQ : IsPolytope Q)
    (hF : IsExposed ℝ Q F) (hne : F.Nonempty) : IsPolytope F := by
  classical
  rcases hQ with ⟨S, _, rfl⟩
  obtain ⟨l, c, hle, hFeq⟩ := isExposed_exists_le_eq hF hne
  set S' : Finset (E n) := S.filter (fun s => s ∈ F)
  have hF_sub : F = convexHull ℝ (S' : Set (E n)) := by
    apply Subset.antisymm
    · intro x hx
      have hxQ : x ∈ convexHull ℝ (S : Set (E n)) := by rw [hFeq] at hx; exact hx.1
      rw [Finset.convexHull_eq] at hxQ
      rcases hxQ with ⟨w, hw0, hw1, hwx⟩
      have hlx : l x = c := by rw [hFeq] at hx; exact hx.2
      have hzero : ∑ s ∈ S, w s * (c - l s) = 0 := by
        have h1 : ∑ s ∈ S, w s * l s = c := by
          rw [← hlx, ← hwx, S.centerMass_eq_of_sum_1 id hw1, map_sum]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          simp only [id_eq, map_smul, smul_eq_mul]
        calc
          ∑ s ∈ S, w s * (c - l s) = (∑ s ∈ S, w s) * c - ∑ s ∈ S, w s * l s := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          _ = 1 * c - c := by rw [hw1, h1]
          _ = 0 := by ring
      have hterm_nn : ∀ s ∈ S, 0 ≤ w s * (c - l s) := fun s hs =>
        mul_nonneg (hw0 s hs) (sub_nonneg.mpr (hle s (subset_convexHull ℝ (S : Set (E n)) hs)))
      have hsupp : ∀ s ∈ S, w s ≠ 0 → s ∈ S' := by
        intro s hs hws
        have h0 : w s * (c - l s) = 0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hzero s hs
        have hls : l s = c := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hws) |>.symm
        exact Finset.mem_filter.mpr ⟨hs, by rw [hFeq]; exact ⟨subset_convexHull ℝ _ hs, hls⟩⟩
      rw [Finset.convexHull_eq]
      refine ⟨w, fun s hs => hw0 s (Finset.mem_filter.mp hs).1, ?_, ?_⟩
      · rw [← hw1]
        exact Finset.sum_subset (Finset.filter_subset _ S) (fun s hs hns => by
          by_contra hne0
          exact hns (hsupp s hs hne0))
      · rw [S'.centerMass_eq_of_sum_1 id (by
          rw [← hw1]
          exact Finset.sum_subset (Finset.filter_subset _ S) (fun s hs hns => by
            by_contra hne0; exact hns (hsupp s hs hne0)))]
        rw [← hwx, S.centerMass_eq_of_sum_1 id hw1]
        exact Finset.sum_subset (Finset.filter_subset _ S) (fun s hs hns => by
          have hwz : w s = 0 := by by_contra hne0; exact hns (hsupp s hs hne0)
          simp [hwz])
    · refine convexHull_min ?_ (isExposed_convex (convex_convexHull ℝ _) hF)
      intro s hs
      exact (Finset.mem_filter.mp hs).2
  have hS'ne : S'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.coe_empty, convexHull_empty] at hF_sub
    exact hne.ne_empty hF_sub
  exact ⟨S', hS'ne, hF_sub⟩

private lemma isExposed_trans_of_polytope {Q F F' : Set (E n)} (hQ : IsPolytope Q)
    (hQF : IsExposed ℝ Q F) (hFF' : IsExposed ℝ F F') (hF'ne : F'.Nonempty) :
    IsExposed ℝ Q F' := by
  classical
  have hF'subF : F' ⊆ F := hFF'.subset
  have hFne : F.Nonempty := hF'ne.mono hF'subF
  obtain ⟨S, hSne, rfl⟩ := hQ
  obtain ⟨l₁, c₁, hle₁, hFeq⟩ := isExposed_exists_le_eq hQF hFne
  obtain ⟨l₂, c₂, hle₂, hF'eq⟩ := isExposed_exists_le_eq hFF' hF'ne
  set Sout : Finset (E n) := S.filter (fun s => s ∉ F)
  by_cases hout : Sout = ∅
  · have hFQ : F = convexHull ℝ (S : Set (E n)) := by
      apply Subset.antisymm hQF.subset
      refine convexHull_min (fun s hs => ?_) (isExposed_convex (convex_convexHull ℝ _) hQF)
      by_contra hns
      have hmem : s ∈ Sout := Finset.mem_filter.mpr ⟨hs, hns⟩
      rw [hout] at hmem
      exact Finset.notMem_empty s hmem
    rwa [← hFQ]
  · have hout_ne : Sout.Nonempty := Finset.nonempty_iff_ne_empty.mpr hout
    have hlt_out : ∀ s ∈ Sout, 0 < c₁ - l₁ s := by
      intro s hs
      have hsS : s ∈ S := (Finset.mem_filter.mp hs).1
      have hnsF : s ∉ F := (Finset.mem_filter.mp hs).2
      have hle : l₁ s ≤ c₁ := hle₁ s (subset_convexHull ℝ _ hsS)
      have hne : l₁ s ≠ c₁ := fun heq =>
        hnsF (by rw [hFeq]; exact ⟨subset_convexHull ℝ _ hsS, heq⟩)
      linarith [lt_of_le_of_ne hle hne]
    set d : ℝ := Sout.inf' hout_ne (fun s => c₁ - l₁ s)
    have hd : 0 < d := (Finset.lt_inf'_iff hout_ne).mpr hlt_out
    set M : ℝ := S.sup' hSne (fun s => |l₂ s - c₂|) + 1
    have hM : 0 < M := by
      obtain ⟨s₀, hs₀⟩ := id hSne
      have h0 : 0 ≤ S.sup' hSne (fun s => |l₂ s - c₂|) :=
        le_trans (abs_nonneg _) (Finset.le_sup' (fun s => |l₂ s - c₂|) hs₀)
      linarith
    set ε : ℝ := d / (2 * M)
    have hε : 0 < ε := by positivity
    set l : StrongDual ℝ (E n) := l₁ + ε • l₂
    set c : ℝ := c₁ + ε * c₂
    have hvert_le : ∀ s ∈ S, l s ≤ c := by
      intro s hs
      change l₁ s + ε * l₂ s ≤ c₁ + ε * c₂
      by_cases hsF : s ∈ F
      · have h1 : l₁ s = c₁ := (by rw [hFeq] at hsF; exact hsF.2)
        have h2 : l₂ s ≤ c₂ := hle₂ s hsF
        nlinarith
      · have hsOut : s ∈ Sout := Finset.mem_filter.mpr ⟨hs, hsF⟩
        have h1 : d ≤ c₁ - l₁ s := Finset.inf'_le (fun s => c₁ - l₁ s) hsOut
        have h2 : l₂ s - c₂ ≤ M := by
          have hleM : |l₂ s - c₂| ≤ S.sup' hSne (fun s => |l₂ s - c₂|) :=
            Finset.le_sup' (fun s => |l₂ s - c₂|) hs
          linarith [(abs_le.mp hleM).2]
        have hεM : ε * M = d / 2 := by
          simp only [ε]; field_simp [hM.ne']
        nlinarith
    have hvert_eq : ∀ s ∈ S, l s = c → s ∈ F' := by
      intro s hs hls
      change l₁ s + ε * l₂ s = c₁ + ε * c₂ at hls
      by_cases hsF : s ∈ F
      · have h1 : l₁ s = c₁ := (by rw [hFeq] at hsF; exact hsF.2)
        have h2 : l₂ s = c₂ := by nlinarith
        rw [hF'eq]
        exact ⟨hsF, h2⟩
      · exfalso
        have hsOut : s ∈ Sout := Finset.mem_filter.mpr ⟨hs, hsF⟩
        have h1 : d ≤ c₁ - l₁ s := Finset.inf'_le (fun s => c₁ - l₁ s) hsOut
        have h2 : l₂ s - c₂ ≤ M := by
          have hleM : |l₂ s - c₂| ≤ S.sup' hSne (fun s => |l₂ s - c₂|) :=
            Finset.le_sup' (fun s => |l₂ s - c₂|) hs
          linarith [(abs_le.mp hleM).2]
        have hεM : ε * M = d / 2 := by
          simp only [ε]; field_simp [hM.ne']
        nlinarith
    have hQ_le : ∀ x ∈ convexHull ℝ (S : Set (E n)), l x ≤ c := by
      intro x hx
      rw [Finset.convexHull_eq] at hx
      rcases hx with ⟨w, hw0, hw1, hwx⟩
      rw [← hwx, S.centerMass_eq_of_sum_1 id hw1, map_sum]
      calc
        ∑ s ∈ S, l (w s • id s) = ∑ s ∈ S, w s * l s := by
          refine Finset.sum_congr rfl (fun s _ => by simp only [id_eq, map_smul, smul_eq_mul])
        _ ≤ ∑ s ∈ S, w s * c :=
          Finset.sum_le_sum (fun s hs => mul_le_mul_of_nonneg_left (hvert_le s hs) (hw0 s hs))
        _ = (∑ s ∈ S, w s) * c := (Finset.sum_mul _ _ _).symm
        _ = c := by rw [hw1, one_mul]
    intro _
    refine ⟨l, ?_⟩
    ext x
    constructor
    · intro hx
      have hxF : x ∈ F := hF'subF hx
      have hxQ : x ∈ convexHull ℝ (S : Set (E n)) := hQF.subset hxF
      have hlx : l x = c := by
        change l₁ x + ε * l₂ x = c₁ + ε * c₂
        have h1 : l₁ x = c₁ := by rw [hFeq] at hxF; exact hxF.2
        have h2 : l₂ x = c₂ := by rw [hF'eq] at hx; exact hx.2
        rw [h1, h2]
      exact ⟨hxQ, fun y hy => hlx ▸ hQ_le y hy⟩
    · rintro ⟨hxQ, hxM⟩
      obtain ⟨w₀, hw₀⟩ := hF'ne
      have hl_w₀ : l w₀ = c := by
        have hw₀F : w₀ ∈ F := hF'subF hw₀
        change l₁ w₀ + ε * l₂ w₀ = c₁ + ε * c₂
        have h1 : l₁ w₀ = c₁ := by rw [hFeq] at hw₀F; exact hw₀F.2
        have h2 : l₂ w₀ = c₂ := by rw [hF'eq] at hw₀; exact hw₀.2
        rw [h1, h2]
      have hlx : l x = c := le_antisymm (hQ_le x hxQ) (hl_w₀ ▸ hxM w₀ (hQF.subset (hF'subF hw₀)))
      rw [Finset.convexHull_eq] at hxQ
      rcases hxQ with ⟨w, hw0, hw1, hwx⟩
      have hzero : ∑ s ∈ S, w s * (c - l s) = 0 := by
        have h1 : ∑ s ∈ S, w s * l s = c := by
          rw [← hlx, ← hwx, S.centerMass_eq_of_sum_1 id hw1, map_sum]
          refine Finset.sum_congr rfl (fun s _ => by simp only [id_eq, map_smul, smul_eq_mul])
        calc
          ∑ s ∈ S, w s * (c - l s) = (∑ s ∈ S, w s) * c - ∑ s ∈ S, w s * l s := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          _ = 1 * c - c := by rw [hw1, h1]
          _ = 0 := by ring
      have hterm_nn : ∀ s ∈ S, 0 ≤ w s * (c - l s) := fun s hs =>
        mul_nonneg (hw0 s hs) (sub_nonneg.mpr (hvert_le s hs))
      have hF'conv : Convex ℝ F' := isExposed_convex (isExposed_convex (convex_convexHull ℝ _) hQF) hFF'
      rw [← hwx, S.centerMass_eq_of_sum_1 id hw1]
      simp only [id_eq]
      set T : Finset (E n) := S.filter (fun s => w s ≠ 0)
      have hsumT : ∑ s ∈ T, w s = 1 := by
        rw [← hw1]
        exact Finset.sum_subset (Finset.filter_subset _ S) (fun s hs hns => by
          by_contra hne0; exact hns (Finset.mem_filter.mpr ⟨hs, hne0⟩))
      have heqT : ∑ s ∈ S, w s • s = ∑ s ∈ T, w s • s := by
        symm
        exact Finset.sum_subset (Finset.filter_subset _ S) (fun s hs hns => by
          have : w s = 0 := by by_contra hne0; exact hns (Finset.mem_filter.mpr ⟨hs, hne0⟩)
          simp [this])
      rw [heqT]
      refine hF'conv.sum_mem (fun s hs => hw0 s (Finset.mem_filter.mp hs).1) hsumT (fun s hs => ?_)
      have hsS : s ∈ S := (Finset.mem_filter.mp hs).1
      have hws : w s ≠ 0 := (Finset.mem_filter.mp hs).2
      have h0 : w s * (c - l s) = 0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hzero s hsS
      have hls : l s = c := (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hws)).symm
      exact hvert_eq s hsS hls

private lemma mem_intrinsicInterior_iff_open_in_vectorSpan {Q : Set (E n)} {x : E n} (hx : x ∈ Q) :
    x ∈ intrinsicInterior ℝ Q ↔
      (0 : vectorSpan ℝ Q) ∈ interior {v : vectorSpan ℝ Q | x + (v : E n) ∈ Q} := by
  let p : affineSpan ℝ Q := ⟨x, subset_affineSpan ℝ Q hx⟩
  have hto_mem : ∀ v : vectorSpan ℝ Q, x + (v : E n) ∈ affineSpan ℝ Q := fun v => by
    have hv : (v : E n) ∈ (affineSpan ℝ Q).direction := by
      rw [direction_affineSpan]; exact v.2
    have hmem := AffineSubspace.vadd_mem_of_mem_direction hv p.2
    simpa only [p, vadd_eq_add, add_comm] using hmem
  have hinv_mem : ∀ q : affineSpan ℝ Q, (q : E n) - x ∈ vectorSpan ℝ Q := fun q => by
    have hq : (q : E n) -ᵥ x ∈ (affineSpan ℝ Q).direction :=
      AffineSubspace.vsub_mem_direction q.2 p.2
    rwa [direction_affineSpan, vsub_eq_sub] at hq
  let φ : vectorSpan ℝ Q ≃ₜ affineSpan ℝ Q :=
    { toFun := fun v => ⟨x + (v : E n), hto_mem v⟩
      invFun := fun q => ⟨(q : E n) - x, hinv_mem q⟩
      left_inv := fun v => Subtype.ext (by simp)
      right_inv := fun q => Subtype.ext (by simp)
      continuous_toFun :=
        Continuous.subtype_mk (continuous_const.add continuous_subtype_val) hto_mem
      continuous_invFun :=
        Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) hinv_mem }
  have hpre : φ ⁻¹' (((↑) : affineSpan ℝ Q → E n) ⁻¹' Q) =
      {v : vectorSpan ℝ Q | x + (v : E n) ∈ Q} := rfl
  rw [mem_intrinsicInterior]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hy0 : φ 0 = y := Subtype.ext (by simp [φ, hyx])
    rw [← hpre, ← φ.preimage_interior, mem_preimage, hy0]
    exact hy
  · intro h0
    refine ⟨φ 0, ?_, by simp [φ]⟩
    rw [← hpre, ← φ.preimage_interior, mem_preimage] at h0
    exact h0

private lemma combo_intrinsicInterior_self_mem {Q : Set (E n)} (hQ : Convex ℝ Q)
    {p y : E n} (hp : p ∈ intrinsicInterior ℝ Q) (hy : y ∈ Q)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • p + b • y ∈ intrinsicInterior ℝ Q := by
  have hpQ : p ∈ Q := intrinsicInterior_subset hp
  let T : Set (vectorSpan ℝ Q) := {v : vectorSpan ℝ Q | p + (v : E n) ∈ Q}
  have hTconv : Convex ℝ T := by
    intro u hu v hv s t hs ht hst
    change p + (s • (u : E n) + t • (v : E n)) ∈ Q
    have hrew : p + (s • (u : E n) + t • (v : E n)) = s • (p + (u : E n)) + t • (p + (v : E n)) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hst, one_smul]
    rw [hrew]
    exact hQ hu hv hs ht hst
  have h0int : (0 : vectorSpan ℝ Q) ∈ interior T :=
    (mem_intrinsicInterior_iff_open_in_vectorSpan hpQ).mp hp
  have hvmem : y - p ∈ vectorSpan ℝ Q := by
    rw [← vsub_eq_sub]; exact vsub_mem_vectorSpan ℝ hy hpQ
  let v : vectorSpan ℝ Q := ⟨y - p, hvmem⟩
  have hvT : v ∈ T := by change p + (y - p) ∈ Q; simpa using hy
  have hcomb_int : a • (0 : vectorSpan ℝ Q) + b • v ∈ interior T :=
    hTconv.combo_interior_self_mem_interior h0int hvT ha hb hab
  have hbv_int : b • v ∈ interior T := by simpa using hcomb_int
  have hpt : a • p + b • y = p + ((b • v : vectorSpan ℝ Q) : E n) := by
    simp only [v, Submodule.coe_smul_of_tower, smul_sub]
    have ha' : a = 1 - b := by linarith
    rw [ha', sub_smul, one_smul]
    abel
  have hptQ : a • p + b • y ∈ Q := hQ hpQ hy ha.le hb hab
  rw [mem_intrinsicInterior_iff_open_in_vectorSpan hptQ]
  let τ : vectorSpan ℝ Q ≃ₜ vectorSpan ℝ Q := Homeomorph.addLeft (b • v)
  have hpre : τ ⁻¹' T = {u : vectorSpan ℝ Q | (a • p + b • y) + (u : E n) ∈ Q} := by
    ext u
    change p + ((b • v + u : vectorSpan ℝ Q) : E n) ∈ Q ↔ (a • p + b • y) + (u : E n) ∈ Q
    rw [Submodule.coe_add, ← add_assoc, ← hpt]
  rw [← hpre, ← τ.preimage_interior, mem_preimage]
  simpa [τ] using hbv_int

private lemma eq_of_isExposed_inter_intrinsicInterior {Q F : Set (E n)} (_hQ : Convex ℝ Q)
    (hF : IsExposed ℝ Q F) (hinter : (F ∩ intrinsicInterior ℝ Q).Nonempty) : F = Q := by
  rcases hinter with ⟨x, hxF, hxint⟩
  have hxQ : x ∈ Q := intrinsicInterior_subset hxint
  obtain ⟨l, c, hle, hFeq⟩ := isExposed_exists_le_eq hF ⟨x, hxF⟩
  have hlx : l x = c := by rw [hFeq] at hxF; exact hxF.2
  apply Subset.antisymm hF.subset
  intro y hyQ
  by_contra hyF
  have hly_lt : l y < c := lt_of_le_of_ne (hle y hyQ) (fun heq => hyF (by rw [hFeq]; exact ⟨hyQ, heq⟩))
  let T : Set (vectorSpan ℝ Q) := {v : vectorSpan ℝ Q | x + (v : E n) ∈ Q}
  have h0int : (0 : vectorSpan ℝ Q) ∈ interior T :=
    (mem_intrinsicInterior_iff_open_in_vectorSpan hxQ).mp hxint
  let v : vectorSpan ℝ Q := ⟨y - x, by rw [← vsub_eq_sub]; exact vsub_mem_vectorSpan ℝ hyQ hxQ⟩
  have htend : Tendsto (fun t : ℝ => (-t) • v) (𝓝 0) (𝓝 (0 : vectorSpan ℝ Q)) := by
    have : Tendsto (fun t : ℝ => (-t) • v) (𝓝 0) (𝓝 ((-0 : ℝ) • v)) :=
      (continuous_id.neg.smul continuous_const).tendsto 0
    simpa using this
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (-t) • v ∈ T :=
    htend.eventually (mem_interior_iff_mem_nhds.mp h0int)
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨r, hr, hball⟩
  set t : ℝ := r / 2
  have htpos : 0 < t := half_pos hr
  have htmem : (-t) • v ∈ T := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos htpos]; simp only [t]; linarith)
  have hx'Q : x + ((-t) • (y - x)) ∈ Q := htmem
  have hlx' : l (x + (-t) • (y - x)) ≤ c := hle _ hx'Q
  rw [map_add, map_smul, map_sub, smul_eq_mul, hlx] at hlx'
  nlinarith

private lemma exists_exposed_intrinsicInterior_aux (d : ℕ) :
    ∀ {Q : Set (E n)}, IsPolytope Q → Module.finrank ℝ (vectorSpan ℝ Q) ≤ d →
      ∀ x ∈ Q, ∃ F, F.Nonempty ∧ IsExposed ℝ Q F ∧ x ∈ intrinsicInterior ℝ F := by
  induction d with
  | zero =>
    intro Q hQ hdim x hx
    refine ⟨Q, ⟨x, hx⟩, IsExposed.refl Q, ?_⟩
    rw [mem_intrinsicInterior_iff_open_in_vectorSpan hx]
    have hsub : Subsingleton (vectorSpan ℝ Q) :=
      Module.finrank_zero_iff.mp (Nat.le_zero.mp hdim)
    have huniv : {v : vectorSpan ℝ Q | x + (v : E n) ∈ Q} = univ := by
      ext v
      have hv0 : v = 0 := Subsingleton.elim v 0
      simp [hv0, hx]
    rw [huniv, interior_univ]
    trivial
  | succ d ih =>
    intro Q hQ hdim x hx
    by_cases hxint : x ∈ intrinsicInterior ℝ Q
    · exact ⟨Q, ⟨x, hx⟩, IsExposed.refl Q, hxint⟩
    · let W := vectorSpan ℝ Q
      let T : Set W := {v : W | x + (v : E n) ∈ Q}
      have hQconv : Convex ℝ Q := isPolytope_convex hQ
      have hTconv : Convex ℝ T := by
        intro u hu v hv a b ha hb hab
        change x + (a • (u : E n) + b • (v : E n)) ∈ Q
        have hrew : x + (a • (u : E n) + b • (v : E n)) =
            a • (x + (u : E n)) + b • (x + (v : E n)) := by
          rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
        rw [hrew]
        exact hQconv hu hv ha hb hab
      have h0notint : (0 : W) ∉ interior T := by
        rwa [← mem_intrinsicInterior_iff_open_in_vectorSpan hx]
      have hTint_ne : (interior T).Nonempty := by
        obtain ⟨y₀, hy₀⟩ := (intrinsicInterior_nonempty hQconv).mpr ⟨x, hx⟩
        have hy₀Q : y₀ ∈ Q := intrinsicInterior_subset hy₀
        have hy₀_open : (0 : W) ∈ interior {v : W | y₀ + (v : E n) ∈ Q} :=
          (mem_intrinsicInterior_iff_open_in_vectorSpan hy₀Q).mp hy₀
        let v₀ : W := ⟨y₀ - x, by rw [← vsub_eq_sub]; exact vsub_mem_vectorSpan ℝ hy₀Q hx⟩
        refine ⟨v₀, ?_⟩
        let τ : W ≃ₜ W := Homeomorph.addLeft v₀
        have hpre : τ ⁻¹' T = {v : W | y₀ + (v : E n) ∈ Q} := by
          ext v
          change x + ((v₀ + v : W) : E n) ∈ Q ↔ y₀ + (v : E n) ∈ Q
          rw [Submodule.coe_add]
          simp only [v₀]
          have : x + (y₀ - x + (v : E n)) = y₀ + (v : E n) := by abel
          rw [this]
        rw [← hpre, ← τ.preimage_interior, mem_preimage] at hy₀_open
        simpa [τ] using hy₀_open
      obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hTconv.interior isOpen_interior h0notint
      have hf_le : ∀ v ∈ T, f v ≤ 0 := by
        intro v hv
        have hcl : T ⊆ closure (interior T) := by
          rw [hTconv.closure_interior_eq_closure_of_nonempty_interior hTint_ne]
          exact subset_closure
        have hcl_le : ∀ w ∈ closure (interior T), f w ≤ 0 := by
          have hsub : interior T ⊆ {w : W | f w ≤ 0} := fun w hw => by
            have := hf w hw
            simp only [map_zero] at this
            exact this.le
          exact closure_minimal hsub (isClosed_le f.continuous continuous_const)
        exact hcl_le v (hcl hv)
      let l : StrongDual ℝ (E n) := f.comp W.orthogonalProjectionOnto
      have hl_le : ∀ y ∈ Q, l y ≤ l x := by
        intro y hy
        have hmem : y - x ∈ W := by rw [← vsub_eq_sub]; exact vsub_mem_vectorSpan ℝ hy hx
        have hTmem : (⟨y - x, hmem⟩ : W) ∈ T := by change x + (y - x) ∈ Q; simpa using hy
        have hsub : l (y - x) = f ⟨y - x, hmem⟩ := by
          change f (W.orthogonalProjectionOnto (y - x)) = _
          rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y - x, hmem⟩]
        have h0 : f ⟨y - x, hmem⟩ ≤ 0 := hf_le _ hTmem
        rw [map_sub] at hsub
        linarith
      obtain ⟨v₀, hv₀⟩ := hTint_ne
      have hl_lt : l (x + (v₀ : E n)) < l x := by
        have h1 : f v₀ < 0 := by simpa using hf v₀ hv₀
        have h2 : l (x + (v₀ : E n)) - l x = f v₀ := by
          rw [← map_sub, add_sub_cancel_left]
          change f (W.orthogonalProjectionOnto (v₀ : E n)) = f v₀
          rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v₀]
        linarith
      set F : Set (E n) := l.toExposed Q
      have hQF : IsExposed ℝ Q F := ContinuousLinearMap.toExposed.isExposed
      have hxF : x ∈ F := ⟨hx, fun y hy => hl_le y hy⟩
      have hFpoly : IsPolytope F := isPolytope_of_isExposed hQ hQF ⟨x, hxF⟩
      have hW_lt : vectorSpan ℝ F < W := by
        refine lt_of_le_of_ne (vectorSpan_mono ℝ hQF.subset) (fun heq => ?_)
        have hv₀F : (v₀ : E n) ∈ vectorSpan ℝ F := by rw [heq]; exact v₀.2
        have hl_zero : ∀ w ∈ vectorSpan ℝ F, l w = 0 := by
          intro w hw
          have hsub : vectorSpan ℝ F ≤ LinearMap.ker l.toLinearMap := by
            rw [vectorSpan_def, Submodule.span_le]
            rintro _ ⟨a, ha, b, hb, rfl⟩
            change l (a - b) = 0
            rw [map_sub]
            have ha1 : l a = l x := le_antisymm (hl_le a ha.1) (ha.2 x hx)
            have hb1 : l b = l x := le_antisymm (hl_le b hb.1) (hb.2 x hx)
            linarith
          exact hsub hw
        have h0 : l (v₀ : E n) = 0 := hl_zero (v₀ : E n) hv₀F
        have h1 : l (x + (v₀ : E n)) = l x := by rw [map_add, h0, add_zero]
        linarith
      have hdimF : Module.finrank ℝ (vectorSpan ℝ F) ≤ d := by
        have hlt : Module.finrank ℝ (vectorSpan ℝ F) < Module.finrank ℝ (vectorSpan ℝ Q) :=
          Submodule.finrank_lt_finrank_of_lt hW_lt
        omega
      obtain ⟨F', hF'ne, hFF', hxF'⟩ := ih hFpoly hdimF x hxF
      exact ⟨F', hF'ne, isExposed_trans_of_polytope hQ hQF hFF' hF'ne, hxF'⟩

private lemma exists_exposed_intrinsicInterior {Q : Set (E n)} (hQ : IsPolytope Q) {x : E n} (hx : x ∈ Q) :
    ∃ F, F.Nonempty ∧ IsExposed ℝ Q F ∧ x ∈ intrinsicInterior ℝ F :=
  exists_exposed_intrinsicInterior_aux (Module.finrank ℝ (vectorSpan ℝ Q)) hQ le_rfl x hx

private lemma exists_unique_boundary_hit {Q : Set (E n)} (hQ : IsPolytope Q)
    {p x : E n} (hp : p ∈ intrinsicInterior ℝ Q) (hx : x ∈ Q) (hne : x ≠ p) :
    ∃! s : ℝ, 1 ≤ s ∧ p + s • (x - p) ∈ Q \ intrinsicInterior ℝ Q := by
  have hQconv : Convex ℝ Q := isPolytope_convex hQ
  have hQcomp : IsCompact Q := isPolytope_isCompact hQ
  have hQclosed : IsClosed Q := hQcomp.isClosed
  have hpQ : p ∈ Q := intrinsicInterior_subset hp
  set Sray : Set ℝ := {s : ℝ | 0 ≤ s ∧ p + s • (x - p) ∈ Q}
  have h1mem : (1 : ℝ) ∈ Sray := ⟨zero_le_one, by simpa using hx⟩
  have hbdd : BddAbove Sray := by
    obtain ⟨R, hR⟩ := hQcomp.isBounded.subset_ball p
    have hdx : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    refine ⟨R / ‖x - p‖, fun s hs => ?_⟩
    have hdist : dist (p + s • (x - p)) p < R := hR hs.2
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at hdist
    exact (le_div_iff₀ hdx).mpr hdist.le
  set s₀ : ℝ := sSup Sray
  have hs₀_ge1 : 1 ≤ s₀ := le_csSup hbdd h1mem
  have hSray_closed : IsClosed Sray :=
    isClosed_Ici.inter (hQclosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
  have hs₀_mem : s₀ ∈ Sray := hSray_closed.csSup_mem ⟨1, h1mem⟩ hbdd
  have hy_notint : p + s₀ • (x - p) ∉ intrinsicInterior ℝ Q := by
    intro hyint
    set y : E n := p + s₀ • (x - p)
    have hyQ : y ∈ Q := hs₀_mem.2
    let T : Set (vectorSpan ℝ Q) := {v : vectorSpan ℝ Q | y + (v : E n) ∈ Q}
    have h0int : (0 : vectorSpan ℝ Q) ∈ interior T :=
      (mem_intrinsicInterior_iff_open_in_vectorSpan hyQ).mp hyint
    let v : vectorSpan ℝ Q := ⟨x - p, by rw [← vsub_eq_sub]; exact vsub_mem_vectorSpan ℝ hx hpQ⟩
    have htend : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 (0 : vectorSpan ℝ Q)) := by
      have : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) :=
        (continuous_id.smul continuous_const).tendsto 0
      simpa using this
    have hev := htend.eventually (mem_interior_iff_mem_nhds.mp h0int)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨r, hr, hball⟩
    set ε : ℝ := r / 2
    have hε : 0 < ε := half_pos hr
    have hmemT : ε • v ∈ T := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε]; simp only [ε]; linarith)
    have hmemQ : p + (s₀ + ε) • (x - p) ∈ Q := by
      have hrew : p + (s₀ + ε) • (x - p) = y + ε • (x - p) := by
        simp only [y, add_smul]; abel
      rw [hrew]; exact hmemT
    have hle : s₀ + ε ≤ s₀ := le_csSup hbdd ⟨by linarith, hmemQ⟩
    linarith
  refine ⟨s₀, ⟨hs₀_ge1, hs₀_mem.2, hy_notint⟩, ?_⟩
  rintro s ⟨hs1, hsQ, hs_notint⟩
  by_contra hsne
  rcases lt_or_gt_of_ne hsne with hlt | hgt
  · have hpos_s₀ : 0 < s₀ := by linarith
    have hcomb : p + s • (x - p) = (1 - s / s₀) • p + (s / s₀) • (p + s₀ • (x - p)) := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hpos_s₀.ne', ← add_assoc, ← add_smul]
      simp
    have ha : 0 < 1 - s / s₀ := sub_pos.mpr ((div_lt_one hpos_s₀).mpr hlt)
    have hb : 0 ≤ s / s₀ := by positivity
    have hint := combo_intrinsicInterior_self_mem hQconv hp hs₀_mem.2 ha hb (by ring)
    rw [← hcomb] at hint
    exact hs_notint hint
  · have hle : s ≤ s₀ := le_csSup hbdd ⟨by linarith, hsQ⟩
    linarith

/-! ### Section 2: Derived (barycentric) subdivision of C and continuous weights -/

private lemma exists_mem_intrinsicInterior_inter_open {Q U : Set (E n)} (hQ : Convex ℝ Q)
    (hU : IsOpen U) (hinter : (Q ∩ U).Nonempty) : (intrinsicInterior ℝ Q ∩ U).Nonempty := by
  rcases hinter with ⟨x, hxQ, hxU⟩
  obtain ⟨q, hqint⟩ := (intrinsicInterior_nonempty hQ).mpr ⟨x, hxQ⟩
  have htend : Tendsto (fun t : ℝ => t • q + (1 - t) • x) (𝓝 0) (𝓝 x) := by
    have : Tendsto (fun t : ℝ => t • q + (1 - t) • x) (𝓝 0) (𝓝 ((0 : ℝ) • q + (1 - 0 : ℝ) • x)) :=
      ((continuous_id.smul continuous_const).add
        ((continuous_const.sub continuous_id).smul continuous_const)).tendsto 0
    simpa using this
  have hev := htend.eventually (hU.mem_nhds hxU)
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨r, hr, hball⟩
  set t : ℝ := min (r / 2) (1 / 2)
  have ht0 : 0 < t := lt_min (half_pos hr) (by norm_num)
  have ht1 : t ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have htr : |t - 0| < r := by
    rw [sub_zero, abs_of_pos ht0]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  refine ⟨t • q + (1 - t) • x, ?_, hball htr⟩
  exact combo_intrinsicInterior_self_mem hQ hqint hxQ ht0 (by linarith) (by ring)

private lemma subdivision_intrinsicInterior_disjoint {P : Set (E n)} {C : Finset (Set (E n))}
    (hC : IsSubdivision P C) {Q R : Set (E n)} (hQ : Q ∈ C) (hR : R ∈ C)
    (hne : (intrinsicInterior ℝ Q ∩ intrinsicInterior ℝ R).Nonempty) : Q = R := by
  rcases hne with ⟨x, hxQ, hxR⟩
  have hxQR : (Q ∩ R).Nonempty := ⟨x, intrinsicInterior_subset hxQ, intrinsicInterior_subset hxR⟩
  rcases hC.2.2.1 Q hQ R hR hxQR with ⟨hExpQ, hExpR, _⟩
  have h1 : Q ∩ R = Q :=
    eq_of_isExposed_inter_intrinsicInterior (isPolytope_convex (hC.1 Q hQ)) hExpQ
      ⟨x, ⟨intrinsicInterior_subset hxQ, intrinsicInterior_subset hxR⟩, hxQ⟩
  have h2 : Q ∩ R = R :=
    eq_of_isExposed_inter_intrinsicInterior (isPolytope_convex (hC.1 R hR)) hExpR
      ⟨x, ⟨intrinsicInterior_subset hxQ, intrinsicInterior_subset hxR⟩, hxR⟩
  exact h1.symm.trans h2

private lemma subdivision_exists_unique_intrinsicInterior {P : Set (E n)} {C : Finset (Set (E n))}
    (hC : IsSubdivision P C) {x : E n} (hx : x ∈ P) :
    ∃! Q ∈ C, x ∈ intrinsicInterior ℝ Q := by
  have hxU : x ∈ ⋃ Q ∈ C, Q := hC.2.1.symm ▸ hx
  simp only [mem_iUnion] at hxU
  rcases hxU with ⟨Q, hQC, hxQ⟩
  obtain ⟨F, hFne, hQF, hxF⟩ := exists_exposed_intrinsicInterior (hC.1 Q hQC) hxQ
  have hFC : F ∈ C := hC.2.2.2 Q hQC F hFne hQF
  refine ⟨F, ⟨hFC, hxF⟩, ?_⟩
  rintro R ⟨hRC, hxR⟩
  exact subdivision_intrinsicInterior_disjoint hC hRC hFC ⟨x, hxR, hxF⟩

private lemma openStar_eq_subset_P {P : Set (E n)} {C : Finset (Set (E n))}
    (hC : IsSubdivision P C) (U : Set (E n)) : openStar C U ⊆ P := by
  intro x hx
  simp only [openStar, mem_iUnion] at hx
  rcases hx with ⟨Q, hQC, _, hxint⟩
  rw [← hC.2.1]
  exact mem_biUnion hQC (intrinsicInterior_subset hxint)

private lemma subset_openStar_of_subdivision {P : Set (E n)} {C : Finset (Set (E n))}
    (hC : IsSubdivision P C) {U : Set (E n)} (hUP : U ⊆ P) : U ⊆ openStar C U := by
  intro x hxU
  obtain ⟨Q, ⟨hQC, hxint⟩, _⟩ := subdivision_exists_unique_intrinsicInterior hC (hUP hxU)
  simp only [openStar, mem_iUnion]
  exact ⟨Q, hQC, ⟨x, intrinsicInterior_subset hxint, hxU⟩, hxint⟩

/-- A strictly increasing chain of cells in `C` is represented as a nonempty finset `c ⊆ C`
totally ordered by `⊆`. -/
private def IsChainC (C : Finset (Set (E n))) (c : Finset (Set (E n))) : Prop :=
  c.Nonempty ∧ c ⊆ C ∧ ∀ Q ∈ c, ∀ R ∈ c, Q ⊆ R ∨ R ⊆ Q

private lemma isChainC_exists_max {C c : Finset (Set (E n))} (hc : IsChainC C c) :
    ∃ M ∈ c, ∀ Q ∈ c, Q ⊆ M := by
  rcases hc with ⟨hne, hsub, htot⟩
  clear hsub
  induction c using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hne)
  | insert A s hAs ih =>
    by_cases hs : s = ∅
    · refine ⟨A, Finset.mem_insert_self A s, fun Q hQ => ?_⟩
      simp only [hs, Finset.mem_insert, Finset.notMem_empty, or_false] at hQ
      rw [hQ]
    · have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
      have htot_s : ∀ Q ∈ s, ∀ R ∈ s, Q ⊆ R ∨ R ⊆ Q :=
        fun Q hQ R hR => htot Q (Finset.mem_insert_of_mem hQ) R (Finset.mem_insert_of_mem hR)
      obtain ⟨M, hMs, hMmax⟩ := ih hs_ne htot_s
      rcases htot A (Finset.mem_insert_self A s) M (Finset.mem_insert_of_mem hMs) with hAM | hMA
      · refine ⟨M, Finset.mem_insert_of_mem hMs, fun Q hQ => ?_⟩
        rcases Finset.mem_insert.mp hQ with rfl | hQs
        · exact hAM
        · exact hMmax Q hQs
      · refine ⟨A, Finset.mem_insert_self A s, fun Q hQ => ?_⟩
        rcases Finset.mem_insert.mp hQ with rfl | hQs
        · exact Subset.rfl
        · exact (hMmax Q hQs).trans hMA

private lemma isExposed_of_subset_in_subdivision {P : Set (E n)} {C : Finset (Set (E n))}
    (hC : IsSubdivision P C) {Q R : Set (E n)} (hQ : Q ∈ C) (hR : R ∈ C) (hQR : Q ⊆ R) :
    IsExposed ℝ R Q := by
  have hne : (Q ∩ R).Nonempty := by
    rw [inter_eq_left.mpr hQR]
    exact isPolytope_nonempty (hC.1 Q hQ)
  have h := (hC.2.2.1 Q hQ R hR hne).2.1
  rwa [inter_eq_left.mpr hQR] at h

private lemma isChainC_affineIndependent {P : Set (E n)} {C : Finset (Set (E n))}
    (hC : IsSubdivision P C) {p : Set (E n) → E n}
    (hp : ∀ Q ∈ C, p Q ∈ intrinsicInterior ℝ Q) :
    ∀ k : ℕ, ∀ c : Finset (Set (E n)), c.card = k → IsChainC C c →
      AffineIndependent ℝ (fun q : c => p q.1) := by
  classical
  intro k
  induction k with
  | zero =>
    intro c hcard hc
    exact False.elim (Finset.card_ne_zero.mpr hc.1 hcard)
  | succ k ih =>
    intro c hcard hc
    obtain ⟨M, hMc, hMmax⟩ := isChainC_exists_max hc
    set c' : Finset (Set (E n)) := c.erase M
    have hMC : M ∈ C := hc.2.1 hMc
    by_cases hc' : c' = ∅
    · have hsing : c = {M} := by
        ext Q
        simp only [Finset.mem_singleton]
        constructor
        · intro hQc
          by_contra hne
          have : Q ∈ c' := Finset.mem_erase.mpr ⟨hne, hQc⟩
          rw [hc'] at this
          exact Finset.notMem_empty Q this
        · rintro rfl; exact hMc
      have : Subsingleton c := by
        refine ⟨fun a b => Subtype.ext ?_⟩
        have ha : a.1 ∈ ({M} : Finset (Set (E n))) := hsing ▸ a.2
        have hb : b.1 ∈ ({M} : Finset (Set (E n))) := hsing ▸ b.2
        rw [Finset.mem_singleton] at ha hb
        exact ha.trans hb.symm
      exact affineIndependent_of_subsingleton ℝ _
    · have hc'ne : c'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hc'
      have hc'chain : IsChainC C c' :=
        ⟨hc'ne, (Finset.erase_subset M c).trans hc.2.1,
          fun Q hQ R hR => hc.2.2 Q (Finset.mem_of_mem_erase hQ) R (Finset.mem_of_mem_erase hR)⟩
      have hc'card : c'.card = k := by
        have hce : c'.card = c.card - 1 := Finset.card_erase_of_mem hMc
        omega
      have hind' := ih c' hc'card hc'chain
      obtain ⟨M', hM'c', hM'max⟩ := isChainC_exists_max hc'chain
      have hM'ne : M' ≠ M := (Finset.mem_erase.mp hM'c').1
      have hM'subM : M' ⊆ M := hMmax M' (Finset.mem_of_mem_erase hM'c')
      have hM'C : M' ∈ C := hc'chain.2.1 hM'c'
      have hExp : IsExposed ℝ M M' := isExposed_of_subset_in_subdivision hC hM'C hMC hM'subM
      obtain ⟨l, val, hle, hM'eq⟩ := isExposed_exists_le_eq hExp (isPolytope_nonempty (hC.1 M' hM'C))
      have hpM_lt : l (p M) < val := by
        have hpM_in : p M ∈ M := intrinsicInterior_subset (hp M hMC)
        have h1 : l (p M) ≤ val := hle (p M) hpM_in
        refine lt_of_le_of_ne h1 (fun heq => hM'ne ?_)
        have hpM_inM' : p M ∈ M' := by rw [hM'eq]; exact ⟨hpM_in, heq⟩
        exact eq_of_isExposed_inter_intrinsicInterior (isPolytope_convex (hC.1 M hMC)) hExp
          ⟨p M, hpM_inM', hp M hMC⟩
      rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (⟨M, hMc⟩ : c)]
      rw [Fintype.linearIndependent_iff]
      intro g hg
      -- Evaluate l on the linear combination to prove g vanishes on c'
      have hsum_in_M' : ∀ q : {q : c // q ≠ ⟨M, hMc⟩}, l (p q.1.1) = val := by
        intro q
        have hqc' : q.1.1 ∈ c' := Finset.mem_erase.mpr ⟨fun h => q.2 (Subtype.ext h), q.1.2⟩
        have hqM' : p q.1.1 ∈ M' := hM'max q.1.1 hqc' (intrinsicInterior_subset (hp q.1.1 (hc.2.1 q.1.2)))
        rw [hM'eq] at hqM'
        exact hqM'.2
      have hsum_g_zero : ∑ q : {q : c // q ≠ ⟨M, hMc⟩}, g q = 0 := by
        have h0 := congrArg l hg
        rw [map_zero, map_sum] at h0
        have h1 : ∑ q : {q : c // q ≠ ⟨M, hMc⟩}, l (g q • (p q.1.1 -ᵥ p M)) =
            (∑ q : {q : c // q ≠ ⟨M, hMc⟩}, g q) * (val - l (p M)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          rw [vsub_eq_sub, map_smul, map_sub, smul_eq_mul, hsum_in_M' q]
        rw [h1] at h0
        have hne0 : val - l (p M) ≠ 0 := by linarith
        exact (mul_eq_zero.mp h0).resolve_right hne0
      -- Now g gives a zero affine combination on c', contradicting hind'
      let e : c' ≃ {q : c // q ≠ ⟨M, hMc⟩} :=
        { toFun := fun q => ⟨⟨q.1, Finset.mem_of_mem_erase q.2⟩,
            fun h => (Finset.mem_erase.mp q.2).1 (congrArg Subtype.val h)⟩
          invFun := fun q => ⟨q.1.1, Finset.mem_erase.mpr ⟨fun h => q.2 (Subtype.ext h), q.1.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hg_sum' : ∑ q : c', g (e q) = 0 := by
        rw [← hsum_g_zero]
        exact Equiv.sum_comp e g
      have hcomb' : Finset.univ.weightedVSub (fun q : c' => p q.1) (fun q : c' => g (e q)) = 0 := by
        rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hg_sum' (p M)]
        rw [Finset.weightedVSubOfPoint_apply]
        have heq : ∑ q : c', g (e q) • (p q.1 -ᵥ p M) =
            ∑ q : {q : c // q ≠ ⟨M, hMc⟩}, g q • (p q.1.1 -ᵥ p M) :=
          Equiv.sum_comp e (fun q => g q • (p q.1.1 -ᵥ p M))
        rw [heq, hg]
      have hall := (affineIndependent_iff_of_fintype ℝ (fun q : c' => p q.1)).mp hind'
        (fun q : c' => g (e q)) hg_sum' hcomb'
      intro q
      simpa using hall (e.symm q)

/-- Existence of a chain `c` whose open simplex contains `x`, proved by induction on `dim Q`. -/
private lemma exists_open_simplex_aux {P : Set (E n)} {C : Finset (Set (E n))}
    (hC : IsSubdivision P C) {p : Set (E n) → E n}
    (hp : ∀ Q ∈ C, p Q ∈ intrinsicInterior ℝ Q) :
    ∀ d : ℕ, ∀ Q ∈ C, Module.finrank ℝ (vectorSpan ℝ Q) ≤ d → ∀ x ∈ Q,
      ∃ (c : Finset (Set (E n))) (w : Set (E n) → ℝ),
        IsChainC C c ∧ (∀ R ∈ c, R ⊆ Q) ∧
        (∀ R ∈ c, 0 < w R) ∧ (∀ R, R ∉ c → w R = 0) ∧
        (∑ R ∈ c, w R = 1) ∧ (∑ R ∈ c, w R • p R = x) := by
  classical
  intro d
  induction d with
  | zero =>
    intro Q hQC hdim x hxQ
    have hsub : Subsingleton (vectorSpan ℝ Q) :=
      Module.finrank_zero_iff.mp (Nat.le_zero.mp hdim)
    have hpQ : p Q ∈ Q := intrinsicInterior_subset (hp Q hQC)
    have hxeq : x = p Q := by
      have hv : x - p Q ∈ vectorSpan ℝ Q := by
        rw [← vsub_eq_sub]; exact vsub_mem_vectorSpan ℝ hxQ hpQ
      have hv0 : (⟨x - p Q, hv⟩ : vectorSpan ℝ Q) = 0 := Subsingleton.elim _ _
      exact sub_eq_zero.mp (congrArg Subtype.val hv0)
    refine ⟨{Q}, fun R => if R = Q then 1 else 0,
      ⟨Finset.singleton_nonempty Q, Finset.singleton_subset_iff.mpr hQC,
        fun R hR R' hR' => by simp at hR hR'; rw [hR, hR']; left; exact Subset.rfl⟩,
      fun R hR => by simp at hR; rw [hR],
      fun R hR => by simp at hR; simp [hR],
      fun R hR => by simp at hR; simp [hR],
      by simp, by simp [hxeq]⟩
  | succ d ih =>
    intro Q hQC hdim x hxQ
    by_cases hxp : x = p Q
    · refine ⟨{Q}, fun R => if R = Q then 1 else 0,
        ⟨Finset.singleton_nonempty Q, Finset.singleton_subset_iff.mpr hQC,
          fun R hR R' hR' => by simp at hR hR'; rw [hR, hR']; left; exact Subset.rfl⟩,
        fun R hR => by simp at hR; rw [hR],
        fun R hR => by simp at hR; simp [hR],
        fun R hR => by simp at hR; simp [hR],
        by simp, by simp [hxp]⟩
    · obtain ⟨s, ⟨hs1, hyQ, hy_notint⟩, _⟩ :=
        exists_unique_boundary_hit (hC.1 Q hQC) (hp Q hQC) hxQ hxp
      set y : E n := p Q + s • (x - p Q)
      obtain ⟨F, hFne, hQF, hyF⟩ := exists_exposed_intrinsicInterior (hC.1 Q hQC) hyQ
      have hFC : F ∈ C := hC.2.2.2 Q hQC F hFne hQF
      have hF_ne_Q : F ≠ Q := fun h => hy_notint (h ▸ hyF)
      have hdimF : Module.finrank ℝ (vectorSpan ℝ F) ≤ d := by
        have hlt_sub : vectorSpan ℝ F < vectorSpan ℝ Q := by
          refine lt_of_le_of_ne (vectorSpan_mono ℝ hQF.subset) (fun heq => hF_ne_Q ?_)
          -- If vectorSpan F = vectorSpan Q, then affineSpan F = affineSpan Q, so F meets relint Q
          obtain ⟨l, c, hle, hFeq⟩ := isExposed_exists_le_eq hQF hFne
          obtain ⟨z₀, hz₀F⟩ := hFne
          have hl_const : ∀ z ∈ Q, l z = c := by
            intro z hzQ
            have hmem : z - z₀ ∈ vectorSpan ℝ F := by
              rw [heq, ← vsub_eq_sub]; exact vsub_mem_vectorSpan ℝ hzQ (hQF.subset hz₀F)
            have hker : vectorSpan ℝ F ≤ LinearMap.ker l.toLinearMap := by
              rw [vectorSpan_def, Submodule.span_le]
              rintro _ ⟨a, ha, b, hb, rfl⟩
              change l (a - b) = 0
              rw [map_sub]
              have ha1 : l a = c := (by rw [hFeq] at ha; exact ha.2)
              have hb1 : l b = c := (by rw [hFeq] at hb; exact hb.2)
              linarith
            have h0 : l (z - z₀) = 0 := hker hmem
            rw [map_sub] at h0
            have hz₀c : l z₀ = c := (by rw [hFeq] at hz₀F; exact hz₀F.2)
            linarith
          ext z
          rw [hFeq]
          exact ⟨fun h => h.1, fun h => ⟨h, hl_const z h⟩⟩
        have hlt := Submodule.finrank_lt_finrank_of_lt hlt_sub
        omega
      obtain ⟨c', w', hc'chain, hc'subF, hw'pos, hw'zero, hw'sum, hw'comb⟩ :=
        ih F hFC hdimF y (intrinsicInterior_subset hyF)
      have hQ_not_c' : Q ∉ c' := fun hQc' => hF_ne_Q (Subset.antisymm hQF.subset (hc'subF Q hQc'))
      by_cases hs_eq1 : s = 1
      · have hxy : x = y := by simp [y, hs_eq1]
        exact ⟨c', w', hc'chain, fun R hR => (hc'subF R hR).trans hQF.subset,
          hw'pos, hw'zero, hw'sum, hxy ▸ hw'comb⟩
      · have hs_gt1 : 1 < s := lt_of_le_of_ne hs1 (Ne.symm hs_eq1)
        set α : ℝ := 1 - 1 / s
        set β : ℝ := 1 / s
        have hαpos : 0 < α := by simp only [α]; have : 1 / s < 1 := (div_lt_one (by linarith)).mpr hs_gt1; linarith
        have hβpos : 0 < β := one_div_pos.mpr (by linarith)
        have hαβ : α + β = 1 := by simp only [α, β]; ring
        have hxcomb : α • p Q + β • y = x := by
          simp only [α, β, y, smul_add, smul_smul]
          have hsne : s ≠ 0 := by linarith
          rw [one_div_mul_cancel hsne, one_smul]
          rw [sub_smul, one_smul, one_div]
          have : (s⁻¹ • p Q - s⁻¹ • p Q) = 0 := sub_self _
          abel
        refine ⟨insert Q c', fun R => if R = Q then α else β * w' R, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · refine ⟨Finset.insert_nonempty Q c',
            Finset.insert_subset hQC hc'chain.2.1, fun R₁ hR₁ R₂ hR₂ => ?_⟩
          rcases Finset.mem_insert.mp hR₁ with rfl | hR₁' <;>
            rcases Finset.mem_insert.mp hR₂ with rfl | hR₂'
          · exact Or.inl Subset.rfl
          · exact Or.inr ((hc'subF R₂ hR₂').trans hQF.subset)
          · exact Or.inl ((hc'subF R₁ hR₁').trans hQF.subset)
          · exact hc'chain.2.2 R₁ hR₁' R₂ hR₂'
        · intro R hR
          rcases Finset.mem_insert.mp hR with rfl | hR'
          · exact Subset.rfl
          · exact (hc'subF R hR').trans hQF.subset
        · intro R hR
          rcases Finset.mem_insert.mp hR with rfl | hR'
          · simpa using hαpos
          · have hne : R ≠ Q := fun h => hQ_not_c' (h ▸ hR')
            simp only [hne, ↓reduceIte]
            exact mul_pos hβpos (hw'pos R hR')
        · intro R hR
          have hne : R ≠ Q := fun h => hR (h ▸ Finset.mem_insert_self Q c')
          have hnc' : R ∉ c' := fun h => hR (Finset.mem_insert_of_mem h)
          simp [hne, hw'zero R hnc']
        · rw [Finset.sum_insert hQ_not_c']
          simp only [↓reduceIte]
          have hsum' : ∑ R ∈ c', (if R = Q then α else β * w' R) = β * ∑ R ∈ c', w' R := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun R hR => ?_)
            have hne : R ≠ Q := fun h => hQ_not_c' (h ▸ hR)
            simp [hne]
          rw [hsum', hw'sum, mul_one, hαβ]
        · rw [Finset.sum_insert hQ_not_c']
          simp only [↓reduceIte]
          have hcomb' : ∑ R ∈ c', (if R = Q then α else β * w' R) • p R = β • y := by
            rw [← hw'comb, Finset.smul_sum]
            refine Finset.sum_congr rfl (fun R hR => ?_)
            have hne : R ≠ Q := fun h => hQ_not_c' (h ▸ hR)
            simp [hne, mul_smul]
          rw [hcomb', hxcomb]

/-- An open-simplex point lies in the relative interior of the maximum cell of its chain. -/
private lemma open_simplex_mem_intrinsicInterior_max {P : Set (E n)} {C : Finset (Set (E n))}
    (hC : IsSubdivision P C) {p : Set (E n) → E n}
    (hp : ∀ Q ∈ C, p Q ∈ intrinsicInterior ℝ Q)
    {c : Finset (Set (E n))} {w : Set (E n) → ℝ} {M : Set (E n)}
    (hc : IsChainC C c) (hMc : M ∈ c) (hMmax : ∀ R ∈ c, R ⊆ M)
    (hwpos : ∀ R ∈ c, 0 < w R) (hwsum : ∑ R ∈ c, w R = 1) :
    ∑ R ∈ c, w R • p R ∈ intrinsicInterior ℝ M := by
  classical
  have hMC : M ∈ C := hc.2.1 hMc
  have hMconv : Convex ℝ M := isPolytope_convex (hC.1 M hMC)
  set c' : Finset (Set (E n)) := c.erase M
  have hsplit_sum : w M + ∑ R ∈ c', w R = 1 := by
    rw [← hwsum]; exact Finset.add_sum_erase c w hMc
  have hsplit_vec : ∑ R ∈ c, w R • p R = w M • p M + ∑ R ∈ c', w R • p R :=
    (Finset.add_sum_erase c (fun R => w R • p R) hMc).symm
  rw [hsplit_vec]
  by_cases hc' : c' = ∅
  · have hwM : w M = 1 := by simp [hc'] at hsplit_sum; exact hsplit_sum
    simp [hc', hwM, hp M hMC]
  · set b : ℝ := ∑ R ∈ c', w R
    have hbpos : 0 < b := Finset.sum_pos (fun R hR => hwpos R (Finset.mem_of_mem_erase hR))
      (Finset.nonempty_iff_ne_empty.mpr hc')
    set y : E n := b⁻¹ • ∑ R ∈ c', w R • p R
    have hyM : y ∈ M := by
      have hrew : y = ∑ R ∈ c', (b⁻¹ * w R) • p R := by
        simp only [y, Finset.smul_sum, mul_smul]
      rw [hrew]
      refine hMconv.sum_mem (fun R hR => mul_nonneg (inv_nonneg.mpr hbpos.le)
        (hwpos R (Finset.mem_of_mem_erase hR)).le) ?_ (fun R hR => ?_)
      · rw [← Finset.mul_sum, inv_mul_cancel₀ hbpos.ne']
      · exact hMmax R (Finset.mem_of_mem_erase hR)
          (intrinsicInterior_subset (hp R (hc.2.1 (Finset.mem_of_mem_erase hR))))
    have hvec : w M • p M + ∑ R ∈ c', w R • p R = w M • p M + b • y := by
      simp only [y, smul_smul, mul_inv_cancel₀ hbpos.ne', one_smul]
    rw [hvec]
    exact combo_intrinsicInterior_self_mem hMconv (hp M hMC) hyM (hwpos M hMc) hbpos.le hsplit_sum

/-- Uniqueness of the open-simplex representation `(c, w)` for any point `x ∈ P`. -/
private lemma unique_open_simplex_aux {P : Set (E n)} {C : Finset (Set (E n))}
    (hC : IsSubdivision P C) {p : Set (E n) → E n}
    (hp : ∀ Q ∈ C, p Q ∈ intrinsicInterior ℝ Q) :
    ∀ d : ℕ, ∀ {c₁ c₂ : Finset (Set (E n))} {w₁ w₂ : Set (E n) → ℝ} {M : Set (E n)},
      IsChainC C c₁ → IsChainC C c₂ →
      M ∈ c₁ → (∀ R ∈ c₁, R ⊆ M) →
      M ∈ c₂ → (∀ R ∈ c₂, R ⊆ M) →
      Module.finrank ℝ (vectorSpan ℝ M) ≤ d →
      (∀ R ∈ c₁, 0 < w₁ R) → (∀ R, R ∉ c₁ → w₁ R = 0) → (∑ R ∈ c₁, w₁ R = 1) →
      (∀ R ∈ c₂, 0 < w₂ R) → (∀ R, R ∉ c₂ → w₂ R = 0) → (∑ R ∈ c₂, w₂ R = 1) →
      (∑ R ∈ c₁, w₁ R • p R = ∑ R ∈ c₂, w₂ R • p R) →
      c₁ = c₂ ∧ w₁ = w₂ := by
  classical
  intro d
  induction d with
  | zero =>
    intro c₁ c₂ w₁ w₂ M hc₁ hc₂ hM₁ hM₁max hM₂ hM₂max hdim
      hw₁pos hw₁zero hw₁sum hw₂pos hw₂zero hw₂sum _
    have hMC : M ∈ C := hc₁.2.1 hM₁
    have hsing : ∀ c, IsChainC C c → M ∈ c → (∀ R ∈ c, R ⊆ M) → c = {M} := by
      intro c hc hMc hMmax
      ext R
      simp only [Finset.mem_singleton]
      constructor
      · intro hRc
        have hRC : R ∈ C := hc.2.1 hRc
        have hsub : R ⊆ M := hMmax R hRc
        have hExp : IsExposed ℝ M R := isExposed_of_subset_in_subdivision hC hRC hMC hsub
        have hsubM : Subsingleton (vectorSpan ℝ M) :=
          Module.finrank_zero_iff.mp (Nat.le_zero.mp hdim)
        obtain ⟨r, hrR⟩ := isPolytope_nonempty (hC.1 R hRC)
        have hrM : r ∈ M := hsub hrR
        have hr_int : r ∈ intrinsicInterior ℝ M := by
          rw [mem_intrinsicInterior_iff_open_in_vectorSpan hrM]
          have : {v : vectorSpan ℝ M | r + (v : E n) ∈ M} = univ := by
            ext v; rw [Subsingleton.elim v 0]; simp [hrM]
          rw [this, interior_univ]; trivial
        exact eq_of_isExposed_inter_intrinsicInterior (isPolytope_convex (hC.1 M hMC)) hExp
          ⟨r, hrR, hr_int⟩
      · rintro rfl; exact hMc
    have hc₁eq : c₁ = {M} := hsing c₁ hc₁ hM₁ hM₁max
    have hc₂eq : c₂ = {M} := hsing c₂ hc₂ hM₂ hM₂max
    refine ⟨hc₁eq.trans hc₂eq.symm, ?_⟩
    ext R
    by_cases hRM : R = M
    · subst hRM
      have h1 : w₁ R = 1 := by rw [hc₁eq, Finset.sum_singleton] at hw₁sum; exact hw₁sum
      have h2 : w₂ R = 1 := by rw [hc₂eq, Finset.sum_singleton] at hw₂sum; exact hw₂sum
      exact h1.trans h2.symm
    · rw [hw₁zero R (by simp [hc₁eq, hRM]), hw₂zero R (by simp [hc₂eq, hRM])]
  | succ d ih =>
    intro c₁ c₂ w₁ w₂ M hc₁ hc₂ hM₁ hM₁max hM₂ hM₂max hdim
      hw₁pos hw₁zero hw₁sum hw₂pos hw₂zero hw₂sum hcomb
    have hMC : M ∈ C := hc₁.2.1 hM₁
    set c₁' := c₁.erase M
    set c₂' := c₂.erase M
    set x := ∑ R ∈ c₁, w₁ R • p R
    have hxM : x ∈ M :=
      intrinsicInterior_subset (open_simplex_mem_intrinsicInterior_max hC hp hc₁ hM₁ hM₁max hw₁pos hw₁sum)
    by_cases hxp : x = p M
    · -- Both c₁' and c₂' must be empty, otherwise p M lies in a proper exposed face of M
      have h_empty : ∀ c (w : Set (E n) → ℝ), IsChainC C c → M ∈ c → (∀ R ∈ c, R ⊆ M) →
          (∀ R ∈ c, 0 < w R) → (∑ R ∈ c, w R = 1) → (∑ R ∈ c, w R • p R = p M) → c.erase M = ∅ := by
        intro c w hc hMc hMmax hwpos hwsum hce
        by_contra hne
        have hc'ne : (c.erase M).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
        have hc'chain : IsChainC C (c.erase M) :=
          ⟨hc'ne, (Finset.erase_subset M c).trans hc.2.1,
            fun A hA B hB => hc.2.2 A (Finset.mem_of_mem_erase hA) B (Finset.mem_of_mem_erase hB)⟩
        obtain ⟨M', hM'c', hM'max⟩ := isChainC_exists_max hc'chain
        have hM'ne : M' ≠ M := (Finset.mem_erase.mp hM'c').1
        have hM'C : M' ∈ C := hc'chain.2.1 hM'c'
        have hExp : IsExposed ℝ M M' :=
          isExposed_of_subset_in_subdivision hC hM'C hMC (hMmax M' (Finset.mem_of_mem_erase hM'c'))
        set b : ℝ := ∑ R ∈ c.erase M, w R
        have hbpos : 0 < b := Finset.sum_pos (fun R hR => hwpos R (Finset.mem_of_mem_erase hR)) hc'ne
        have hsum_split : w M + b = 1 := Finset.add_sum_erase c w hMc |>.trans hwsum
        have hvec_split : w M • p M + ∑ R ∈ c.erase M, w R • p R = p M := by
          rw [Finset.add_sum_erase c (fun R => w R • p R) hMc]; exact hce
        have hpM_eq : p M = b⁻¹ • ∑ R ∈ c.erase M, w R • p R := by
          have h1 : ∑ R ∈ c.erase M, w R • p R = b • p M := by
            have : b = 1 - w M := by linarith
            rw [this, sub_smul, one_smul]
            have := eq_sub_of_add_eq' hvec_split
            exact this
          rw [h1, smul_smul, inv_mul_cancel₀ hbpos.ne', one_smul]
        have hpM_in_M' : p M ∈ M' := by
          rw [hpM_eq]
          have hrew : b⁻¹ • ∑ R ∈ c.erase M, w R • p R = ∑ R ∈ c.erase M, (b⁻¹ * w R) • p R := by
            simp only [Finset.smul_sum, mul_smul]
          rw [hrew]
          refine (isPolytope_convex (hC.1 M' hM'C)).sum_mem
            (fun R hR => mul_nonneg (inv_nonneg.mpr hbpos.le) (hwpos R (Finset.mem_of_mem_erase hR)).le)
            (by rw [← Finset.mul_sum, inv_mul_cancel₀ hbpos.ne'])
            (fun R hR => hM'max R hR (intrinsicInterior_subset (hp R (hc'chain.2.1 hR))))
        exact hM'ne (eq_of_isExposed_inter_intrinsicInterior (isPolytope_convex (hC.1 M hMC)) hExp
          ⟨p M, hpM_in_M', hp M hMC⟩)
      have h1e : c₁' = ∅ := h_empty c₁ w₁ hc₁ hM₁ hM₁max hw₁pos hw₁sum hxp
      have h2e : c₂' = ∅ := h_empty c₂ w₂ hc₂ hM₂ hM₂max hw₂pos hw₂sum (hcomb.symm.trans hxp)
      have hc₁eq : c₁ = {M} := by
        ext R; simp only [Finset.mem_singleton]
        exact ⟨fun hR => by by_contra hne; exact Finset.notMem_empty R (h1e ▸ Finset.mem_erase.mpr ⟨hne, hR⟩),
          fun h => h ▸ hM₁⟩
      have hc₂eq : c₂ = {M} := by
        ext R; simp only [Finset.mem_singleton]
        exact ⟨fun hR => by by_contra hne; exact Finset.notMem_empty R (h2e ▸ Finset.mem_erase.mpr ⟨hne, hR⟩),
          fun h => h ▸ hM₂⟩
      refine ⟨hc₁eq.trans hc₂eq.symm, ?_⟩
      ext R
      by_cases hRM : R = M
      · subst hRM
        have h1 : w₁ R = 1 := by rw [hc₁eq, Finset.sum_singleton] at hw₁sum; exact hw₁sum
        have h2 : w₂ R = 1 := by rw [hc₂eq, Finset.sum_singleton] at hw₂sum; exact hw₂sum
        exact h1.trans h2.symm
      · rw [hw₁zero R (by simp [hc₁eq, hRM]), hw₂zero R (by simp [hc₂eq, hRM])]
    · -- x ≠ p M, so both c₁' and c₂' are nonempty and give boundary hits along the same ray
      have hc₁'ne : c₁'.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hc₁eq : c₁ = {M} := by
          ext R; simp only [Finset.mem_singleton]
          exact ⟨fun hR => by by_contra hne; exact Finset.notMem_empty R (hemp ▸ Finset.mem_erase.mpr ⟨hne, hR⟩),
            fun h => h ▸ hM₁⟩
        have hw1M : w₁ M = 1 := by rw [hc₁eq, Finset.sum_singleton] at hw₁sum; exact hw₁sum
        exact hxp (by simp [x, hc₁eq, hw1M])
      have hc₂'ne : c₂'.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hc₂eq : c₂ = {M} := by
          ext R; simp only [Finset.mem_singleton]
          exact ⟨fun hR => by by_contra hne; exact Finset.notMem_empty R (hemp ▸ Finset.mem_erase.mpr ⟨hne, hR⟩),
            fun h => h ▸ hM₂⟩
        have hw2M : w₂ M = 1 := by rw [hc₂eq, Finset.sum_singleton] at hw₂sum; exact hw₂sum
        exact hxp (by rw [show x = ∑ R ∈ c₂, w₂ R • p R from hcomb]; simp [hc₂eq, hw2M])
      have hc₁'chain : IsChainC C c₁' :=
        ⟨hc₁'ne, (Finset.erase_subset M c₁).trans hc₁.2.1,
          fun A hA B hB => hc₁.2.2 A (Finset.mem_of_mem_erase hA) B (Finset.mem_of_mem_erase hB)⟩
      have hc₂'chain : IsChainC C c₂' :=
        ⟨hc₂'ne, (Finset.erase_subset M c₂).trans hc₂.2.1,
          fun A hA B hB => hc₂.2.2 A (Finset.mem_of_mem_erase hA) B (Finset.mem_of_mem_erase hB)⟩
      obtain ⟨M₁', hM₁'c', hM₁'max⟩ := isChainC_exists_max hc₁'chain
      obtain ⟨M₂', hM₂'c', hM₂'max⟩ := isChainC_exists_max hc₂'chain
      set b₁ : ℝ := ∑ R ∈ c₁', w₁ R
      set b₂ : ℝ := ∑ R ∈ c₂', w₂ R
      have hb₁pos : 0 < b₁ := Finset.sum_pos (fun R hR => hw₁pos R (Finset.mem_of_mem_erase hR)) hc₁'ne
      have hb₂pos : 0 < b₂ := Finset.sum_pos (fun R hR => hw₂pos R (Finset.mem_of_mem_erase hR)) hc₂'ne
      have hb₁_sum : w₁ M + b₁ = 1 := (Finset.add_sum_erase c₁ w₁ hM₁).trans hw₁sum
      have hb₂_sum : w₂ M + b₂ = 1 := (Finset.add_sum_erase c₂ w₂ hM₂).trans hw₂sum
      have hb₁_lt1 : b₁ < 1 := by linarith [hw₁pos M hM₁]
      have hb₂_lt1 : b₂ < 1 := by linarith [hw₂pos M hM₂]
      set v₁ : Set (E n) → ℝ := fun R => if R ∈ c₁' then b₁⁻¹ * w₁ R else 0
      set v₂ : Set (E n) → ℝ := fun R => if R ∈ c₂' then b₂⁻¹ * w₂ R else 0
      have hv₁pos : ∀ R ∈ c₁', 0 < v₁ R := fun R hR => by
        simp only [v₁, hR, ↓reduceIte]
        exact mul_pos (inv_pos.mpr hb₁pos) (hw₁pos R (Finset.mem_of_mem_erase hR))
      have hv₂pos : ∀ R ∈ c₂', 0 < v₂ R := fun R hR => by
        simp only [v₂, hR, ↓reduceIte]
        exact mul_pos (inv_pos.mpr hb₂pos) (hw₂pos R (Finset.mem_of_mem_erase hR))
      have hv₁sum : ∑ R ∈ c₁', v₁ R = 1 := by
        have : ∑ R ∈ c₁', v₁ R = b₁⁻¹ * ∑ R ∈ c₁', w₁ R := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun R hR => by simp [v₁, hR])
        rw [this, inv_mul_cancel₀ hb₁pos.ne']
      have hv₂sum : ∑ R ∈ c₂', v₂ R = 1 := by
        have : ∑ R ∈ c₂', v₂ R = b₂⁻¹ * ∑ R ∈ c₂', w₂ R := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun R hR => by simp [v₂, hR])
        rw [this, inv_mul_cancel₀ hb₂pos.ne']
      set y₁ : E n := ∑ R ∈ c₁', v₁ R • p R
      set y₂ : E n := ∑ R ∈ c₂', v₂ R • p R
      have hy₁_int : y₁ ∈ intrinsicInterior ℝ M₁' :=
        open_simplex_mem_intrinsicInterior_max hC hp hc₁'chain hM₁'c' hM₁'max hv₁pos hv₁sum
      have hy₂_int : y₂ ∈ intrinsicInterior ℝ M₂' :=
        open_simplex_mem_intrinsicInterior_max hC hp hc₂'chain hM₂'c' hM₂'max hv₂pos hv₂sum
      have hy₁_ray : y₁ = p M + b₁⁻¹ • (x - p M) := by
        have h1 : x = w₁ M • p M + b₁ • y₁ := by
          simp only [x, y₁, Finset.smul_sum]
          rw [← Finset.add_sum_erase c₁ (fun R => w₁ R • p R) hM₁]
          congr 1
          refine Finset.sum_congr rfl (fun R hR => ?_)
          simp only [v₁, hR, ↓reduceIte, smul_smul, mul_inv_cancel_left₀ hb₁pos.ne']
        have h2 : x - p M = b₁ • (y₁ - p M) := by
          rw [h1, smul_sub]
          have : w₁ M = 1 - b₁ := by linarith
          rw [this, sub_smul, one_smul]; abel
        rw [h2, smul_smul, inv_mul_cancel₀ hb₁pos.ne', one_smul]; abel
      have hy₂_ray : y₂ = p M + b₂⁻¹ • (x - p M) := by
        have h1 : x = w₂ M • p M + b₂ • y₂ := by
          rw [show x = ∑ R ∈ c₂, w₂ R • p R from hcomb]
          simp only [y₂, Finset.smul_sum]
          rw [← Finset.add_sum_erase c₂ (fun R => w₂ R • p R) hM₂]
          congr 1
          refine Finset.sum_congr rfl (fun R hR => ?_)
          simp only [v₂, hR, ↓reduceIte, smul_smul, mul_inv_cancel_left₀ hb₂pos.ne']
        have h2 : x - p M = b₂ • (y₂ - p M) := by
          rw [h1, smul_sub]
          have : w₂ M = 1 - b₂ := by linarith
          rw [this, sub_smul, one_smul]; abel
        rw [h2, smul_smul, inv_mul_cancel₀ hb₂pos.ne', one_smul]; abel
      have hy₁_bdry : y₁ ∈ M \ intrinsicInterior ℝ M := by
        have hM₁'C : M₁' ∈ C := hc₁'chain.2.1 hM₁'c'
        have hsub : M₁' ⊆ M := hM₁max M₁' (Finset.mem_of_mem_erase hM₁'c')
        refine ⟨hsub (intrinsicInterior_subset hy₁_int), fun hint => ?_⟩
        exact (Finset.mem_erase.mp hM₁'c').1
          (eq_of_isExposed_inter_intrinsicInterior (isPolytope_convex (hC.1 M hMC))
            (isExposed_of_subset_in_subdivision hC hM₁'C hMC hsub)
            ⟨y₁, intrinsicInterior_subset hy₁_int, hint⟩)
      have hy₂_bdry : y₂ ∈ M \ intrinsicInterior ℝ M := by
        have hM₂'C : M₂' ∈ C := hc₂'chain.2.1 hM₂'c'
        have hsub : M₂' ⊆ M := hM₂max M₂' (Finset.mem_of_mem_erase hM₂'c')
        refine ⟨hsub (intrinsicInterior_subset hy₂_int), fun hint => ?_⟩
        exact (Finset.mem_erase.mp hM₂'c').1
          (eq_of_isExposed_inter_intrinsicInterior (isPolytope_convex (hC.1 M hMC))
            (isExposed_of_subset_in_subdivision hC hM₂'C hMC hsub)
            ⟨y₂, intrinsicInterior_subset hy₂_int, hint⟩)
      obtain ⟨s₀, _, hs_uniq⟩ := exists_unique_boundary_hit (hC.1 M hMC) (hp M hMC) hxM hxp
      have hb₁_eq_s : b₁⁻¹ = s₀ := hs_uniq b₁⁻¹
        ⟨(one_le_inv₀ hb₁pos).mpr hb₁_lt1.le, hy₁_ray ▸ hy₁_bdry⟩
      have hb₂_eq_s : b₂⁻¹ = s₀ := hs_uniq b₂⁻¹
        ⟨(one_le_inv₀ hb₂pos).mpr hb₂_lt1.le, hy₂_ray ▸ hy₂_bdry⟩
      have hb_eq : b₁ = b₂ := inv_injective (hb₁_eq_s.trans hb₂_eq_s.symm)
      have hy_eq : y₁ = y₂ := by rw [hy₁_ray, hy₂_ray, hb_eq]
      have hM'_eq : M₁' = M₂' :=
        subdivision_intrinsicInterior_disjoint hC (hc₁'chain.2.1 hM₁'c') (hc₂'chain.2.1 hM₂'c')
          ⟨y₁, hy₁_int, hy_eq ▸ hy₂_int⟩
      subst hM'_eq
      have hM₁'C : M₁' ∈ C := hc₁'chain.2.1 hM₁'c'
      have hM₁'sub : M₁' ⊆ M := hM₁max M₁' (Finset.mem_of_mem_erase hM₁'c')
      have hM₁'ne : M₁' ≠ M := (Finset.mem_erase.mp hM₁'c').1
      have hdimM' : Module.finrank ℝ (vectorSpan ℝ M₁') ≤ d := by
        have hExp := isExposed_of_subset_in_subdivision hC hM₁'C hMC hM₁'sub
        have hlt_sub : vectorSpan ℝ M₁' < vectorSpan ℝ M := by
          refine lt_of_le_of_ne (vectorSpan_mono ℝ hM₁'sub) (fun heq => hM₁'ne ?_)
          obtain ⟨l, c, _, hFeq⟩ := isExposed_exists_le_eq hExp (isPolytope_nonempty (hC.1 M₁' hM₁'C))
          obtain ⟨z₀, hz₀⟩ := isPolytope_nonempty (hC.1 M₁' hM₁'C)
          have hker : vectorSpan ℝ M₁' ≤ LinearMap.ker l.toLinearMap := by
            rw [vectorSpan_def, Submodule.span_le]
            rintro _ ⟨a, ha, b, hb, rfl⟩
            change l (a - b) = 0; rw [map_sub]
            have ha1 : l a = c := (by rw [hFeq] at ha; exact ha.2)
            have hb1 : l b = c := (by rw [hFeq] at hb; exact hb.2)
            linarith
          ext z
          rw [hFeq]
          refine ⟨fun h => h.1, fun hzM => ⟨hzM, ?_⟩⟩
          have hmem : z - z₀ ∈ vectorSpan ℝ M₁' := by
            rw [heq, ← vsub_eq_sub]; exact vsub_mem_vectorSpan ℝ hzM (hM₁'sub hz₀)
          have h0 : l (z - z₀) = 0 := hker hmem
          rw [map_sub] at h0
          have hz₀c : l z₀ = c := (by rw [hFeq] at hz₀; exact hz₀.2)
          linarith
        have hlt := Submodule.finrank_lt_finrank_of_lt hlt_sub
        omega
      obtain ⟨hc'eq, hv_eq⟩ := ih hc₁'chain hc₂'chain hM₁'c' hM₁'max hM₂'c' hM₂'max hdimM'
        hv₁pos (fun R hR => by simp [v₁, hR]) hv₁sum
        hv₂pos (fun R hR => by simp [v₂, hR]) hv₂sum hy_eq
      have hc_eq : c₁ = c₂ := by
        change c₁.erase M = c₂.erase M at hc'eq
        rw [← Finset.insert_erase hM₁, ← Finset.insert_erase hM₂, hc'eq]
      refine ⟨hc_eq, ?_⟩
      ext R
      by_cases hRM : R = M
      · subst hRM; linarith
      · by_cases hRc' : R ∈ c₁'
        · have hveqR := congrFun hv_eq R
          have hRc₂' : R ∈ c₂' := hc'eq ▸ hRc'
          simp only [v₁, v₂, hRc', hRc₂', ↓reduceIte] at hveqR
          rw [hb_eq] at hveqR
          exact mul_left_cancel₀ (inv_ne_zero hb₂pos.ne') hveqR
        · have hnc₁ : R ∉ c₁ := fun h => hRc' (Finset.mem_erase.mpr ⟨hRM, h⟩)
          have hnc₂ : R ∉ c₂ := hc_eq ▸ hnc₁
          rw [hw₁zero R hnc₁, hw₂zero R hnc₂]

private lemma exists_unique_open_simplex {P : Set (E n)} {C : Finset (Set (E n))}
    (hC : IsSubdivision P C) {p : Set (E n) → E n}
    (hp : ∀ Q ∈ C, p Q ∈ intrinsicInterior ℝ Q) {x : E n} (hx : x ∈ P) :
    ∃! cw : Finset (Set (E n)) × (Set (E n) → ℝ),
      IsChainC C cw.1 ∧
      (∀ R ∈ cw.1, 0 < cw.2 R) ∧ (∀ R, R ∉ cw.1 → cw.2 R = 0) ∧
      (∑ R ∈ cw.1, cw.2 R = 1) ∧ (∑ R ∈ cw.1, cw.2 R • p R = x) := by
  have hxU : x ∈ ⋃ Q ∈ C, Q := hC.2.1.symm ▸ hx
  simp only [mem_iUnion] at hxU
  rcases hxU with ⟨Q, hQC, hxQ⟩
  obtain ⟨c, w, hc, _, hwpos, hwzero, hwsum, hwcomb⟩ :=
    exists_open_simplex_aux hC hp (Module.finrank ℝ (vectorSpan ℝ Q)) Q hQC le_rfl x hxQ
  refine ⟨(c, w), ⟨hc, hwpos, hwzero, hwsum, hwcomb⟩, ?_⟩
  rintro ⟨c₂, w₂⟩ ⟨hc₂, hw₂pos, hw₂zero, hw₂sum, hw₂comb⟩
  obtain ⟨M₁, hM₁, hM₁max⟩ := isChainC_exists_max hc
  obtain ⟨M₂, hM₂, hM₂max⟩ := isChainC_exists_max hc₂
  have hxM₁ := open_simplex_mem_intrinsicInterior_max hC hp hc hM₁ hM₁max hwpos hwsum
  have hxM₂ := open_simplex_mem_intrinsicInterior_max hC hp hc₂ hM₂ hM₂max hw₂pos hw₂sum
  rw [hwcomb] at hxM₁
  rw [hw₂comb] at hxM₂
  have hMeq : M₁ = M₂ :=
    subdivision_intrinsicInterior_disjoint hC (hc.2.1 hM₁) (hc₂.2.1 hM₂) ⟨x, hxM₁, hxM₂⟩
  subst hMeq
  obtain ⟨hceq, hweq⟩ := unique_open_simplex_aux hC hp (Module.finrank ℝ (vectorSpan ℝ M₁))
    hc₂ hc hM₂ hM₂max hM₁ hM₁max le_rfl
    hw₂pos hw₂zero hw₂sum hwpos hwzero hwsum (hw₂comb.trans hwcomb.symm)
  exact Prod.ext hceq hweq

-- Global barycentric weight function on `P` for the derived subdivision.
open scoped Classical in
private noncomputable def baryW {P : Set (E n)} {C : Finset (Set (E n))}
    (hC : IsSubdivision P C) {p : Set (E n) → E n}
    (hp : ∀ Q ∈ C, p Q ∈ intrinsicInterior ℝ Q) (x : E n) : Set (E n) → ℝ :=
  if hx : x ∈ P then (exists_unique_open_simplex hC hp hx).choose.2 else fun _ => 0

open scoped Classical in
private noncomputable def baryChain {P : Set (E n)} {C : Finset (Set (E n))}
    (hC : IsSubdivision P C) {p : Set (E n) → E n}
    (hp : ∀ Q ∈ C, p Q ∈ intrinsicInterior ℝ Q) (x : E n) : Finset (Set (E n)) :=
  if hx : x ∈ P then (exists_unique_open_simplex hC hp hx).choose.1 else ∅

private lemma bary_spec {P : Set (E n)} {C : Finset (Set (E n))}
    (hC : IsSubdivision P C) {p : Set (E n) → E n}
    (hp : ∀ Q ∈ C, p Q ∈ intrinsicInterior ℝ Q) {x : E n} (hx : x ∈ P) :
    IsChainC C (baryChain hC hp x) ∧
    (∀ R ∈ baryChain hC hp x, 0 < baryW hC hp x R) ∧
    (∀ R, R ∉ baryChain hC hp x → baryW hC hp x R = 0) ∧
    (∑ R ∈ baryChain hC hp x, baryW hC hp x R = 1) ∧
    (∑ R ∈ baryChain hC hp x, baryW hC hp x R • p R = x) := by
  dsimp only [baryChain, baryW]
  rw [dif_pos hx, dif_pos hx]
  exact (exists_unique_open_simplex hC hp hx).choose_spec.1

private lemma baryW_unique {P : Set (E n)} {C : Finset (Set (E n))}
    (hC : IsSubdivision P C) {p : Set (E n) → E n}
    (hp : ∀ Q ∈ C, p Q ∈ intrinsicInterior ℝ Q)
    {c : Finset (Set (E n))} {w : Set (E n) → ℝ}
    (hc : IsChainC C c) (hw0 : ∀ R ∈ c, 0 ≤ w R) (hwzero : ∀ R, R ∉ c → w R = 0)
    (hwsum : ∑ R ∈ c, w R = 1) :
    let x := ∑ R ∈ c, w R • p R
    x ∈ P ∧ baryW hC hp x = w ∧ baryChain hC hp x = c.filter (fun R => 0 < w R) := by
  classical
  intro x
  set c₀ : Finset (Set (E n)) := c.filter (fun R => 0 < w R)
  have hc₀_sub : c₀ ⊆ c := Finset.filter_subset _ c
  have hsum_c₀ : ∑ R ∈ c₀, w R = 1 := by
    rw [← hwsum]
    exact Finset.sum_subset hc₀_sub (fun R hR hnc₀ => by
      have hle : ¬ (0 < w R) := fun h => hnc₀ (Finset.mem_filter.mpr ⟨hR, h⟩)
      exact le_antisymm (not_lt.mp hle) (hw0 R hR))
  have hc₀_ne : c₀.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_c₀
    norm_num at hsum_c₀
  have hcomb_c₀ : ∑ R ∈ c₀, w R • p R = x := by
    simp only [x]
    exact Finset.sum_subset hc₀_sub (fun R hR hnc₀ => by
      have hle : ¬ (0 < w R) := fun h => hnc₀ (Finset.mem_filter.mpr ⟨hR, h⟩)
      have h0 : w R = 0 := le_antisymm (not_lt.mp hle) (hw0 R hR)
      simp [h0])
  have hc₀_chain : IsChainC C c₀ :=
    ⟨hc₀_ne, hc₀_sub.trans hc.2.1, fun A hA B hB => hc.2.2 A (hc₀_sub hA) B (hc₀_sub hB)⟩
  obtain ⟨M, hMc₀, hMmax⟩ := isChainC_exists_max hc₀_chain
  have hxM := open_simplex_mem_intrinsicInterior_max hC hp hc₀_chain hMc₀ hMmax
    (fun R hR => (Finset.mem_filter.mp hR).2) hsum_c₀
  have hxP : x ∈ P := by
    rw [← hC.2.1]
    exact mem_biUnion (hc₀_chain.2.1 hMc₀) (intrinsicInterior_subset (hcomb_c₀ ▸ hxM))
  have hzero_c₀ : ∀ R, R ∉ c₀ → w R = 0 := by
    intro R hnc₀
    by_cases hRc : R ∈ c
    · have hle : ¬ (0 < w R) := fun h => hnc₀ (Finset.mem_filter.mpr ⟨hRc, h⟩)
      exact le_antisymm (not_lt.mp hle) (hw0 R hRc)
    · exact hwzero R hRc
  have huniq := (exists_unique_open_simplex hC hp hxP).choose_spec.2 (c₀, w)
    ⟨hc₀_chain, fun R hR => (Finset.mem_filter.mp hR).2, hzero_c₀, hsum_c₀, hcomb_c₀⟩
  dsimp only [baryW, baryChain]
  rw [dif_pos hxP, dif_pos hxP]
  exact ⟨hxP, (congrArg Prod.snd huniq).symm, (congrArg Prod.fst huniq).symm⟩

private lemma continuousOn_of_finite_closed_cover {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {ι : Type*} [Finite ι] {S : ι → Set α} {f : α → β}
    (hclosed : ∀ i, IsClosed (S i)) (hcont : ∀ i, ContinuousOn f (S i)) :
    ContinuousOn f (⋃ i, S i) := by
  rw [continuousOn_iff_isClosed]
  intro K hK
  have hpiece : ∀ i, ∃ T : Set α, IsClosed T ∧ f ⁻¹' K ∩ S i = T ∩ S i := fun i =>
    (continuousOn_iff_isClosed.mp (hcont i)) K hK
  choose T hTclosed hTeq using hpiece
  refine ⟨⋃ i, T i ∩ S i, isClosed_iUnion_of_finite (fun i => (hTclosed i).inter (hclosed i)), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iUnion]
  constructor
  · rintro ⟨hxK, i, hxSi⟩
    have hx : x ∈ T i ∩ S i := by rw [← hTeq i]; exact ⟨hxK, hxSi⟩
    exact ⟨⟨i, hx⟩, i, hxSi⟩
  · rintro ⟨⟨i, hxTi, hxSi⟩, _⟩
    have hx : x ∈ f ⁻¹' K ∩ S i := by rw [hTeq i]; exact ⟨hxTi, hxSi⟩
    exact ⟨hx.1, i, hxSi⟩

private lemma continuousOn_baryW {P : Set (E n)} {C : Finset (Set (E n))}
    (hC : IsSubdivision P C) {p : Set (E n) → E n}
    (hp : ∀ Q ∈ C, p Q ∈ intrinsicInterior ℝ Q) (Q : Set (E n)) :
    ContinuousOn (fun x => baryW hC hp x Q) P := by
  classical
  let Chains := {c : Finset (Set (E n)) // IsChainC C c}
  have : Finite Chains :=
    Finite.of_injective (fun c : Chains => (⟨c.1, Finset.mem_powerset.mpr c.2.2.1⟩ : C.powerset))
      (fun a b h => Subtype.ext (congrArg (fun s : C.powerset => s.1) h))
  let σ : Chains → Set (E n) := fun c => convexHull ℝ ((c.1.image p : Finset (E n)) : Set (E n))
  have hP_eq : P = ⋃ c : Chains, σ c := by
    apply Subset.antisymm
    · intro x hxP
      obtain ⟨hc, hwpos, _, hwsum, hwcomb⟩ := bary_spec hC hp hxP
      refine mem_iUnion.mpr ⟨⟨baryChain hC hp x, hc⟩, ?_⟩
      suffices ∑ R ∈ baryChain hC hp x, baryW hC hp x R • p R ∈
          convexHull ℝ ((baryChain hC hp x |>.image p : Finset (E n)) : Set (E n)) by
        rwa [hwcomb] at this
      refine (convex_convexHull ℝ _).sum_mem (fun R hR => (hwpos R hR).le) hwsum (fun R hR => ?_)
      exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem p hR))
    · refine iUnion_subset (fun c x hx => ?_)
      obtain ⟨M, hMc, hMmax⟩ := isChainC_exists_max c.2
      have hxM : x ∈ M := by
        refine convexHull_min (fun y hy => ?_) (isPolytope_convex (hC.1 M (c.2.2.1 hMc))) hx
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨R, hRc, rfl⟩
        exact hMmax R hRc (intrinsicInterior_subset (hp R (c.2.2.1 hRc)))
      rw [← hC.2.1]
      exact mem_biUnion (c.2.2.1 hMc) hxM
  suffices ContinuousOn (fun x => baryW hC hp x Q) (⋃ c : Chains, σ c) by
    exact hP_eq.symm ▸ this
  refine continuousOn_of_finite_closed_cover
    (fun c => (c.1.image p).finite_toSet.isCompact_convexHull ℝ |>.isClosed) (fun c => ?_)
  -- On each simplex σ c, baryW · Q is a continuous affine functional of x
  have hind := isChainC_affineIndependent hC hp c.1.card c.1 rfl c.2
  obtain ⟨q₀, hq₀⟩ := c.2.1
  set c' : Finset (Set (E n)) := c.1.erase q₀
  let L : (c' → ℝ) →ₗ[ℝ] E n :=
    { toFun := fun v => ∑ q : c', v q • (p q.1 - p q₀)
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [Finset.smul_sum, mul_smul] }
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let w : c.1 → ℝ := fun q => if h : q.1 = q₀ then -(∑ r : c', v r) else v ⟨q.1, Finset.mem_erase.mpr ⟨h, q.2⟩⟩
    have hwsum : ∑ q : c.1, w q = 0 := by
      have h1 := Finset.add_sum_erase (s := (Finset.univ : Finset c.1)) w (Finset.mem_univ ⟨q₀, hq₀⟩)
      rw [← h1]
      have hw0 : w ⟨q₀, hq₀⟩ = -(∑ r : c', v r) := by simp [w]
      have hrest : ∑ q ∈ (Finset.univ : Finset c.1).erase ⟨q₀, hq₀⟩, w q = ∑ r : c', v r := by
        refine Finset.sum_bij (fun q hq => ⟨q.1, Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp hq).1 (Subtype.ext h), q.2⟩⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro a _ b _ hab
          exact Subtype.ext (congrArg (fun r : c' => r.1) hab)
        · intro r _
          refine ⟨⟨r.1, Finset.mem_of_mem_erase r.2⟩,
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp r.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩,
            rfl⟩
        · intro q hq
          have hne : q.1 ≠ q₀ := fun h => (Finset.mem_erase.mp hq).1 (Subtype.ext h)
          simp [w, hne]
      rw [hw0, hrest, neg_add_cancel]
    have hcomb : Finset.univ.weightedVSub (fun q : c.1 => p q.1) w = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hwsum (p q₀)]
      rw [Finset.weightedVSubOfPoint_apply]
      have h1 := Finset.add_sum_erase (s := (Finset.univ : Finset c.1))
        (fun q => w q • (p q.1 -ᵥ p q₀)) (Finset.mem_univ ⟨q₀, hq₀⟩)
      rw [← h1]
      simp only [vsub_self, smul_zero, zero_add]
      have hrest : ∑ q ∈ (Finset.univ : Finset c.1).erase ⟨q₀, hq₀⟩, w q • (p q.1 -ᵥ p q₀) = L v := by
        change _ = ∑ r : c', v r • (p r.1 - p q₀)
        refine Finset.sum_bij (fun q hq => ⟨q.1, Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp hq).1 (Subtype.ext h), q.2⟩⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ hab => Subtype.ext (congrArg (fun r : c' => r.1) hab))
          (fun r _ => ⟨⟨r.1, Finset.mem_of_mem_erase r.2⟩,
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp r.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩,
            rfl⟩)
          (fun q hq => by
            have hne : q.1 ≠ q₀ := fun h => (Finset.mem_erase.mp hq).1 (Subtype.ext h)
            simp [w, hne, vsub_eq_sub])
      rw [hrest, hv]
    have hall := (affineIndependent_iff_of_fintype ℝ (fun q : c.1 => p q.1)).mp hind w hwsum hcomb
    ext r
    have hr := hall ⟨r.1, Finset.mem_of_mem_erase r.2⟩
    have hne : r.1 ≠ q₀ := (Finset.mem_erase.mp r.2).1
    simpa [w, hne] using hr
  obtain ⟨M, hML⟩ := LinearMap.exists_leftInverse_of_injective L (LinearMap.ker_eq_bot.mpr hLinj)
  have hMcont : Continuous M := LinearMap.continuous_of_finiteDimensional M
  -- Express baryW · Q explicitly via M on σ c
  have hcoords : ∀ x ∈ σ c,
      (∀ r : c', baryW hC hp x r.1 = M (x - p q₀) r) ∧
      baryW hC hp x q₀ = 1 - ∑ r : c', M (x - p q₀) r ∧
      (∀ R, R ∉ c.1 → baryW hC hp x R = 0) := by
    intro x hx
    change x ∈ convexHull ℝ ((c.1.image p : Finset (E n)) : Set (E n)) at hx
    rw [Finset.convexHull_eq] at hx
    rcases hx with ⟨u, hu0, hu1, hux⟩
    -- Pull back weights u from c.1.image p to c.1 (p is injective on c.1 by affine independence)
    have hpinj : Set.InjOn p (c.1 : Set (Set (E n))) := by
      intro a ha b hb hab
      have := hind.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab
      exact congrArg Subtype.val this
    let w : Set (E n) → ℝ := fun R => if R ∈ c.1 then u (p R) else 0
    have hw0 : ∀ R ∈ c.1, 0 ≤ w R := fun R hR => by
      simp only [w, hR, ↓reduceIte]
      exact hu0 (p R) (Finset.mem_image_of_mem p hR)
    have hwsum : ∑ R ∈ c.1, w R = 1 := by
      have h1 : ∑ R ∈ c.1, w R = ∑ y ∈ c.1.image p, u y := by
        rw [Finset.sum_image (fun a ha b hb hab => hpinj ha hb hab)]
        exact Finset.sum_congr rfl (fun R hR => by simp [w, hR])
      rw [h1, hu1]
    have hwx : ∑ R ∈ c.1, w R • p R = x := by
      rw [← hux, (c.1.image p).centerMass_eq_of_sum_1 id hu1,
        Finset.sum_image (fun a ha b hb hab => hpinj ha hb hab)]
      exact Finset.sum_congr rfl (fun R hR => by simp [w, hR])
    have huniq := baryW_unique hC hp c.2 hw0 (fun R hR => by simp [w, hR]) hwsum
    rw [hwx] at huniq
    have hw_eq : baryW hC hp x = w := huniq.2.1
    have hLval : L (fun r : c' => w r.1) = x - p q₀ := by
      change ∑ r : c', w r.1 • (p r.1 - p q₀) = x - p q₀
      rw [← hwx]
      have h1 := Finset.add_sum_erase c.1 (fun R => w R • p R) hq₀
      have h2 := Finset.add_sum_erase c.1 w hq₀
      rw [← h1]
      have h3 : ∑ r : c', w r.1 • (p r.1 - p q₀) = (∑ R ∈ c', w R • p R) - (∑ R ∈ c', w R) • p q₀ := by
        rw [Finset.sum_coe_sort c' (fun R => w R • (p R - p q₀))]
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [h3]
      have hwq₀ : w q₀ = 1 - ∑ R ∈ c', w R := by linarith
      rw [hwq₀, sub_smul, one_smul]
      abel
    have hMval : M (x - p q₀) = fun r : c' => w r.1 := by
      rw [← hLval]
      exact LinearMap.congr_fun hML (fun r : c' => w r.1)
    refine ⟨fun r => by rw [hw_eq, hMval], ?_, fun R hR => by rw [hw_eq]; simp [w, hR]⟩
    rw [hw_eq, hMval]
    have h2 := Finset.add_sum_erase c.1 w hq₀
    rw [Finset.sum_coe_sort c' w]
    linarith
  by_cases hQc : Q ∈ c.1
  · by_cases hQq₀ : Q = q₀
    · subst hQq₀
      have hcont : Continuous (fun x : E n => 1 - ∑ r : c', M (x - p Q) r) :=
        continuous_const.sub (continuous_finsetSum _ (fun r _ =>
          (continuous_apply r).comp (hMcont.comp (continuous_id.sub continuous_const))))
      exact hcont.continuousOn.congr (fun x hx => (hcoords x hx).2.1)
    · have hQc' : Q ∈ c' := Finset.mem_erase.mpr ⟨hQq₀, hQc⟩
      have hcont : Continuous (fun x : E n => M (x - p q₀) ⟨Q, hQc'⟩) :=
        (continuous_apply (⟨Q, hQc'⟩ : c')).comp (hMcont.comp (continuous_id.sub continuous_const))
      exact hcont.continuousOn.congr (fun x hx => (hcoords x hx).1 ⟨Q, hQc'⟩)
  · exact continuousOn_const.congr (fun x hx => (hcoords x hx).2.2 Q hQc)

/-! ### Section 3: Distance gauge to K_1 and explicit homeomorphism openStar C U ≃ₜ V -/

private lemma exists_delta_nbhd_subset {K U : Set (E n)} (hK : IsCompact K) (hKne : K.Nonempty)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : E n, Metric.infDist y K ≤ δ → y ∈ U := by
  by_cases hUc : Uᶜ = ∅
  · refine ⟨1, zero_lt_one, fun y _ => ?_⟩
    have hUuniv : U = univ := compl_empty_iff.mp hUc
    rw [hUuniv]; trivial
  · have hUc_ne : Uᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hUc
    have hUc_closed : IsClosed Uᶜ := hU.isClosed_compl
    obtain ⟨x₀, hx₀K, hx₀min⟩ :=
      hK.exists_isMinOn hKne (Metric.continuous_infDist_pt Uᶜ).continuousOn
    have hpos : 0 < Metric.infDist x₀ Uᶜ := by
      have hne : Metric.infDist x₀ Uᶜ ≠ 0 := by
        intro h0
        have hx₀Uc : x₀ ∈ Uᶜ := (hUc_closed.mem_iff_infDist_zero hUc_ne).mpr h0
        exact hx₀Uc (hKU hx₀K)
      exact lt_of_le_of_ne Metric.infDist_nonneg hne.symm
    refine ⟨Metric.infDist x₀ Uᶜ / 2, half_pos hpos, fun y hy => ?_⟩
    by_contra hyU
    have hyUc : y ∈ Uᶜ := hyU
    obtain ⟨z, hzK, hdist⟩ := hK.exists_infDist_eq_dist hKne y
    have h1 : Metric.infDist x₀ Uᶜ ≤ Metric.infDist z Uᶜ := hx₀min hzK
    have h2 : Metric.infDist z Uᶜ ≤ dist z y := Metric.infDist_le_dist_of_mem hyUc
    rw [dist_comm, ← hdist] at h2
    linarith

private lemma convex_infDist {K : Set (E n)} (hKconv : Convex ℝ K) (hKcomp : IsCompact K)
    (hKne : K.Nonempty) {x y : E n} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Metric.infDist (a • x + b • y) K ≤ a * Metric.infDist x K + b * Metric.infDist y K := by
  obtain ⟨kx, hkxK, hdx⟩ := hKcomp.exists_infDist_eq_dist hKne x
  obtain ⟨ky, hkyK, hdy⟩ := hKcomp.exists_infDist_eq_dist hKne y
  have hmem : a • kx + b • ky ∈ K := hKconv hkxK hkyK ha hb hab
  calc
    Metric.infDist (a • x + b • y) K
        ≤ dist (a • x + b • y) (a • kx + b • ky) := Metric.infDist_le_dist_of_mem hmem
    _ = ‖a • (x - kx) + b • (y - ky)‖ := by
          rw [dist_eq_norm, smul_sub, smul_sub]; congr 1; abel
    _ ≤ ‖a • (x - kx)‖ + ‖b • (y - ky)‖ := norm_add_le _ _
    _ = a * dist x kx + b * dist y ky := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb, dist_eq_norm, dist_eq_norm]
    _ = a * Metric.infDist x K + b * Metric.infDist y K := by rw [← hdx, ← hdy]

private lemma infDist_segment_strictAnti {K : Set (E n)} (hKconv : Convex ℝ K)
    (hKcomp : IsCompact K) (hKne : K.Nonempty) {a b : E n} (haK : a ∈ K)
    {u₁ u₂ : ℝ} (_hu₁ : 0 ≤ u₁) (h12 : u₁ < u₂) (hu₂ : u₂ ≤ 1)
    (hpos : 0 < Metric.infDist ((1 - u₁) • b + u₁ • a) K) :
    Metric.infDist ((1 - u₂) • b + u₂ • a) K < Metric.infDist ((1 - u₁) • b + u₁ • a) K := by
  set lam : ℝ := (u₂ - u₁) / (1 - u₁)
  have h1u₁ : 0 < 1 - u₁ := by linarith
  have hlam0 : 0 < lam := div_pos (by linarith) h1u₁
  have hlam1 : lam ≤ 1 := (div_le_one h1u₁).mpr (by linarith)
  have hrew : (1 - u₂) • b + u₂ • a = lam • a + (1 - lam) • ((1 - u₁) • b + u₁ • a) := by
    have h1 : (1 - lam) * (1 - u₁) = 1 - u₂ := by
      simp only [lam]; field_simp [h1u₁.ne']; ring
    have h2 : lam + (1 - lam) * u₁ = u₂ := by
      simp only [lam]; field_simp [h1u₁.ne']; ring
    rw [smul_add, smul_smul, smul_smul, h1, ← add_assoc, add_comm (lam • a), add_assoc, ← add_smul, h2]
  have ha0 : Metric.infDist a K = 0 := (hKcomp.isClosed.mem_iff_infDist_zero hKne).mp haK
  have hconv := convex_infDist hKconv hKcomp hKne hlam0.le (by linarith) (by ring : lam + (1 - lam) = 1)
    (x := a) (y := (1 - u₁) • b + u₁ • a)
  rw [← hrew, ha0, mul_zero, zero_add] at hconv
  nlinarith

private lemma exists_unique_tauStar {K : Set (E n)} (hKconv : Convex ℝ K)
    (hKcomp : IsCompact K) (hKne : K.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    {a b : E n} (haK : a ∈ K) (hb : δ < Metric.infDist b K) :
    ∃! τ : ℝ, 0 < τ ∧ τ < 1 ∧ Metric.infDist ((1 - τ) • b + τ • a) K = δ := by
  set g : ℝ → ℝ := fun u => Metric.infDist ((1 - u) • b + u • a) K
  have hgcont : Continuous g :=
    (Metric.continuous_infDist_pt K).comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
  have hg0 : g 0 = Metric.infDist b K := by simp [g]
  have hg1 : g 1 = 0 := by simp [g, (hKcomp.isClosed.mem_iff_infDist_zero hKne).mp haK]
  have hmem : δ ∈ Icc (g 1) (g 0) := ⟨by linarith, by linarith⟩
  obtain ⟨τ, hτIcc, hτeq⟩ := intermediate_value_Icc' zero_le_one hgcont.continuousOn hmem
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτIcc.1 (fun h => ?_)
    rw [← h, hg0] at hτeq
    linarith
  have hτ1 : τ < 1 := by
    refine lt_of_le_of_ne hτIcc.2 (fun h => ?_)
    rw [h, hg1] at hτeq
    linarith
  refine ⟨τ, ⟨hτ0, hτ1, hτeq⟩, ?_⟩
  rintro τ' ⟨hτ'0, hτ'1, hτ'eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := infDist_segment_strictAnti hKconv hKcomp hKne haK hτ'0.le hlt hτ1.le (by linarith)
    linarith
  · have := infDist_segment_strictAnti hKconv hKcomp hKne haK hτ0.le hgt hτ'1.le (by linarith)
    linarith

open scoped Classical in
private noncomputable def tauStar {K : Set (E n)} (hKconv : Convex ℝ K)
    (hKcomp : IsCompact K) (hKne : K.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    (a b : E n) : ℝ :=
  if h : a ∈ K ∧ δ < Metric.infDist b K then
    (exists_unique_tauStar hKconv hKcomp hKne hδ h.1 h.2).choose
  else 0

private lemma tauStar_spec {K : Set (E n)} (hKconv : Convex ℝ K)
    (hKcomp : IsCompact K) (hKne : K.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    {a b : E n} (haK : a ∈ K) (hb : δ < Metric.infDist b K) :
    0 < tauStar hKconv hKcomp hKne hδ a b ∧
    tauStar hKconv hKcomp hKne hδ a b < 1 ∧
    Metric.infDist ((1 - tauStar hKconv hKcomp hKne hδ a b) • b +
      tauStar hKconv hKcomp hKne hδ a b • a) K = δ := by
  dsimp only [tauStar]
  rw [dif_pos ⟨haK, hb⟩]
  exact (exists_unique_tauStar hKconv hKcomp hKne hδ haK hb).choose_spec.1

private lemma tauStar_lt_iff {K : Set (E n)} (hKconv : Convex ℝ K)
    (hKcomp : IsCompact K) (hKne : K.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    {a b : E n} (haK : a ∈ K) (hb : δ < Metric.infDist b K)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    tauStar hKconv hKcomp hKne hδ a b < u ↔ Metric.infDist ((1 - u) • b + u • a) K < δ := by
  obtain ⟨hτ0, hτ1, hτeq⟩ := tauStar_spec hKconv hKcomp hKne hδ haK hb
  constructor
  · intro hlt
    have := infDist_segment_strictAnti hKconv hKcomp hKne haK hτ0.le hlt hu1 (by linarith)
    linarith
  · intro hlt
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq] at hlt; linarith
    · have hpos : 0 < Metric.infDist ((1 - u) • b + u • a) K := by
        by_contra hle; push Not at hle
        have h0 : Metric.infDist ((1 - u) • b + u • a) K = 0 := le_antisymm hle Metric.infDist_nonneg
        have hmem : (1 - u) • b + u • a ∈ K := (hKcomp.isClosed.mem_iff_infDist_zero hKne).mpr h0
        have hrew : (1 - tauStar hKconv hKcomp hKne hδ a b) • b +
            tauStar hKconv hKcomp hKne hδ a b • a ∈ K := by
          set lam : ℝ := (tauStar hKconv hKcomp hKne hδ a b - u) / (1 - u)
          have h1u : 0 < 1 - u := by linarith
          have hlam0 : 0 ≤ lam := div_nonneg (by linarith) h1u.le
          have hlam1 : lam ≤ 1 := (div_le_one h1u).mpr (by linarith)
          have hcomb : (1 - tauStar hKconv hKcomp hKne hδ a b) • b +
              tauStar hKconv hKcomp hKne hδ a b • a = lam • a + (1 - lam) • ((1 - u) • b + u • a) := by
            have h1 : (1 - lam) * (1 - u) = 1 - tauStar hKconv hKcomp hKne hδ a b := by
              simp only [lam]; field_simp [h1u.ne']; ring
            have h2 : lam + (1 - lam) * u = tauStar hKconv hKcomp hKne hδ a b := by
              simp only [lam]; field_simp [h1u.ne']; ring
            rw [smul_add, smul_smul, smul_smul, h1, ← add_assoc, add_comm (lam • a), add_assoc,
              ← add_smul, h2]
          rw [hcomb]
          exact hKconv haK hmem hlam0 (by linarith) (by ring)
        have := (hKcomp.isClosed.mem_iff_infDist_zero hKne).mp hrew
        linarith
      have := infDist_segment_strictAnti hKconv hKcomp hKne haK hu0 hgt hτ1.le hpos
      linarith

private lemma continuousOn_tauStar {K : Set (E n)} (hKconv : Convex ℝ K)
    (hKcomp : IsCompact K) (hKne : K.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (fun p : E n × E n => tauStar hKconv hKcomp hKne hδ p.1 p.2)
      {p : E n × E n | p.1 ∈ K ∧ δ < Metric.infDist p.2 K} := by
  rintro ⟨a₀, b₀⟩ ⟨ha₀, hb₀⟩
  dsimp only at ha₀ hb₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set τ₀ := tauStar hKconv hKcomp hKne hδ a₀ b₀
  obtain ⟨hτ₀0, hτ₀1, hτ₀eq⟩ := tauStar_spec hKconv hKcomp hKne hδ ha₀ hb₀
  set η : ℝ := min (ε / 2) (min (τ₀ / 2) ((1 - τ₀) / 2))
  have hη : 0 < η := lt_min (half_pos hε) (lt_min (half_pos hτ₀0) (half_pos (by linarith)))
  set u₁ : ℝ := τ₀ - η
  set u₂ : ℝ := τ₀ + η
  have hu₁0 : 0 < u₁ := by
    have : η ≤ τ₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    simp only [u₁]; linarith
  have hu₂1 : u₂ < 1 := by
    have : η ≤ (1 - τ₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    simp only [u₂]; linarith
  have hgt_δ : δ < Metric.infDist ((1 - u₁) • b₀ + u₁ • a₀) K := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have huniq := (exists_unique_tauStar hKconv hKcomp hKne hδ ha₀ hb₀).choose_spec.2 u₁
        ⟨hu₁0, by linarith, heq⟩
      have hτ₀_def : τ₀ = (exists_unique_tauStar hKconv hKcomp hKne hδ ha₀ hb₀).choose := by
        dsimp only [τ₀, tauStar]; rw [dif_pos ⟨ha₀, hb₀⟩]
      linarith
    · have := (tauStar_lt_iff hKconv hKcomp hKne hδ ha₀ hb₀ hu₁0.le (by linarith)).mpr hlt
      linarith
  have hlt_δ : Metric.infDist ((1 - u₂) • b₀ + u₂ • a₀) K < δ :=
    (tauStar_lt_iff hKconv hKcomp hKne hδ ha₀ hb₀ (by linarith) hu₂1.le).mp (by simp only [u₂]; linarith)
  have hlin1 : Continuous (fun p : E n × E n => (1 - u₁) • p.2 + u₁ • p.1) :=
    (continuous_snd.const_smul (1 - u₁)).add (continuous_fst.const_smul u₁)
  have hcont1 : Continuous (fun p : E n × E n => Metric.infDist ((1 - u₁) • p.2 + u₁ • p.1) K) :=
    (Metric.continuous_infDist_pt K).comp hlin1
  have hlin2 : Continuous (fun p : E n × E n => (1 - u₂) • p.2 + u₂ • p.1) :=
    (continuous_snd.const_smul (1 - u₂)).add (continuous_fst.const_smul u₂)
  have hcont2 : Continuous (fun p : E n × E n => Metric.infDist ((1 - u₂) • p.2 + u₂ • p.1) K) :=
    (Metric.continuous_infDist_pt K).comp hlin2
  have hopen : IsOpen {p : E n × E n |
      δ < Metric.infDist ((1 - u₁) • p.2 + u₁ • p.1) K ∧
      Metric.infDist ((1 - u₂) • p.2 + u₂ • p.1) K < δ} :=
    (isOpen_lt continuous_const hcont1).inter (isOpen_lt hcont2 continuous_const)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (a₀, b₀) ⟨hgt_δ, hlt_δ⟩
  refine ⟨r, hr, fun ⟨a, b⟩ ⟨ha, hb⟩ hdist => ?_⟩
  dsimp only at ha hb
  rcases hball hdist with ⟨h1, h2⟩
  have hτ_lt : tauStar hKconv hKcomp hKne hδ a b < u₂ :=
    (tauStar_lt_iff hKconv hKcomp hKne hδ ha hb (by linarith) hu₂1.le).mpr h2
  have hτ_gt : u₁ < tauStar hKconv hKcomp hKne hδ a b := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have := (tauStar_spec hKconv hKcomp hKne hδ ha hb).2.2
      rw [heq] at this; linarith
    · have := (tauStar_lt_iff hKconv hKcomp hKne hδ ha hb hu₁0.le (by linarith)).mp hlt
      linarith
  have hηε : η < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma one_sub_tauStar_mul_norm_ge {K : Set (E n)} (hKconv : Convex ℝ K)
    (hKcomp : IsCompact K) (hKne : K.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    {a b : E n} (haK : a ∈ K) (hb : δ < Metric.infDist b K) :
    δ ≤ (1 - tauStar hKconv hKcomp hKne hδ a b) * ‖a - b‖ := by
  obtain ⟨hτ0, hτ1, hτeq⟩ := tauStar_spec hKconv hKcomp hKne hδ haK hb
  set τ := tauStar hKconv hKcomp hKne hδ a b
  have h1 : Metric.infDist ((1 - τ) • b + τ • a) K ≤ dist ((1 - τ) • b + τ • a) a :=
    Metric.infDist_le_dist_of_mem haK
  have h2 : dist ((1 - τ) • b + τ • a) a = (1 - τ) * ‖a - b‖ := by
    rw [dist_eq_norm]
    have hrew : (1 - τ) • b + τ • a - a = -(1 - τ) • (a - b) := by module
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
  rw [hτeq, h2] at h1
  exact h1

/-! ### Section 4: Radial homeomorphism from V = {y | infDist y K < δ} to Metric.ball 0 1 -/

private lemma exists_unique_rayRad {K : Set (E n)} (hKconv : Convex ℝ K)
    (hKcomp : IsCompact K) (hKne : K.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    {v₀ : E n} (hv₀ : v₀ ∈ K) {w : E n} (hw : w ≠ 0) :
    ∃! r : ℝ, 0 < r ∧ Metric.infDist (v₀ + r • (‖w‖⁻¹ • w)) K = δ := by
  set u : E n := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  obtain ⟨M, hM⟩ := hKcomp.isBounded.subset_ball v₀
  have hM0 : 0 ≤ M := by
    have : dist v₀ v₀ < M := hM hv₀
    simpa using this.le
  set Rmax : ℝ := M + δ + 1
  have hRmax_pos : 0 < Rmax := by positivity
  have hfar : δ < Metric.infDist (v₀ + Rmax • u) K := by
    obtain ⟨k, hkK, hdk⟩ := hKcomp.exists_infDist_eq_dist hKne (v₀ + Rmax • u)
    have hkv : ‖k - v₀‖ < M := by simpa [dist_eq_norm] using hM hkK
    have htri : ‖(v₀ + Rmax • u) - v₀‖ ≤ ‖(v₀ + Rmax • u) - k‖ + ‖k - v₀‖ := by
      have : (v₀ + Rmax • u) - v₀ = ((v₀ + Rmax • u) - k) + (k - v₀) := by abel
      rw [this]; exact norm_add_le _ _
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hRmax_pos, hu_norm, mul_one,
      ← dist_eq_norm, ← hdk] at htri
    linarith
  have hstrict : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ < s₂ →
      0 < Metric.infDist (v₀ + s₂ • u) K →
      Metric.infDist (v₀ + s₁ • u) K < Metric.infDist (v₀ + s₂ • u) K := by
    intro s₁ s₂ hs₁ h12 hpos
    have hs₂ : 0 < s₂ := by linarith
    set b : E n := v₀ + s₂ • u
    have hrew1 : v₀ + s₁ • u = (1 - (1 - s₁ / s₂)) • b + (1 - s₁ / s₂) • v₀ := by
      simp only [b, sub_sub_cancel, smul_add, smul_smul, div_mul_cancel₀ _ hs₂.ne']
      calc
        v₀ + s₁ • u = (s₁ / s₂ + (1 - s₁ / s₂)) • v₀ + s₁ • u := by rw [add_sub_cancel, one_smul]
        _ = (s₁ / s₂) • v₀ + s₁ • u + (1 - s₁ / s₂) • v₀ := by rw [add_smul]; abel
    have hlt := infDist_segment_strictAnti hKconv hKcomp hKne hv₀ (b := b)
      (u₁ := 0) (u₂ := 1 - s₁ / s₂) le_rfl (sub_pos.mpr ((div_lt_one hs₂).mpr h12))
      (by have : 0 ≤ s₁ / s₂ := div_nonneg hs₁ hs₂.le; linarith)
      (by simpa [b] using hpos)
    rw [← hrew1] at hlt
    simpa [b] using hlt
  set g : ℝ → ℝ := fun r => Metric.infDist (v₀ + r • u) K
  have hgcont : Continuous g :=
    (Metric.continuous_infDist_pt K).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hg0 : g 0 = 0 := by simp [g, (hKcomp.isClosed.mem_iff_infDist_zero hKne).mp hv₀]
  obtain ⟨r, hrIcc, hreq⟩ := intermediate_value_Icc hRmax_pos.le hgcont.continuousOn
    ⟨by linarith, hfar.le⟩
  have hrpos : 0 < r := by
    refine lt_of_le_of_ne hrIcc.1 (fun h => ?_)
    rw [← h, hg0] at hreq; linarith
  refine ⟨r, ⟨hrpos, hreq⟩, ?_⟩
  rintro r' ⟨hr'pos, hr'eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hstrict r' r hr'pos.le hlt (by linarith)
    linarith
  · have := hstrict r r' hrpos.le hgt (by linarith)
    linarith

open scoped Classical in
private noncomputable def rayRad {K : Set (E n)} (hKconv : Convex ℝ K)
    (hKcomp : IsCompact K) (hKne : K.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    {v₀ : E n} (hv₀ : v₀ ∈ K) (w : E n) : ℝ :=
  if hw : w ≠ 0 then (exists_unique_rayRad hKconv hKcomp hKne hδ hv₀ hw).choose else δ

private lemma rayRad_spec {K : Set (E n)} (hKconv : Convex ℝ K)
    (hKcomp : IsCompact K) (hKne : K.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    {v₀ : E n} (hv₀ : v₀ ∈ K) {w : E n} (hw : w ≠ 0) :
    0 < rayRad hKconv hKcomp hKne hδ hv₀ w ∧
    Metric.infDist (v₀ + rayRad hKconv hKcomp hKne hδ hv₀ w • (‖w‖⁻¹ • w)) K = δ := by
  dsimp only [rayRad]
  rw [dif_pos hw]
  exact (exists_unique_rayRad hKconv hKcomp hKne hδ hv₀ hw).choose_spec.1

private lemma rayRad_ge_delta {K : Set (E n)} (hKconv : Convex ℝ K)
    (hKcomp : IsCompact K) (hKne : K.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    {v₀ : E n} (hv₀ : v₀ ∈ K) (w : E n) :
    δ ≤ rayRad hKconv hKcomp hKne hδ hv₀ w := by
  by_cases hw : w = 0
  · dsimp only [rayRad]; rw [dif_neg (not_not.mpr hw)]
  · obtain ⟨hrpos, hreq⟩ := rayRad_spec hKconv hKcomp hKne hδ hv₀ hw
    have h1 : Metric.infDist (v₀ + rayRad hKconv hKcomp hKne hδ hv₀ w • (‖w‖⁻¹ • w)) K ≤
        dist (v₀ + rayRad hKconv hKcomp hKne hδ hv₀ w • (‖w‖⁻¹ • w)) v₀ :=
      Metric.infDist_le_dist_of_mem hv₀
    rw [hreq, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hrpos, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hw)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw), mul_one] at h1
    exact h1

private lemma rayRad_smul_pos {K : Set (E n)} (hKconv : Convex ℝ K)
    (hKcomp : IsCompact K) (hKne : K.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    {v₀ : E n} (hv₀ : v₀ ∈ K) {w : E n} (hw : w ≠ 0) {c : ℝ} (hc : 0 < c) :
    rayRad hKconv hKcomp hKne hδ hv₀ (c • w) = rayRad hKconv hKcomp hKne hδ hv₀ w := by
  have hcw : c • w ≠ 0 := smul_ne_zero hc.ne' hw
  have hunit : ‖c • w‖⁻¹ • (c • w) = ‖w‖⁻¹ • w := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv, smul_smul]
    congr 1
    field_simp [hc.ne']
  obtain ⟨hrpos, hreq⟩ := rayRad_spec hKconv hKcomp hKne hδ hv₀ hw
  have huniq := (exists_unique_rayRad hKconv hKcomp hKne hδ hv₀ hcw).choose_spec.2
    (rayRad hKconv hKcomp hKne hδ hv₀ w) ⟨hrpos, by rw [hunit]; exact hreq⟩
  have hdef : rayRad hKconv hKcomp hKne hδ hv₀ (c • w) =
      (exists_unique_rayRad hKconv hKcomp hKne hδ hv₀ hcw).choose := by
    dsimp only [rayRad]; rw [dif_pos hcw]
  rw [hdef, huniq.symm]

private lemma rayRad_lt_iff {K : Set (E n)} (hKconv : Convex ℝ K)
    (hKcomp : IsCompact K) (hKne : K.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    {v₀ : E n} (hv₀ : v₀ ∈ K) {w : E n} (hw : w ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    s < rayRad hKconv hKcomp hKne hδ hv₀ w ↔ Metric.infDist (v₀ + s • (‖w‖⁻¹ • w)) K < δ := by
  obtain ⟨hrpos, hreq⟩ := rayRad_spec hKconv hKcomp hKne hδ hv₀ hw
  set r := rayRad hKconv hKcomp hKne hδ hv₀ w
  set u := ‖w‖⁻¹ • w
  have hstrict : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ < s₂ →
      0 < Metric.infDist (v₀ + s₂ • u) K →
      Metric.infDist (v₀ + s₁ • u) K < Metric.infDist (v₀ + s₂ • u) K := by
    intro s₁ s₂ hs₁ h12 hpos
    have hs₂ : 0 < s₂ := by linarith
    set b : E n := v₀ + s₂ • u
    have hrew1 : v₀ + s₁ • u = (1 - (1 - s₁ / s₂)) • b + (1 - s₁ / s₂) • v₀ := by
      simp only [b, sub_sub_cancel, smul_add, smul_smul, div_mul_cancel₀ _ hs₂.ne']
      calc
        v₀ + s₁ • u = (s₁ / s₂ + (1 - s₁ / s₂)) • v₀ + s₁ • u := by rw [add_sub_cancel, one_smul]
        _ = (s₁ / s₂) • v₀ + s₁ • u + (1 - s₁ / s₂) • v₀ := by rw [add_smul]; abel
    have hlt := infDist_segment_strictAnti hKconv hKcomp hKne hv₀ (b := b)
      (u₁ := 0) (u₂ := 1 - s₁ / s₂) le_rfl (sub_pos.mpr ((div_lt_one hs₂).mpr h12))
      (by have : 0 ≤ s₁ / s₂ := div_nonneg hs₁ hs₂.le; linarith)
      (by simpa [b] using hpos)
    rw [← hrew1] at hlt
    simpa [b] using hlt
  constructor
  · intro hlt
    have := hstrict s r hs hlt (by linarith)
    linarith
  · intro hlt
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [← heq] at hlt; linarith
    · have hpos : 0 < Metric.infDist (v₀ + s • u) K := by
        by_contra hle; push Not at hle
        have h0 : Metric.infDist (v₀ + s • u) K = 0 := le_antisymm hle Metric.infDist_nonneg
        have hmem : v₀ + s • u ∈ K := (hKcomp.isClosed.mem_iff_infDist_zero hKne).mpr h0
        have hrew : v₀ + r • u = (1 - r / s) • v₀ + (r / s) • (v₀ + s • u) := by
          have hspos : 0 < s := by linarith
          conv_rhs =>
            rw [smul_add, smul_smul, div_mul_cancel₀ _ hspos.ne', ← add_assoc, ← add_smul,
              sub_add_cancel, one_smul]
        have hrK : v₀ + r • u ∈ K := hrew ▸ hKconv hv₀ hmem
          (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hgt.le)) (by positivity) (by ring)
        have := (hKcomp.isClosed.mem_iff_infDist_zero hKne).mp hrK
        linarith
      have := hstrict r s hrpos.le hgt hpos
      linarith

private lemma continuousOn_rayRad {K : Set (E n)} (hKconv : Convex ℝ K)
    (hKcomp : IsCompact K) (hKne : K.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    {v₀ : E n} (hv₀ : v₀ ∈ K) :
    ContinuousOn (rayRad hKconv hKcomp hKne hδ hv₀) ({0}ᶜ : Set (E n)) := by
  intro w₀ hw₀
  have hw₀ne : w₀ ≠ 0 := hw₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set r₀ := rayRad hKconv hKcomp hKne hδ hv₀ w₀
  obtain ⟨hr₀pos, hr₀eq⟩ := rayRad_spec hKconv hKcomp hKne hδ hv₀ hw₀ne
  set η : ℝ := min (ε / 2) (r₀ / 2)
  have hη : 0 < η := lt_min (half_pos hε) (half_pos hr₀pos)
  set s₁ : ℝ := r₀ - η
  set s₂ : ℝ := r₀ + η
  have hs₁pos : 0 < s₁ := by
    have : η ≤ r₀ / 2 := min_le_right _ _
    simp only [s₁]; linarith
  have hlt1 : Metric.infDist (v₀ + s₁ • (‖w₀‖⁻¹ • w₀)) K < δ :=
    (rayRad_lt_iff hKconv hKcomp hKne hδ hv₀ hw₀ne hs₁pos.le).mp (by simp only [s₁]; linarith)
  have hgt2 : δ < Metric.infDist (v₀ + s₂ • (‖w₀‖⁻¹ • w₀)) K := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have huniq := (exists_unique_rayRad hKconv hKcomp hKne hδ hv₀ hw₀ne).choose_spec.2 s₂
        ⟨by linarith, heq⟩
      have hr₀_def : r₀ = (exists_unique_rayRad hKconv hKcomp hKne hδ hv₀ hw₀ne).choose := by
        dsimp only [r₀, rayRad]; rw [dif_pos hw₀ne]
      linarith
    · have := (rayRad_lt_iff hKconv hKcomp hKne hδ hv₀ hw₀ne (by linarith)).mpr hlt
      linarith
  have hunit_cont : ContinuousAt (fun w : E n => ‖w‖⁻¹ • w) w₀ :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hw₀ne)).smul continuousAt_id
  have hg1_in : ContinuousAt (fun w : E n => v₀ + s₁ • (‖w‖⁻¹ • w)) w₀ :=
    continuousAt_const.add (hunit_cont.const_smul s₁)
  have hg1 : ContinuousAt (fun w : E n => Metric.infDist (v₀ + s₁ • (‖w‖⁻¹ • w)) K) w₀ :=
    ((Metric.continuous_infDist_pt K).continuousAt).comp hg1_in
  have hg2_in : ContinuousAt (fun w : E n => v₀ + s₂ • (‖w‖⁻¹ • w)) w₀ :=
    continuousAt_const.add (hunit_cont.const_smul s₂)
  have hg2 : ContinuousAt (fun w : E n => Metric.infDist (v₀ + s₂ • (‖w‖⁻¹ • w)) K) w₀ :=
    ((Metric.continuous_infDist_pt K).continuousAt).comp hg2_in
  have hev1 : ∀ᶠ w in 𝓝 w₀, Metric.infDist (v₀ + s₁ • (‖w‖⁻¹ • w)) K < δ :=
    hg1.eventually (Iio_mem_nhds hlt1)
  have hev2 : ∀ᶠ w in 𝓝 w₀, δ < Metric.infDist (v₀ + s₂ • (‖w‖⁻¹ • w)) K :=
    hg2.eventually (Ioi_mem_nhds hgt2)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
  refine ⟨r, hr, fun w hw hdist => ?_⟩
  have hwne : w ≠ 0 := hw
  rcases hball hdist with ⟨h1, h2⟩
  have hr_gt : s₁ < rayRad hKconv hKcomp hKne hδ hv₀ w :=
    (rayRad_lt_iff hKconv hKcomp hKne hδ hv₀ hwne hs₁pos.le).mpr h1
  have hr_lt : rayRad hKconv hKcomp hKne hδ hv₀ w < s₂ := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have := (rayRad_spec hKconv hKcomp hKne hδ hv₀ hwne).2
      rw [← heq] at this; linarith
    · have := (rayRad_lt_iff hKconv hKcomp hKne hδ hv₀ hwne (by linarith)).mp hgt
      linarith
  have hηε : η < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private noncomputable def homeo_sublevel_ball {K : Set (E n)} (hKconv : Convex ℝ K)
    (hKcomp : IsCompact K) (hKne : K.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    {v₀ : E n} (hv₀ : v₀ ∈ K) :
    {y : E n | Metric.infDist y K < δ} ≃ₜ Metric.ball (0 : E n) 1 := by
  classical
  set V : Set (E n) := {y : E n | Metric.infDist y K < δ}
  set B : Set (E n) := Metric.ball (0 : E n) 1
  let R : E n → ℝ := rayRad hKconv hKcomp hKne hδ hv₀
  let M : ℝ := (hKcomp.isBounded.subset_ball v₀).choose
  have hM : K ⊆ Metric.ball v₀ M := (hKcomp.isBounded.subset_ball v₀).choose_spec
  have hM0 : 0 ≤ M := by
    have : dist v₀ v₀ < M := hM hv₀
    simpa using this.le
  have hR_le : ∀ w : E n, R w ≤ M + δ + 1 := by
    intro w
    by_cases hw : w = 0
    · dsimp only [R, rayRad]; rw [dif_neg (not_not.mpr hw)]; linarith
    · by_contra hgt; push Not at hgt
      set u := ‖w‖⁻¹ • w
      have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
      have hfar : δ < Metric.infDist (v₀ + (M + δ + 1) • u) K := by
        obtain ⟨k, hkK, hdk⟩ := hKcomp.exists_infDist_eq_dist hKne (v₀ + (M + δ + 1) • u)
        have hkv : ‖k - v₀‖ < M := by simpa [dist_eq_norm] using hM hkK
        have htri : ‖(v₀ + (M + δ + 1) • u) - v₀‖ ≤ ‖(v₀ + (M + δ + 1) • u) - k‖ + ‖k - v₀‖ := by
          have : (v₀ + (M + δ + 1) • u) - v₀ = ((v₀ + (M + δ + 1) • u) - k) + (k - v₀) := by abel
          rw [this]; exact norm_add_le _ _
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
          hu, mul_one, ← dist_eq_norm, ← hdk] at htri
        linarith
      have hlt := (rayRad_lt_iff hKconv hKcomp hKne hδ hv₀ hw (by positivity)).mp hgt
      linarith
  let toF : V → B := fun y =>
    ⟨if y.1 = v₀ then 0 else (R (y.1 - v₀))⁻¹ • (y.1 - v₀), by
      split_ifs with h0
      · simp [B]
      · have hw : y.1 - v₀ ≠ 0 := sub_ne_zero.mpr h0
        have hRpos : 0 < R (y.1 - v₀) := (rayRad_spec hKconv hKcomp hKne hδ hv₀ hw).1
        have hlt_R : ‖y.1 - v₀‖ < R (y.1 - v₀) := by
          have hrew : v₀ + ‖y.1 - v₀‖ • (‖y.1 - v₀‖⁻¹ • (y.1 - v₀)) = y.1 := by
            rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]; abel
          exact (rayRad_lt_iff hKconv hKcomp hKne hδ hv₀ hw (norm_nonneg _)).mpr (hrew.symm ▸ y.2)
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hRpos), inv_mul_lt_iff₀ hRpos, mul_one]
        exact hlt_R⟩
  let invF : B → V := fun z =>
    ⟨if z.1 = 0 then v₀ else v₀ + R z.1 • z.1, by
      split_ifs with h0
      · change Metric.infDist v₀ K < δ
        rw [(hKcomp.isClosed.mem_iff_infDist_zero hKne).mp hv₀]
        exact hδ
      · change Metric.infDist (v₀ + R z.1 • z.1) K < δ
        have hRpos : 0 < R z.1 := (rayRad_spec hKconv hKcomp hKne hδ hv₀ h0).1
        have hz_lt1 : ‖z.1‖ < 1 := by
          have hzball : z.1 ∈ Metric.ball (0 : E n) 1 := z.2
          simpa only [Metric.mem_ball, dist_zero_right] using hzball
        have hrew : v₀ + R z.1 • z.1 = v₀ + (R z.1 * ‖z.1‖) • (‖z.1‖⁻¹ • z.1) := by
          rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), mul_one]
        rw [hrew]
        exact (rayRad_lt_iff hKconv hKcomp hKne hδ hv₀ h0 (by positivity)).mp
          (by nlinarith)⟩
  have hleft : Function.LeftInverse invF toF := by
    intro y
    apply Subtype.ext
    dsimp only [toF, invF]
    by_cases h0 : y.1 = v₀
    · simp [h0]
    · have hw : y.1 - v₀ ≠ 0 := sub_ne_zero.mpr h0
      have hRpos : 0 < R (y.1 - v₀) := (rayRad_spec hKconv hKcomp hKne hδ hv₀ hw).1
      have hne0 : (R (y.1 - v₀))⁻¹ • (y.1 - v₀) ≠ 0 := smul_ne_zero (inv_ne_zero hRpos.ne') hw
      simp only [h0, ↓reduceIte, hne0]
      dsimp only [R]
      rw [rayRad_smul_pos hKconv hKcomp hKne hδ hv₀ hw (inv_pos.mpr hRpos),
        smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul]
      abel
  have hright : Function.RightInverse invF toF := by
    intro z
    apply Subtype.ext
    dsimp only [toF, invF]
    by_cases h0 : z.1 = 0
    · simp [h0]
    · have hRpos : 0 < R z.1 := (rayRad_spec hKconv hKcomp hKne hδ hv₀ h0).1
      have hne : v₀ + R z.1 • z.1 ≠ v₀ := by
        intro heq
        have : R z.1 • z.1 = 0 := by simpa using congrArg (· - v₀) heq
        exact smul_ne_zero hRpos.ne' h0 this
      simp only [h0, ↓reduceIte, hne, add_sub_cancel_left]
      dsimp only [R]
      rw [rayRad_smul_pos hKconv hKcomp hKne hδ hv₀ h0 hRpos,
        smul_smul, inv_mul_cancel₀ hRpos.ne', one_smul]
  have hcont_to : Continuous toF := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    intro y
    by_cases h0 : y.1 = v₀
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε * δ, mul_pos hε hδ, fun y' hy' => ?_⟩
      simp only [h0, ↓reduceIte]
      by_cases h0' : y'.1 = v₀
      · simp [h0', hε]
      · simp only [h0', ↓reduceIte, dist_zero_right, norm_smul, Real.norm_eq_abs]
        have hw' : y'.1 - v₀ ≠ 0 := sub_ne_zero.mpr h0'
        have hRpos : 0 < R (y'.1 - v₀) := (rayRad_spec hKconv hKcomp hKne hδ hv₀ hw').1
        have hRge : δ ≤ R (y'.1 - v₀) := rayRad_ge_delta hKconv hKcomp hKne hδ hv₀ _
        rw [abs_of_pos (inv_pos.mpr hRpos), inv_mul_lt_iff₀ hRpos]
        have hd : ‖y'.1 - v₀‖ < ε * δ := by
          simpa [Subtype.dist_eq, dist_eq_norm, h0] using hy'
        nlinarith
    · have hopen : IsOpen {y' : V | y'.1 ≠ v₀} :=
        (isOpen_compl_singleton (x := v₀)).preimage continuous_subtype_val
      have hmem : y ∈ {y' : V | y'.1 ≠ v₀} := h0
      have hcont_expr : ContinuousAt (fun y' : V => (R (y'.1 - v₀))⁻¹ • (y'.1 - v₀)) y := by
        have hsub : ContinuousAt (fun y' : V => y'.1 - v₀) y :=
          continuous_subtype_val.continuousAt.sub continuousAt_const
        have hR_at : ContinuousAt R (y.1 - v₀) :=
          (continuousOn_rayRad hKconv hKcomp hKne hδ hv₀).continuousAt
            (isOpen_compl_singleton.mem_nhds (sub_ne_zero.mpr h0))
        have hRne : R (y.1 - v₀) ≠ 0 :=
          (rayRad_spec hKconv hKcomp hKne hδ hv₀ (sub_ne_zero.mpr h0)).1.ne'
        have hRcomp : ContinuousAt (fun y' : V => R (y'.1 - v₀)) y :=
          ContinuousAt.comp (g := R) (f := fun y' : V => y'.1 - v₀) hR_at hsub
        have hinv : ContinuousAt (fun y' : V => (R (y'.1 - v₀))⁻¹) y :=
          hRcomp.inv₀ hRne
        exact hinv.smul hsub
      refine hcont_expr.congr ?_
      filter_upwards [hopen.mem_nhds hmem] with y' hy'
      rw [if_neg hy']
  have hcont_inv : Continuous invF := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    intro z
    by_cases h0 : z.1 = 0
    · rw [Metric.continuousAt_iff]
      intro ε hε
      set C : ℝ := M + δ + 1
      have hC : 0 < C := by positivity
      refine ⟨ε / C, div_pos hε hC, fun z' hz' => ?_⟩
      simp only [h0, ↓reduceIte]
      by_cases h0' : z'.1 = 0
      · simp [h0', hε]
      · simp only [h0', ↓reduceIte, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have hRpos : 0 < R z'.1 := (rayRad_spec hKconv hKcomp hKne hδ hv₀ h0').1
        have hRle : R z'.1 ≤ C := hR_le z'.1
        rw [abs_of_pos hRpos]
        have hd : ‖z'.1‖ < ε / C := by
          simpa [Subtype.dist_eq, dist_eq_norm, h0] using hz'
        calc
          R z'.1 * ‖z'.1‖ ≤ C * ‖z'.1‖ := mul_le_mul_of_nonneg_right hRle (norm_nonneg _)
          _ < C * (ε / C) := mul_lt_mul_of_pos_left hd hC
          _ = ε := mul_div_cancel₀ ε hC.ne'
    · have hopen : IsOpen {z' : B | z'.1 ≠ 0} :=
        (isOpen_compl_singleton (x := (0 : E n))).preimage continuous_subtype_val
      have hmem : z ∈ {z' : B | z'.1 ≠ 0} := h0
      have hcont_expr : ContinuousAt (fun z' : B => v₀ + R z'.1 • z'.1) z := by
        have hR_at : ContinuousAt R z.1 :=
          (continuousOn_rayRad hKconv hKcomp hKne hδ hv₀).continuousAt
            (isOpen_compl_singleton.mem_nhds h0)
        have hsmul : ContinuousAt (fun z' : B => R z'.1 • z'.1) z :=
          (hR_at.comp continuous_subtype_val.continuousAt).smul continuous_subtype_val.continuousAt
        exact continuousAt_const.add hsmul
      refine hcont_expr.congr ?_
      filter_upwards [hopen.mem_nhds hmem] with z' hz'
      rw [if_neg hz']
  exact ⟨⟨toF, invF, hleft, hright⟩, hcont_to, hcont_inv⟩

/-! ### Section 5: Assemble the main theorem -/

private lemma main_proof (P : Set (E n)) (C : Finset (Set (E n))) (U : Set (E n))
    (hP : IsPolytope P) (_hPint : (interior P).Nonempty) (hC : IsSubdivision P C)
    (hUopen : IsOpen U) (hUconv : Convex ℝ U) (hUne : U.Nonempty) (hUsub : U ⊆ interior P) :
    Nonempty (openStar C U ≃ₜ Metric.ball (0 : E n) 1) := by
  classical
  have hUP : U ⊆ P := hUsub.trans interior_subset
  set D : Finset (Set (E n)) := C.filter (fun Q => (Q ∩ U).Nonempty)
  set Kset : Finset (Set (E n)) := C.filter (fun Q => ¬ (Q ∩ U).Nonempty)
  -- Choose derived vertex p Q ∈ relint Q (and in U whenever Q ∈ D)
  have hp_exists : ∀ Q : Set (E n), ∃ x : E n,
      (Q ∈ C → x ∈ intrinsicInterior ℝ Q) ∧ (Q ∈ D → x ∈ U) := by
    intro Q
    by_cases hQC : Q ∈ C
    · by_cases hQD : Q ∈ D
      · have hinter : (Q ∩ U).Nonempty := (Finset.mem_filter.mp hQD).2
        obtain ⟨x, hxint, hxU⟩ :=
          exists_mem_intrinsicInterior_inter_open (isPolytope_convex (hC.1 Q hQC)) hUopen hinter
        exact ⟨x, fun _ => hxint, fun _ => hxU⟩
      · obtain ⟨x, hxint⟩ :=
          (intrinsicInterior_nonempty (isPolytope_convex (hC.1 Q hQC))).mpr
            (isPolytope_nonempty (hC.1 Q hQC))
        exact ⟨x, fun _ => hxint, fun h => False.elim (hQD h)⟩
    · exact ⟨0, fun h => False.elim (hQC h), fun h => False.elim (hQC (Finset.mem_filter.mp h).1)⟩
  choose p hp_spec using hp_exists
  have hp_int : ∀ Q ∈ C, p Q ∈ intrinsicInterior ℝ Q := fun Q hQ => (hp_spec Q).1 hQ
  have hp_U : ∀ Q ∈ D, p Q ∈ U := fun Q hQ => (hp_spec Q).2 hQ
  -- D is nonempty since U is nonempty
  have hDne : D.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hUne
    obtain ⟨Q₀, ⟨hQ₀C, hu₀int⟩, _⟩ := subdivision_exists_unique_intrinsicInterior hC (hUP hu₀)
    exact ⟨Q₀, Finset.mem_filter.mpr ⟨hQ₀C, ⟨u₀, intrinsicInterior_subset hu₀int, hu₀⟩⟩⟩
  -- Compact convex hull K₁ of {p Q | Q ∈ D} inside U
  set K₁ : Set (E n) := convexHull ℝ ((D.image p : Finset (E n)) : Set (E n))
  have hK₁conv : Convex ℝ K₁ := convex_convexHull ℝ _
  have hK₁comp : IsCompact K₁ := (D.image p).finite_toSet.isCompact_convexHull ℝ
  have hK₁ne : K₁.Nonempty := (Finset.coe_nonempty.mpr (hDne.image p)).convexHull
  have hK₁subU : K₁ ⊆ U := by
    refine convexHull_min (fun y hy => ?_) hUconv
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨Q, hQD, rfl⟩
    exact hp_U Q hQD
  obtain ⟨δ, hδ, hδ_sub⟩ := exists_delta_nbhd_subset hK₁comp hK₁ne hUopen hK₁subU
  set V : Set (E n) := {y : E n | Metric.infDist y K₁ < δ}
  have hVsubU : V ⊆ U := fun y hy => hδ_sub y (le_of_lt hy)
  have hUsubA : U ⊆ openStar C U := subset_openStar_of_subdivision hC hUP
  have hVsubA : V ⊆ openStar C U := hVsubU.trans hUsubA
  have hAsubP : openStar C U ⊆ P := openStar_eq_subset_P hC U
  -- Weight functions w and join coordinate t
  let w : E n → Set (E n) → ℝ := baryW hC hp_int
  let t : E n → ℝ := fun x => ∑ Q ∈ D, w x Q
  have ht_cont : ContinuousOn t P :=
    continuousOn_finsetSum D (fun Q _ => continuousOn_baryW hC hp_int Q)
  have hw_nonneg : ∀ x ∈ P, ∀ Q, 0 ≤ w x Q := by
    intro x hxP Q
    obtain ⟨_, hwpos, hwzero, _, _⟩ := bary_spec hC hp_int hxP
    by_cases hQc : Q ∈ baryChain hC hp_int x
    · exact (hwpos Q hQc).le
    · dsimp only [w]; rw [hwzero Q hQc]
  have hw_sum_C : ∀ x ∈ P, ∑ Q ∈ C, w x Q = 1 := by
    intro x hxP
    obtain ⟨hc, _, hwzero, hwsum, _⟩ := bary_spec hC hp_int hxP
    rw [← hwsum]
    symm
    exact Finset.sum_subset hc.2.1 (fun Q _ hnc => hwzero Q hnc)
  have hw_comb_C : ∀ x ∈ P, ∑ Q ∈ C, w x Q • p Q = x := by
    intro x hxP
    obtain ⟨hc, _, hwzero, _, hwcomb⟩ := bary_spec hC hp_int hxP
    calc
      ∑ Q ∈ C, w x Q • p Q = ∑ Q ∈ baryChain hC hp_int x, baryW hC hp_int x Q • p Q :=
        (Finset.sum_subset hc.2.1 (fun Q _ hnc => by dsimp only [w]; rw [hwzero Q hnc, zero_smul])).symm
      _ = x := hwcomb
  have hDK_disj : Disjoint D Kset := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hDK_union : D ∪ Kset = C := by
    ext Q; simp only [D, Kset, Finset.mem_union, Finset.mem_filter]; tauto
  have ht_bounds : ∀ x ∈ P, 0 ≤ t x ∧ t x ≤ 1 ∧ ∑ Q ∈ Kset, w x Q = 1 - t x := by
    intro x hxP
    have ht0 : 0 ≤ t x := Finset.sum_nonneg (fun Q _ => hw_nonneg x hxP Q)
    have hK0 : 0 ≤ ∑ Q ∈ Kset, w x Q := Finset.sum_nonneg (fun Q _ => hw_nonneg x hxP Q)
    have htot : t x + ∑ Q ∈ Kset, w x Q = 1 := by
      simp only [t]
      rw [← Finset.sum_union hDK_disj, hDK_union, hw_sum_C x hxP]
    exact ⟨ht0, by linarith, by linarith⟩
  have hmemA_iff : ∀ x ∈ P, x ∈ openStar C U ↔ 0 < t x := by
    intro x hxP
    obtain ⟨hc, hwpos, hwzero, hwsum, hwcomb⟩ := bary_spec hC hp_int hxP
    obtain ⟨M, hMc, hMmax⟩ := isChainC_exists_max hc
    have hMC : M ∈ C := hc.2.1 hMc
    have hxM : x ∈ intrinsicInterior ℝ M :=
      hwcomb ▸ open_simplex_mem_intrinsicInterior_max hC hp_int hc hMc hMmax hwpos hwsum
    constructor
    · intro hxA
      simp only [openStar, mem_iUnion] at hxA
      rcases hxA with ⟨Q, hQC, hQU, hxQ⟩
      have hQM : Q = M := subdivision_intrinsicInterior_disjoint hC hQC hMC ⟨x, hxQ, hxM⟩
      have hMD : M ∈ D := Finset.mem_filter.mpr ⟨hMC, hQM ▸ hQU⟩
      calc
        0 < w x M := hwpos M hMc
        _ ≤ ∑ Q ∈ D, w x Q := Finset.single_le_sum (fun Q _ => hw_nonneg x hxP Q) hMD
    · intro htpos
      have hex : ∃ Q ∈ D, 0 < w x Q := by
        by_contra hall; push Not at hall
        have h0 : t x ≤ 0 := Finset.sum_nonpos (fun Q hQ => hall Q hQ)
        linarith
      rcases hex with ⟨Q, hQD, hwQpos⟩
      have hQc : Q ∈ baryChain hC hp_int x := by
        by_contra hnc; linarith [hwzero Q hnc]
      have hQsubM : Q ⊆ M := hMmax Q hQc
      have hMU : (M ∩ U).Nonempty := ((Finset.mem_filter.mp hQD).2).mono (inter_subset_inter_left U hQsubM)
      simp only [openStar, mem_iUnion]
      exact ⟨M, hMC, hMU, hxM⟩
  -- Define xD and xK on {x ∈ P | 0 < t x < 1}
  let xD : E n → E n := fun x => (t x)⁻¹ • ∑ Q ∈ D, w x Q • p Q
  let xK : E n → E n := fun x => (1 - t x)⁻¹ • ∑ Q ∈ Kset, w x Q • p Q
  have hxD_mem_K₁ : ∀ x ∈ P, 0 < t x → xD x ∈ K₁ := by
    intro x hxP htpos
    have hrew : xD x = ∑ Q ∈ D, ((t x)⁻¹ * w x Q) • p Q := by
      simp only [xD, Finset.smul_sum, mul_smul]
    rw [hrew]
    refine hK₁conv.sum_mem (fun Q _ => mul_nonneg (inv_nonneg.mpr htpos.le) (hw_nonneg x hxP Q))
      (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ htpos.ne')
      (fun Q hQ => subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem p hQ)))
  have hxK_mem_P_and_far : ∀ x ∈ P, t x < 1 → xK x ∈ P ∧ δ < Metric.infDist (xK x) K₁ := by
    intro x hxP ht1
    obtain ⟨hc, hwpos, hwzero, _, _⟩ := bary_spec hC hp_int hxP
    have h1t : 0 < 1 - t x := by linarith
    have hKsum : ∑ Q ∈ Kset, w x Q = 1 - t x := (ht_bounds x hxP).2.2
    set cK : Finset (Set (E n)) := (baryChain hC hp_int x).filter (fun Q => Q ∈ Kset)
    have hcK_sub_c : cK ⊆ baryChain hC hp_int x := Finset.filter_subset _ _
    have hcK_sum : ∑ Q ∈ cK, w x Q = 1 - t x := by
      rw [← hKsum]
      refine Finset.sum_subset (fun Q hQ => (Finset.mem_filter.mp hQ).2) (fun Q hQK hncK => ?_)
      have hnc : Q ∉ baryChain hC hp_int x := fun h => hncK (Finset.mem_filter.mpr ⟨h, hQK⟩)
      exact hwzero Q hnc
    have hcK_ne : cK.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hcK_sum; linarith
    have hcK_chain : IsChainC C cK :=
      ⟨hcK_ne, hcK_sub_c.trans hc.2.1, fun A hA B hB => hc.2.2 A (hcK_sub_c hA) B (hcK_sub_c hB)⟩
    obtain ⟨MK, hMKcK, hMKmax⟩ := isChainC_exists_max hcK_chain
    have hMKK : MK ∈ Kset := (Finset.mem_filter.mp hMKcK).2
    have hMKC : MK ∈ C := (Finset.mem_filter.mp hMKK).1
    have hMK_disj : ¬ (MK ∩ U).Nonempty := (Finset.mem_filter.mp hMKK).2
    have hxK_in_MK : xK x ∈ MK := by
      have hvec_eq : ∑ Q ∈ Kset, w x Q • p Q = ∑ Q ∈ cK, w x Q • p Q := by
        symm
        refine Finset.sum_subset (fun Q hQ => (Finset.mem_filter.mp hQ).2) (fun Q hQK hncK => ?_)
        have hnc : Q ∉ baryChain hC hp_int x := fun h => hncK (Finset.mem_filter.mpr ⟨h, hQK⟩)
        dsimp only [w]
        rw [hwzero Q hnc, zero_smul]
      have hrew : xK x = ∑ Q ∈ cK, ((1 - t x)⁻¹ * w x Q) • p Q := by
        simp only [xK]
        rw [hvec_eq, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun Q _ => by rw [mul_smul])
      rw [hrew]
      refine (isPolytope_convex (hC.1 MK hMKC)).sum_mem
        (fun Q _ => mul_nonneg (inv_nonneg.mpr h1t.le) (hw_nonneg x hxP Q))
        (by rw [← Finset.mul_sum, hcK_sum, inv_mul_cancel₀ h1t.ne'])
        (fun Q hQ => hMKmax Q hQ (intrinsicInterior_subset (hp_int Q (hcK_chain.2.1 hQ))))
    have hxKP : xK x ∈ P := by rw [← hC.2.1]; exact mem_biUnion hMKC hxK_in_MK
    have hxK_notU : xK x ∉ U := fun hUmem => hMK_disj ⟨xK x, hxK_in_MK, hUmem⟩
    have hxK_far : δ < Metric.infDist (xK x) K₁ := by
      by_contra hle; push Not at hle
      exact hxK_notU (hδ_sub (xK x) hle)
    exact ⟨hxKP, hxK_far⟩
  have hx_eq_join : ∀ x ∈ P, 0 < t x → t x < 1 →
      x = (1 - t x) • xK x + t x • xD x := by
    intro x hxP ht0 ht1
    have h1t : 1 - t x ≠ 0 := by linarith
    simp only [xK, xD, smul_smul, mul_inv_cancel₀ h1t, mul_inv_cancel₀ ht0.ne', one_smul]
    rw [add_comm, ← Finset.sum_union hDK_disj, hDK_union, hw_comb_C x hxP]
  -- Ray invariance of baryW, t, xD, xK along (1 - u) • xK x + u • xD x for u ∈ (0, 1)
  have hray_inv : ∀ x ∈ P, 0 < t x → t x < 1 → ∀ u : ℝ, 0 < u → u < 1 →
      let z := (1 - u) • xK x + u • xD x
      z ∈ P ∧ t z = u ∧ xD z = xD x ∧ xK z = xK x := by
    intro x hxP ht0 ht1 u hu0 hu1 z
    obtain ⟨hc, hwpos, hwzero, _, _⟩ := bary_spec hC hp_int hxP
    have h1t : 0 < 1 - t x := by linarith
    let w' : Set (E n) → ℝ := fun Q =>
      if Q ∈ D then (u / t x) * w x Q else if Q ∈ Kset then ((1 - u) / (1 - t x)) * w x Q else 0
    have hw'0 : ∀ Q ∈ baryChain hC hp_int x, 0 ≤ w' Q := by
      intro Q _
      simp only [w']
      split_ifs
      · exact mul_nonneg (div_nonneg hu0.le ht0.le) (hw_nonneg x hxP Q)
      · exact mul_nonneg (div_nonneg (by linarith) h1t.le) (hw_nonneg x hxP Q)
      · exact le_rfl
    have hw'zero : ∀ Q, Q ∉ baryChain hC hp_int x → w' Q = 0 := by
      intro Q hnc
      dsimp only [w', w]
      rw [hwzero Q hnc]
      simp
    have hw'sum_C : ∑ Q ∈ C, w' Q = 1 := by
      rw [← hDK_union, Finset.sum_union hDK_disj]
      have hDsum : ∑ Q ∈ D, w' Q = u := by
        have : ∑ Q ∈ D, w' Q = (u / t x) * ∑ Q ∈ D, w x Q := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun Q hQ => by simp [w', hQ])
        rw [this, div_mul_cancel₀ u ht0.ne']
      have hKsum : ∑ Q ∈ Kset, w' Q = 1 - u := by
        have : ∑ Q ∈ Kset, w' Q = ((1 - u) / (1 - t x)) * ∑ Q ∈ Kset, w x Q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun Q hQ => ?_)
          have hnD : Q ∉ D := Finset.disjoint_right.mp hDK_disj hQ
          simp [w', hnD, hQ]
        rw [this, (ht_bounds x hxP).2.2, div_mul_cancel₀ (1 - u) h1t.ne']
      rw [hDsum, hKsum]; ring
    have hw'sum : ∑ Q ∈ baryChain hC hp_int x, w' Q = 1 := by
      rw [← hw'sum_C]
      exact Finset.sum_subset hc.2.1 (fun Q _ hnc => hw'zero Q hnc)
    have hw'comb_C : ∑ Q ∈ C, w' Q • p Q = z := by
      rw [← hDK_union, Finset.sum_union hDK_disj]
      have hDvec : ∑ Q ∈ D, w' Q • p Q = u • xD x := by
        simp only [xD, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl (fun Q hQ => ?_)
        simp only [w', hQ, ↓reduceIte, div_eq_mul_inv, mul_assoc]
      have hKvec : ∑ Q ∈ Kset, w' Q • p Q = (1 - u) • xK x := by
        simp only [xK, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl (fun Q hQ => ?_)
        have hnD : Q ∉ D := Finset.disjoint_right.mp hDK_disj hQ
        simp only [w', hnD, hQ, ↓reduceIte, div_eq_mul_inv, mul_assoc]
      rw [hDvec, hKvec, add_comm]
    have hw'comb : ∑ Q ∈ baryChain hC hp_int x, w' Q • p Q = z := by
      rw [← hw'comb_C]
      exact Finset.sum_subset hc.2.1 (fun Q _ hnc => by simp [hw'zero Q hnc])
    have huniq := baryW_unique hC hp_int hc hw'0 hw'zero hw'sum
    rw [hw'comb] at huniq
    have hzP : z ∈ P := huniq.1
    have hwz : w z = w' := huniq.2.1
    have htz : t z = u := by
      simp only [t, hwz]
      have : ∑ Q ∈ D, w' Q = (u / t x) * ∑ Q ∈ D, w x Q := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun Q hQ => by simp [w', hQ])
      rw [this, div_mul_cancel₀ u ht0.ne']
    have hxDz : xD z = xD x := by
      simp only [xD, htz, hwz]
      have : ∑ Q ∈ D, w' Q • p Q = u • ((t x)⁻¹ • ∑ Q ∈ D, w x Q • p Q) := by
        simp only [Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl (fun Q hQ => ?_)
        simp only [w', hQ, ↓reduceIte, div_eq_mul_inv, mul_assoc]
      rw [this, smul_smul, inv_mul_cancel₀ hu0.ne', one_smul]
    have hxKz : xK z = xK x := by
      simp only [xK, htz, hwz]
      have h1u : 1 - u ≠ 0 := by linarith
      have : ∑ Q ∈ Kset, w' Q • p Q = (1 - u) • ((1 - t x)⁻¹ • ∑ Q ∈ Kset, w x Q • p Q) := by
        simp only [Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl (fun Q hQ => ?_)
        have hnD : Q ∉ D := Finset.disjoint_right.mp hDK_disj hQ
        simp only [w', hnD, hQ, ↓reduceIte, div_eq_mul_inv, mul_assoc]
      rw [this, smul_smul, inv_mul_cancel₀ h1u, one_smul]
    exact ⟨hzP, htz, hxDz, hxKz⟩
  -- Compactness diameter bound on P
  obtain ⟨R_P, hR_P⟩ := (isPolytope_isCompact hP).isBounded.subset_ball (0 : E n)
  have hdiamP : ∀ a ∈ P, ∀ b ∈ P, ‖a - b‖ ≤ 2 * R_P := by
    intro a ha b hb
    have ha' : ‖a‖ < R_P := by simpa [Metric.mem_ball, dist_zero_right] using hR_P ha
    have hb' : ‖b‖ < R_P := by simpa [Metric.mem_ball, dist_zero_right] using hR_P hb
    calc ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
      _ ≤ 2 * R_P := by linarith
  have hRP_pos : 0 < R_P := by
    obtain ⟨u₀, hu₀⟩ := hUne
    have : ‖u₀‖ < R_P := by simpa [Metric.mem_ball, dist_zero_right] using hR_P (hUP hu₀)
    linarith [norm_nonneg u₀]
  -- Define the explicit homeomorphism Ψ : openStar C U ≃ₜ V
  let τfn : E n → ℝ := fun x => tauStar hK₁conv hK₁comp hK₁ne hδ (xD x) (xK x)
  let psiFun : E n → E n := fun x =>
    if t x = 1 then x else
      let u' := τfn x + (1 - τfn x) * t x
      (1 - u') • xK x + u' • xD x
  let psiInvFun : E n → E n := fun y =>
    if t y = 1 then y else
      let u := (t y - τfn y) / (1 - τfn y)
      (1 - u) • xK y + u • xD y
  have hpsi_maps : ∀ x ∈ openStar C U, psiFun x ∈ V := by
    intro x hxA
    have hxP : x ∈ P := hAsubP hxA
    have ht0 : 0 < t x := (hmemA_iff x hxP).mp hxA
    have ht1 : t x ≤ 1 := (ht_bounds x hxP).2.1
    by_cases heq1 : t x = 1
    · simp only [psiFun, heq1, ↓reduceIte]
      have hxK₁ : x ∈ K₁ := by
        have hK0 : ∀ Q ∈ Kset, w x Q = 0 := by
          have hsum0 : ∑ Q ∈ Kset, w x Q = 0 := by linarith [(ht_bounds x hxP).2.2]
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun Q _ => hw_nonneg x hxP Q)).mp hsum0
        have hxD : x = xD x := by
          simp only [xD, heq1, inv_one, one_smul]
          calc
            x = ∑ Q ∈ C, w x Q • p Q := (hw_comb_C x hxP).symm
            _ = ∑ Q ∈ D, w x Q • p Q + ∑ Q ∈ Kset, w x Q • p Q := by
                  rw [← hDK_union, Finset.sum_union hDK_disj]
            _ = ∑ Q ∈ D, w x Q • p Q := by
                  have h0 : ∑ Q ∈ Kset, w x Q • p Q = 0 :=
                    Finset.sum_eq_zero (fun Q hQ => by simp [hK0 Q hQ])
                  rw [h0, add_zero]
        rw [hxD]
        exact hxD_mem_K₁ x hxP ht0
      change Metric.infDist x K₁ < δ
      rw [(hK₁comp.isClosed.mem_iff_infDist_zero hK₁ne).mp hxK₁]
      exact hδ
    · have htlt1 : t x < 1 := lt_of_le_of_ne ht1 heq1
      simp only [psiFun, heq1, ↓reduceIte]
      have hxDK : xD x ∈ K₁ := hxD_mem_K₁ x hxP ht0
      have hxKfar : δ < Metric.infDist (xK x) K₁ := (hxK_mem_P_and_far x hxP htlt1).2
      obtain ⟨hτ0, hτ1, _⟩ := tauStar_spec hK₁conv hK₁comp hK₁ne hδ hxDK hxKfar
      set u' := τfn x + (1 - τfn x) * t x
      have hu'gt : τfn x < u' := by simp only [u']; nlinarith
      have hu'lt1 : u' < 1 := by simp only [u']; nlinarith
      exact (tauStar_lt_iff hK₁conv hK₁comp hK₁ne hδ hxDK hxKfar
        (by linarith) hu'lt1.le).mp hu'gt
  have hpsiInv_maps : ∀ y ∈ V, psiInvFun y ∈ openStar C U := by
    intro y hyV
    have hyA : y ∈ openStar C U := hVsubA hyV
    have hyP : y ∈ P := hAsubP hyA
    have ht0 : 0 < t y := (hmemA_iff y hyP).mp hyA
    have ht1 : t y ≤ 1 := (ht_bounds y hyP).2.1
    by_cases heq1 : t y = 1
    · simpa only [psiInvFun, heq1, ↓reduceIte] using hyA
    · have htlt1 : t y < 1 := lt_of_le_of_ne ht1 heq1
      simp only [psiInvFun, heq1, ↓reduceIte]
      have hyDK : xD y ∈ K₁ := hxD_mem_K₁ y hyP ht0
      have hyKfar : δ < Metric.infDist (xK y) K₁ := (hxK_mem_P_and_far y hyP htlt1).2
      obtain ⟨hτ0, hτ1, _⟩ := tauStar_spec hK₁conv hK₁comp hK₁ne hδ hyDK hyKfar
      have hty_gt : τfn y < t y := by
        refine (tauStar_lt_iff hK₁conv hK₁comp hK₁ne hδ hyDK hyKfar ht0.le ht1).mpr ?_
        rw [← hx_eq_join y hyP ht0 htlt1]
        exact hyV
      set u := (t y - τfn y) / (1 - τfn y)
      have hu0 : 0 < u := div_pos (by linarith) (by linarith)
      have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      obtain ⟨hzP, htz, _, _⟩ := hray_inv y hyP ht0 htlt1 u hu0 hu1
      exact (hmemA_iff _ hzP).mpr (by linarith)
  have hpsi_left : ∀ x ∈ openStar C U, psiInvFun (psiFun x) = x := by
    intro x hxA
    have hxP : x ∈ P := hAsubP hxA
    have ht0 : 0 < t x := (hmemA_iff x hxP).mp hxA
    have ht1 : t x ≤ 1 := (ht_bounds x hxP).2.1
    by_cases heq1 : t x = 1
    · simp [psiFun, psiInvFun, heq1]
    · have htlt1 : t x < 1 := lt_of_le_of_ne ht1 heq1
      have hxDK : xD x ∈ K₁ := hxD_mem_K₁ x hxP ht0
      have hxKfar : δ < Metric.infDist (xK x) K₁ := (hxK_mem_P_and_far x hxP htlt1).2
      obtain ⟨hτ0, hτ1, _⟩ := tauStar_spec hK₁conv hK₁comp hK₁ne hδ hxDK hxKfar
      set u' := τfn x + (1 - τfn x) * t x
      set z := (1 - u') • xK x + u' • xD x
      have hu'0 : 0 < u' := by simp only [u']; nlinarith
      have hu'1 : u' < 1 := by simp only [u']; nlinarith
      obtain ⟨_, htz, hxDz, hxKz⟩ := hray_inv x hxP ht0 htlt1 u' hu'0 hu'1
      change t z = u' at htz
      change xD z = xD x at hxDz
      change xK z = xK x at hxKz
      have hτz : τfn z = τfn x := by
        simp only [τfn, hxDz, hxKz]
      have hpsi_eq : psiFun x = z := by
        simp only [psiFun, heq1, ↓reduceIte, u', z]
      have hu_eq : (u' - τfn x) / (1 - τfn x) = t x := by
        have h1τ : 1 - τfn x ≠ 0 := by linarith
        simp only [u']; field_simp [h1τ]; ring
      rw [hpsi_eq]
      simp only [psiInvFun, htz, hu'1.ne, ↓reduceIte, hτz, hxDz, hxKz, hu_eq]
      exact (hx_eq_join x hxP ht0 htlt1).symm
  have hpsi_right : ∀ y ∈ V, psiFun (psiInvFun y) = y := by
    intro y hyV
    have hyA : y ∈ openStar C U := hVsubA hyV
    have hyP : y ∈ P := hAsubP hyA
    have ht0 : 0 < t y := (hmemA_iff y hyP).mp hyA
    have ht1 : t y ≤ 1 := (ht_bounds y hyP).2.1
    by_cases heq1 : t y = 1
    · simp [psiFun, psiInvFun, heq1]
    · have htlt1 : t y < 1 := lt_of_le_of_ne ht1 heq1
      have hyDK : xD y ∈ K₁ := hxD_mem_K₁ y hyP ht0
      have hyKfar : δ < Metric.infDist (xK y) K₁ := (hxK_mem_P_and_far y hyP htlt1).2
      obtain ⟨hτ0, hτ1, _⟩ := tauStar_spec hK₁conv hK₁comp hK₁ne hδ hyDK hyKfar
      have hty_gt : τfn y < t y := by
        refine (tauStar_lt_iff hK₁conv hK₁comp hK₁ne hδ hyDK hyKfar ht0.le ht1).mpr ?_
        rw [← hx_eq_join y hyP ht0 htlt1]
        exact hyV
      set u := (t y - τfn y) / (1 - τfn y)
      set z := (1 - u) • xK y + u • xD y
      have hu0 : 0 < u := div_pos (by linarith) (by linarith)
      have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      obtain ⟨_, htz, hxDz, hxKz⟩ := hray_inv y hyP ht0 htlt1 u hu0 hu1
      change t z = u at htz
      change xD z = xD y at hxDz
      change xK z = xK y at hxKz
      have hτz : τfn z = τfn y := by
        simp only [τfn, hxDz, hxKz]
      have hpsiInv_eq : psiInvFun y = z := by
        simp only [psiInvFun, heq1, ↓reduceIte, u, z]
      have hu'_eq : τfn y + (1 - τfn y) * u = t y := by
        have h1τ : 1 - τfn y ≠ 0 := by linarith
        simp only [u]; field_simp [h1τ]; ring
      rw [hpsiInv_eq]
      simp only [psiFun, htz, hu1.ne, ↓reduceIte, hτz, hxDz, hxKz, hu'_eq]
      exact (hx_eq_join y hyP ht0 htlt1).symm
  -- Continuity of xD, xK, τfn on {x ∈ P | 0 < t x < 1}
  set S_mid : Set (E n) := {x ∈ P | 0 < t x ∧ t x < 1}
  have hxD_cont : ContinuousOn xD S_mid := by
    have h1 : ContinuousOn t S_mid := ht_cont.mono (fun _ h => h.1)
    have h2 : ContinuousOn (fun x => ∑ Q ∈ D, w x Q • p Q) S_mid :=
      continuousOn_finsetSum D (fun Q _ =>
        ((continuousOn_baryW hC hp_int Q).mono (fun _ h => h.1)).smul continuousOn_const)
    exact (h1.inv₀ (fun _ h => h.2.1.ne')).smul h2
  have hxK_cont : ContinuousOn xK S_mid := by
    have h1 : ContinuousOn (fun x => 1 - t x) S_mid :=
      continuousOn_const.sub (ht_cont.mono (fun _ h => h.1))
    have h2 : ContinuousOn (fun x => ∑ Q ∈ Kset, w x Q • p Q) S_mid :=
      continuousOn_finsetSum Kset (fun Q _ =>
        ((continuousOn_baryW hC hp_int Q).mono (fun _ h => h.1)).smul continuousOn_const)
    exact (h1.inv₀ (fun _ h => by linarith [h.2.2])).smul h2
  have hτ_cont : ContinuousOn τfn S_mid := by
    have hpair : ContinuousOn (fun x => (xD x, xK x)) S_mid := hxD_cont.prodMk hxK_cont
    refine (continuousOn_tauStar hK₁conv hK₁comp hK₁ne hδ).comp hpair (fun x hx => ?_)
    exact ⟨hxD_mem_K₁ x hx.1 hx.2.1, (hxK_mem_P_and_far x hx.1 hx.2.2).2⟩
  -- Continuity of psiFun on openStar C U
  have hpsi_cont : ContinuousOn psiFun (openStar C U) := by
    intro x₀ hx₀A
    have hx₀P : x₀ ∈ P := hAsubP hx₀A
    have ht₀0 : 0 < t x₀ := (hmemA_iff x₀ hx₀P).mp hx₀A
    have ht₀1 : t x₀ ≤ 1 := (ht_bounds x₀ hx₀P).2.1
    by_cases heq1 : t x₀ = 1
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have h1 : ContinuousWithinAt t (openStar C U) x₀ :=
        (ht_cont.mono hAsubP) x₀ hx₀A
      rw [Metric.continuousWithinAt_iff] at h1
      obtain ⟨r₁, hr₁, hball₁⟩ := h1 (ε / (4 * R_P)) (by positivity)
      refine ⟨min r₁ (ε / 2), lt_min hr₁ (half_pos hε), fun x hxA hdist => ?_⟩
      have hxP : x ∈ P := hAsubP hxA
      have ht0 : 0 < t x := (hmemA_iff x hxP).mp hxA
      have ht1 : t x ≤ 1 := (ht_bounds x hxP).2.1
      have hdx₀ : dist x x₀ < ε / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
      have hdt : |t x - 1| < ε / (4 * R_P) := by
        simpa [Real.dist_eq, heq1] using hball₁ hxA (lt_of_lt_of_le hdist (min_le_left _ _))
      have h1tx : 1 - t x < ε / (4 * R_P) := by
        have := (abs_lt.mp hdt).1; linarith
      have hpsi_diff : dist (psiFun x) x ≤ (1 - t x) * (2 * R_P) := by
        by_cases hxeq1 : t x = 1
        · simp [psiFun, hxeq1]
        · have htlt1 : t x < 1 := lt_of_le_of_ne ht1 hxeq1
          have hxDK : xD x ∈ K₁ := hxD_mem_K₁ x hxP ht0
          obtain ⟨hxKP, hxKfar⟩ := hxK_mem_P_and_far x hxP htlt1
          have hxDP : xD x ∈ P := hUP (hK₁subU hxDK)
          obtain ⟨hτ0, hτ1, _⟩ := tauStar_spec hK₁conv hK₁comp hK₁ne hδ hxDK hxKfar
          have hrew : psiFun x - x = (τfn x * (1 - t x)) • (xD x - xK x) := by
            simp only [psiFun, hxeq1, ↓reduceIte]
            conv_lhs => arg 2; rw [hx_eq_join x hxP ht0 htlt1]
            module
          rw [dist_eq_norm, hrew, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hτ0.le (by linarith))]
          calc
            τfn x * (1 - t x) * ‖xD x - xK x‖
                ≤ 1 * (1 - t x) * (2 * R_P) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hτ1.le (by linarith))
                    (hdiamP _ hxDP _ hxKP) (norm_nonneg _) (by linarith)
            _ = (1 - t x) * (2 * R_P) := by ring
      have hpsi_x₀ : psiFun x₀ = x₀ := by simp [psiFun, heq1]
      rw [hpsi_x₀]
      calc
        dist (psiFun x) x₀ ≤ dist (psiFun x) x + dist x x₀ := dist_triangle _ _ _
        _ ≤ (1 - t x) * (2 * R_P) + dist x x₀ := by linarith [hpsi_diff]
        _ < (ε / (4 * R_P)) * (2 * R_P) + ε / 2 :=
            add_lt_add (mul_lt_mul_of_pos_right h1tx (by positivity)) hdx₀
        _ = ε := by field_simp [hRP_pos.ne']; ring
    · have ht₀lt1 : t x₀ < 1 := lt_of_le_of_ne ht₀1 heq1
      have ht_at : ContinuousWithinAt t (openStar C U) x₀ := (ht_cont.mono hAsubP) x₀ hx₀A
      have hev_lt1 : ∀ᶠ x in 𝓝[openStar C U] x₀, t x < 1 := ht_at.eventually (Iio_mem_nhds ht₀lt1)
      have hcont_mid : ContinuousWithinAt (fun x =>
          let u' := τfn x + (1 - τfn x) * t x
          (1 - u') • xK x + u' • xD x) S_mid x₀ := by
        have h1 : ContinuousWithinAt t S_mid x₀ := ht_cont.mono (fun _ h => h.1) x₀ ⟨hx₀P, ht₀0, ht₀lt1⟩
        have h2 : ContinuousWithinAt τfn S_mid x₀ := hτ_cont x₀ ⟨hx₀P, ht₀0, ht₀lt1⟩
        have h3 : ContinuousWithinAt xK S_mid x₀ := hxK_cont x₀ ⟨hx₀P, ht₀0, ht₀lt1⟩
        have h4 : ContinuousWithinAt xD S_mid x₀ := hxD_cont x₀ ⟨hx₀P, ht₀0, ht₀lt1⟩
        have hu' : ContinuousWithinAt (fun x => τfn x + (1 - τfn x) * t x) S_mid x₀ :=
          h2.add ((continuousWithinAt_const.sub h2).mul h1)
        exact ((continuousWithinAt_const.sub hu').smul h3).add (hu'.smul h4)
      have hsub_ev : ∀ᶠ x in 𝓝[openStar C U] x₀, x ∈ S_mid := by
        filter_upwards [hev_lt1, self_mem_nhdsWithin] with x hlt hxA
        have hxP := hAsubP hxA
        exact ⟨hxP, (hmemA_iff x hxP).mp hxA, hlt⟩
      have hcont_A : ContinuousWithinAt (fun x =>
          let u' := τfn x + (1 - τfn x) * t x
          (1 - u') • xK x + u' • xD x) (openStar C U) x₀ := by
        rw [ContinuousWithinAt] at hcont_mid ⊢
        exact hcont_mid.mono_left (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hsub_ev))
      refine hcont_A.congr_of_eventuallyEq ?_ (by simp [psiFun, heq1])
      filter_upwards [hev_lt1] with x hlt
      simp [psiFun, hlt.ne]
  -- Continuity of psiInvFun on V
  have hpsiInv_cont : ContinuousOn psiInvFun V := by
    intro y₀ hy₀V
    have hy₀A : y₀ ∈ openStar C U := hVsubA hy₀V
    have hy₀P : y₀ ∈ P := hAsubP hy₀A
    have ht₀0 : 0 < t y₀ := (hmemA_iff y₀ hy₀P).mp hy₀A
    have ht₀1 : t y₀ ≤ 1 := (ht_bounds y₀ hy₀P).2.1
    by_cases heq1 : t y₀ = 1
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have h1 : ContinuousWithinAt t V y₀ := (ht_cont.mono (hVsubA.trans hAsubP)) y₀ hy₀V
      rw [Metric.continuousWithinAt_iff] at h1
      set C_lip : ℝ := (2 * R_P) ^ 2 / δ
      have hClip_pos : 0 < C_lip := by positivity
      obtain ⟨r₁, hr₁, hball₁⟩ := h1 (ε / (2 * C_lip)) (by positivity)
      refine ⟨min r₁ (ε / 2), lt_min hr₁ (half_pos hε), fun y hyV hdist => ?_⟩
      have hyA : y ∈ openStar C U := hVsubA hyV
      have hyP : y ∈ P := hAsubP hyA
      have ht0 : 0 < t y := (hmemA_iff y hyP).mp hyA
      have ht1 : t y ≤ 1 := (ht_bounds y hyP).2.1
      have hdy₀ : dist y y₀ < ε / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
      have hdt : |t y - 1| < ε / (2 * C_lip) := by
        simpa [Real.dist_eq, heq1] using hball₁ hyV (lt_of_lt_of_le hdist (min_le_left _ _))
      have h1ty : 1 - t y < ε / (2 * C_lip) := by
        have := (abs_lt.mp hdt).1; linarith
      have hdiff : dist (psiInvFun y) y ≤ (1 - t y) * C_lip := by
        by_cases hyeq1 : t y = 1
        · simp [psiInvFun, hyeq1]
        · have htlt1 : t y < 1 := lt_of_le_of_ne ht1 hyeq1
          have hyDK : xD y ∈ K₁ := hxD_mem_K₁ y hyP ht0
          obtain ⟨hyKP, hyKfar⟩ := hxK_mem_P_and_far y hyP htlt1
          have hyDP : xD y ∈ P := hUP (hK₁subU hyDK)
          obtain ⟨hτ0, hτ1, _⟩ := tauStar_spec hK₁conv hK₁comp hK₁ne hδ hyDK hyKfar
          have h1τ_pos : 0 < 1 - τfn y := by linarith
          have hrew : psiInvFun y - y = -(τfn y * (1 - t y) / (1 - τfn y)) • (xD y - xK y) := by
            simp only [psiInvFun, hyeq1, ↓reduceIte]
            conv_lhs => arg 2; rw [hx_eq_join y hyP ht0 htlt1]
            have h1 : (1 - (t y - τfn y) / (1 - τfn y)) - (1 - t y) = τfn y * (1 - t y) / (1 - τfn y) := by
              field_simp [h1τ_pos.ne']; ring
            have h2 : (t y - τfn y) / (1 - τfn y) - t y = -(τfn y * (1 - t y) / (1 - τfn y)) := by
              field_simp [h1τ_pos.ne']; ring
            rw [add_sub_add_comm, ← sub_smul, ← sub_smul, h1, h2]
            module
          have hbound_denom := one_sub_tauStar_mul_norm_ge hK₁conv hK₁comp hK₁ne hδ hyDK hyKfar
          have hnorm_le : ‖xD y - xK y‖ ≤ 2 * R_P := hdiamP _ hyDP _ hyKP
          have h1τ_ge : δ / (2 * R_P) ≤ 1 - τfn y := by
            rw [div_le_iff₀ (by positivity)]
            exact le_trans hbound_denom (mul_le_mul_of_nonneg_left hnorm_le h1τ_pos.le)
          have hcoeff_le : τfn y * (1 - t y) / (1 - τfn y) ≤ (1 - t y) * (2 * R_P / δ) := by
            rw [div_le_iff₀ h1τ_pos]
            calc
              τfn y * (1 - t y) ≤ 1 * (1 - t y) := mul_le_mul_of_nonneg_right hτ1.le (by linarith)
              _ = (1 - t y) * (2 * R_P / δ) * (δ / (2 * R_P)) := by
                    field_simp [hδ.ne', hRP_pos.ne']
              _ ≤ (1 - t y) * (2 * R_P / δ) * (1 - τfn y) :=
                    mul_le_mul_of_nonneg_left h1τ_ge (by positivity)
          rw [dist_eq_norm, hrew, norm_smul, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (div_nonneg (mul_nonneg hτ0.le (by linarith)) h1τ_pos.le)]
          calc
            τfn y * (1 - t y) / (1 - τfn y) * ‖xD y - xK y‖
                ≤ ((1 - t y) * (2 * R_P / δ)) * (2 * R_P) :=
                  mul_le_mul hcoeff_le hnorm_le (norm_nonneg _) (by positivity)
            _ = (1 - t y) * C_lip := by simp only [C_lip]; ring
      have hpsi_y₀ : psiInvFun y₀ = y₀ := by simp [psiInvFun, heq1]
      rw [hpsi_y₀]
      calc
        dist (psiInvFun y) y₀ ≤ dist (psiInvFun y) y + dist y y₀ := dist_triangle _ _ _
        _ ≤ (1 - t y) * C_lip + dist y y₀ := by linarith [hdiff]
        _ < (ε / (2 * C_lip)) * C_lip + ε / 2 :=
            add_lt_add (mul_lt_mul_of_pos_right h1ty hClip_pos) hdy₀
        _ = ε := by field_simp [hClip_pos.ne']; ring
    · have ht₀lt1 : t y₀ < 1 := lt_of_le_of_ne ht₀1 heq1
      have ht_at : ContinuousWithinAt t V y₀ := (ht_cont.mono (hVsubA.trans hAsubP)) y₀ hy₀V
      have hev_lt1 : ∀ᶠ y in 𝓝[V] y₀, t y < 1 := ht_at.eventually (Iio_mem_nhds ht₀lt1)
      have h1τ₀ : 1 - τfn y₀ ≠ 0 := by
        have h1 := (tauStar_spec hK₁conv hK₁comp hK₁ne hδ (hxD_mem_K₁ y₀ hy₀P ht₀0)
          (hxK_mem_P_and_far y₀ hy₀P ht₀lt1).2).2.1
        linarith
      have hcont_mid : ContinuousWithinAt (fun y =>
          let u := (t y - τfn y) / (1 - τfn y)
          (1 - u) • xK y + u • xD y) S_mid y₀ := by
        have h1 : ContinuousWithinAt t S_mid y₀ := ht_cont.mono (fun _ h => h.1) y₀ ⟨hy₀P, ht₀0, ht₀lt1⟩
        have h2 : ContinuousWithinAt τfn S_mid y₀ := hτ_cont y₀ ⟨hy₀P, ht₀0, ht₀lt1⟩
        have h3 : ContinuousWithinAt xK S_mid y₀ := hxK_cont y₀ ⟨hy₀P, ht₀0, ht₀lt1⟩
        have h4 : ContinuousWithinAt xD S_mid y₀ := hxD_cont y₀ ⟨hy₀P, ht₀0, ht₀lt1⟩
        have hu : ContinuousWithinAt (fun y => (t y - τfn y) / (1 - τfn y)) S_mid y₀ :=
          (h1.sub h2).div (continuousWithinAt_const.sub h2) h1τ₀
        exact ((continuousWithinAt_const.sub hu).smul h3).add (hu.smul h4)
      have hsub_ev : ∀ᶠ y in 𝓝[V] y₀, y ∈ S_mid := by
        filter_upwards [hev_lt1, self_mem_nhdsWithin] with y hlt hyV
        have hyA := hVsubA hyV
        have hyP := hAsubP hyA
        exact ⟨hyP, (hmemA_iff y hyP).mp hyA, hlt⟩
      have hcont_V : ContinuousWithinAt (fun y =>
          let u := (t y - τfn y) / (1 - τfn y)
          (1 - u) • xK y + u • xD y) V y₀ := by
        rw [ContinuousWithinAt] at hcont_mid ⊢
        exact hcont_mid.mono_left (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hsub_ev))
      refine hcont_V.congr_of_eventuallyEq ?_ (by simp [psiInvFun, heq1])
      filter_upwards [hev_lt1] with y hlt
      simp [psiInvFun, hlt.ne]
  let hAV : openStar C U ≃ₜ V :=
    { toFun := fun x => ⟨psiFun x.1, hpsi_maps x.1 x.2⟩
      invFun := fun y => ⟨psiInvFun y.1, hpsiInv_maps y.1 y.2⟩
      left_inv := fun x => Subtype.ext (hpsi_left x.1 x.2)
      right_inv := fun y => Subtype.ext (hpsi_right y.1 y.2)
      continuous_toFun := Continuous.subtype_mk (hpsi_cont.comp_continuous continuous_subtype_val (fun x => x.2)) _
      continuous_invFun := Continuous.subtype_mk (hpsiInv_cont.comp_continuous continuous_subtype_val (fun y => y.2)) _ }
  obtain ⟨v₀, hv₀⟩ := id hK₁ne
  exact ⟨hAV.trans (homeo_sublevel_ball hK₁conv hK₁comp hK₁ne hδ hv₀)⟩

end MO420383Proof

theorem OMA.solution : type_of% @OMA.S_mo_420383.main :=
  fun _ P C U hP hPint hC hUopen hUconv hUne hUsub =>
    MO420383Proof.main_proof P C U hP hPint hC hUopen hUconv hUne hUsub
