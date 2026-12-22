import OMAReductions.R_mo_223642_R1_H2_R1

-- 步骤 mo-223642.R1.H2.R1.H1：凸多胞形顶点星刚性定理
-- 作者：@zlutao663939-hub

namespace StarRigidity

open Set OMA.S_mo_223642
open scoped Classical

/-- 多胞形条件：存在非空有限点集使其凸包等于 P。 -/
def IsPolytope {d : ℕ} (P : Set (Space d)) : Prop :=
  ∃ S : Finset (Space d), S.Nonempty ∧ P = convexHull ℝ (S : Set (Space d))

lemma IsPolytope.isCompact {d : ℕ} {P : Set (Space d)} (hP : IsPolytope P) : IsCompact P := by
  obtain ⟨S, _, rfl⟩ := hP
  exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) S.finite_toSet

lemma IsPolytope.convex {d : ℕ} {P : Set (Space d)} (hP : IsPolytope P) : Convex ℝ P := by
  obtain ⟨S, _, rfl⟩ := hP
  exact convex_convexHull ℝ _

lemma IsPolytope.nonempty {d : ℕ} {P : Set (Space d)} (hP : IsPolytope P) : P.Nonempty := by
  obtain ⟨S, ⟨x, hx⟩, rfl⟩ := hP
  exact ⟨x, subset_convexHull ℝ _ hx⟩

lemma IsPolytope.finite_extremePoints {d : ℕ} {P : Set (Space d)} (hP : IsPolytope P) :
    (P.extremePoints ℝ).Finite := by
  obtain ⟨S, _, rfl⟩ := hP
  exact S.finite_toSet.subset extremePoints_convexHull_subset

lemma IsPolytope.eq_convexHull_extremePoints {d : ℕ} {P : Set (Space d)} (hP : IsPolytope P) :
    P = convexHull ℝ (P.extremePoints ℝ) := by
  have hcl := closure_convexHull_extremePoints hP.isCompact hP.convex
  have hcomp : IsCompact (convexHull ℝ (P.extremePoints ℝ)) :=
    Set.Finite.isCompact_convexHull (𝕜 := ℝ) hP.finite_extremePoints
  rw [hcomp.isClosed.closure_eq] at hcl
  exact hcl.symm

lemma IsPolytope.nonempty_extremePoints {d : ℕ} {P : Set (Space d)} (hP : IsPolytope P) :
    (P.extremePoints ℝ).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hP' := hP.eq_convexHull_extremePoints
  rw [h, convexHull_empty] at hP'
  exact Set.Nonempty.ne_empty hP.nonempty hP'

/-- 线性泛函在凸包上保持上界。 -/
lemma convexHull_le_of_forall_le {d : ℕ} {T : Set (Space d)} {l : Space d →L[ℝ] ℝ} {M : ℝ}
    (hM : ∀ v ∈ T, l v ≤ M) : ∀ x ∈ convexHull ℝ T, l x ≤ M := by
  have hconv : Convex ℝ {x : Space d | l x ≤ M} := by
    intro x hx y hy a b ha hb hab
    change l (a • x + b • y) ≤ M
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hx' : l x ≤ M := hx
    have hy' : l y ≤ M := hy
    have h1 : a * l x ≤ a * M := mul_le_mul_of_nonneg_left hx' ha
    have h2 : b * l y ≤ b * M := mul_le_mul_of_nonneg_left hy' hb
    calc a * l x + b * l y ≤ a * M + b * M := add_le_add h1 h2
      _ = (a + b) * M := by ring
      _ = M := by rw [hab, one_mul]
  exact convexHull_min hM hconv

/-- 若凸包中的点达到线性泛函的最大值，则它落于取最大值的生成元子集的凸包中。 -/
lemma mem_convexHull_of_max {d : ℕ} {T : Set (Space d)} {l : Space d →L[ℝ] ℝ} {M : ℝ}
    (hM : ∀ v ∈ T, l v ≤ M) {x : Space d} (hx : x ∈ convexHull ℝ T) (hlx : l x = M) :
    x ∈ convexHull ℝ {v ∈ T | l v = M} := by
  rw [convexHull_eq] at hx
  obtain ⟨ι, t, w, z, hw0, hw1, hzT, rfl⟩ := hx
  let t' := t.filter (fun i => 0 < w i)
  have hsum_eq : ∑ i ∈ t', w i = 1 := by
    rw [← hw1]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hit hit'
    simp only [t', Finset.mem_filter, not_and, not_lt] at hit'
    exact le_antisymm (hit' hit) (hw0 i hit)
  have hcm_eq : t.centerMass w z = t'.centerMass w z := by
    simp only [Finset.centerMass, hw1, hsum_eq, inv_one, one_smul]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hit hit'
    simp only [t', Finset.mem_filter, not_and, not_lt] at hit'
    have hwi : w i = 0 := le_antisymm (hit' hit) (hw0 i hit)
    simp [hwi]
  rw [hcm_eq] at hlx ⊢
  have hdiff_sum : ∑ i ∈ t', w i * (M - l (z i)) = 0 := by
    have h1 : ∑ i ∈ t', w i * (M - l (z i)) =
        (∑ i ∈ t', w i) * M - ∑ i ∈ t', w i * l (z i) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1, hsum_eq, one_mul]
    have h2 : l (t'.centerMass w z) = ∑ i ∈ t', w i * l (z i) := by
      simp only [Finset.centerMass, hsum_eq, inv_one, one_smul, map_sum, map_smul, smul_eq_mul]
    linarith
  have hterm_nn : ∀ i ∈ t', 0 ≤ w i * (M - l (z i)) := by
    intro i hi
    have hwi : 0 < w i := (Finset.mem_filter.mp hi).2
    have hzi : z i ∈ T := hzT i (Finset.mem_filter.mp hi).1
    exact mul_nonneg (le_of_lt hwi) (sub_nonneg.mpr (hM _ hzi))
  have hall_max : ∀ i ∈ t', l (z i) = M := by
    intro i hi
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff_sum i hi
    have hwi : w i ≠ 0 := ne_of_gt (Finset.mem_filter.mp hi).2
    rcases mul_eq_zero.mp h0 with hwz | hsub
    · exact (hwi hwz).elim
    · linarith
  exact Finset.centerMass_mem_convexHull t' (fun i hi => le_of_lt (Finset.mem_filter.mp hi).2)
    (hsum_eq.symm ▸ zero_lt_one) (fun i hi => ⟨hzT i (Finset.mem_filter.mp hi).1, hall_max i hi⟩)

/-- 极点不能落在其余极点的凸包中。 -/
lemma IsPolytope.notMem_convexHull_diff {d : ℕ} {P : Set (Space d)} (hP : IsPolytope P)
    {u : Space d} (hu : u ∈ P.extremePoints ℝ) :
    u ∉ convexHull ℝ (P.extremePoints ℝ \ {u}) := by
  intro hmem
  rw [convexHull_eq] at hmem
  obtain ⟨ι, t, w, z, hw0, hw1, hz, hu_eq⟩ := hmem
  let t' := t.filter (fun i => 0 < w i)
  have hsum : ∑ i ∈ t', w i = 1 := by
    rw [← hw1]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hit hit'
    simp only [t', Finset.mem_filter, not_and, not_lt] at hit'
    exact le_antisymm (hit' hit) (hw0 i hit)
  have hcm : t'.centerMass w z = u := by
    rw [← hu_eq]
    simp only [Finset.centerMass, hw1, hsum, inv_one, one_smul]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hit hit'
    simp only [t', Finset.mem_filter, not_and, not_lt] at hit'
    have hwi : w i = 0 := le_antisymm (hit' hit) (hw0 i hit)
    simp [hwi]
  have ht'_ne : t'.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hsum
    linarith
  obtain ⟨i₀, hi₀⟩ := ht'_ne
  have hwi₀_pos : 0 < w i₀ := (Finset.mem_filter.mp hi₀).2
  have hzi₀ : z i₀ ∈ P.extremePoints ℝ \ {u} := hz i₀ (Finset.mem_filter.mp hi₀).1
  have hsum_erase : ∑ i ∈ t'.erase i₀, w i = 1 - w i₀ := by
    have := Finset.add_sum_erase t' w hi₀
    linarith
  by_cases h1 : w i₀ = 1
  · have hrest0 : ∑ i ∈ t'.erase i₀, w i = 0 := by linarith
    have ht'_sub : t' = {i₀} := by
      ext i
      constructor
      · intro hi
        by_contra hne
        simp only [Finset.mem_singleton] at hne
        have hi_er : i ∈ t'.erase i₀ := Finset.mem_erase.mpr ⟨hne, hi⟩
        have hwi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj =>
          le_of_lt (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2)).mp hrest0 i hi_er
        exact (ne_of_gt (Finset.mem_filter.mp hi).2) hwi0
      · intro hi
        rw [Finset.mem_singleton.mp hi]
        exact hi₀
    rw [ht'_sub] at hcm
    simp only [Finset.centerMass, Finset.sum_singleton, h1, inv_one, one_smul] at hcm
    exact hzi₀.2 hcm
  · have hwi₀_lt : w i₀ < 1 := by
      have hle : w i₀ ≤ ∑ i ∈ t', w i :=
        Finset.single_le_sum (fun i hi => le_of_lt (Finset.mem_filter.mp hi).2) hi₀
      rw [hsum] at hle
      exact lt_of_le_of_ne hle h1
    set b : ℝ := 1 - w i₀
    have hb_pos : 0 < b := sub_pos.mpr hwi₀_lt
    let y : Space d := (t'.erase i₀).centerMass (fun i => w i / b) z
    have hy_sum : ∑ i ∈ t'.erase i₀, w i / b = 1 := by
      rw [← Finset.sum_div, hsum_erase, div_self (ne_of_gt hb_pos)]
    have hy_mem : y ∈ P := by
      have hcm_y : y ∈ convexHull ℝ (P.extremePoints ℝ \ {u}) :=
        Finset.centerMass_mem_convexHull (t'.erase i₀)
          (fun i hi => div_nonneg (le_of_lt (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2)
            (le_of_lt hb_pos))
          (hy_sum.symm ▸ zero_lt_one)
          (fun i hi => hz i (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).1)
      have hsub : convexHull ℝ (P.extremePoints ℝ \ {u}) ⊆ P := by
        calc convexHull ℝ (P.extremePoints ℝ \ {u})
            ⊆ convexHull ℝ (P.extremePoints ℝ) := convexHull_mono Set.sdiff_subset
          _ = P := hP.eq_convexHull_extremePoints.symm
      exact hsub hcm_y
    have hu_comb : w i₀ • z i₀ + b • y = u := by
      rw [← hcm]
      simp only [y, Finset.centerMass, hsum, hy_sum, inv_one, one_smul]
      rw [← Finset.add_sum_erase t' (fun i => w i • z i) hi₀]
      congr 1
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_div_cancel₀ _ (ne_of_gt hb_pos)]
    have hseg : u ∈ openSegment ℝ (z i₀) y :=
      ⟨w i₀, b, hwi₀_pos, hb_pos, by dsimp [b]; ring, hu_comb⟩
    have heq := (mem_extremePoints_iff_left.mp hu).2 (z i₀) (extremePoints_subset hzi₀.1) y hy_mem hseg
    exact hzi₀.2 heq

/-- 多胞形的每个极点都可以被连续线性泛函严格暴露。 -/
lemma IsPolytope.exists_functional_exposing_vertex {d : ℕ} {P : Set (Space d)} (hP : IsPolytope P)
    {u : Space d} (hu : u ∈ P.extremePoints ℝ) :
    ∃ l : Space d →L[ℝ] ℝ, ∀ v ∈ P.extremePoints ℝ, v ≠ u → l v < l u := by
  by_cases hempty : (P.extremePoints ℝ \ {u}) = ∅
  · refine ⟨0, fun v hv hne => ?_⟩
    have : v ∈ P.extremePoints ℝ \ {u} := ⟨hv, hne⟩
    rw [hempty] at this
    exact this.elim
  · set K := convexHull ℝ (P.extremePoints ℝ \ {u})
    have hK_fin : (P.extremePoints ℝ \ {u}).Finite := hP.finite_extremePoints.sdiff
    have hK_closed : IsClosed K := (Set.Finite.isCompact_convexHull (𝕜 := ℝ) hK_fin).isClosed
    have hK_conv : Convex ℝ K := convex_convexHull ℝ _
    have hu_not : u ∉ K := hP.notMem_convexHull_diff hu
    obtain ⟨l, t, hlt, hgt⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hu_not
    refine ⟨l, fun v hv hne => ?_⟩
    have hvK : v ∈ K := subset_convexHull ℝ _ ⟨hv, hne⟩
    exact (hlt v hvK).trans hgt

/-- 每个顶点单点集都是暴露面顶点集。 -/
lemma IsPolytope.isFaceVertexSet_singleton {d : ℕ} {P : Set (Space d)} (hP : IsPolytope P)
    (u : P.extremePoints ℝ) : IsFaceVertexSet P ({u} : Set (P.extremePoints ℝ)) := by
  obtain ⟨l, hl⟩ := hP.exists_functional_exposing_vertex u.property
  refine ⟨{u.val}, ?_, ?_⟩
  · intro _
    refine ⟨l, ?_⟩
    ext x
    constructor
    · rintro rfl
      refine ⟨extremePoints_subset u.property, fun y hy => ?_⟩
      rw [hP.eq_convexHull_extremePoints] at hy
      exact convexHull_le_of_forall_le (fun v hv => by
        by_cases hvu : v = u.val
        · rw [hvu]
        · exact le_of_lt (hl v hv hvu)) y hy
    · rintro ⟨hxP, hmax⟩
      have hl_le : ∀ v ∈ P.extremePoints ℝ, l v ≤ l u.val := fun v hv => by
        by_cases hvu : v = u.val
        · rw [hvu]
        · exact le_of_lt (hl v hv hvu)
      have hlx : l x = l u.val :=
        le_antisymm (convexHull_le_of_forall_le hl_le x (hP.eq_convexHull_extremePoints ▸ hxP))
          (hmax u.val (extremePoints_subset u.property))
      have hx_in := mem_convexHull_of_max hl_le (hP.eq_convexHull_extremePoints ▸ hxP) hlx
      have hset : {v ∈ P.extremePoints ℝ | l v = l u.val} = {u.val} := by
        ext v
        constructor
        · rintro ⟨hv, hlv⟩
          by_contra hne
          exact (ne_of_lt (hl v hv hne)) hlv
        · rintro rfl
          exact ⟨u.property, rfl⟩
      rw [hset, convexHull_singleton] at hx_in
      exact hx_in
  · ext v
    simp [Subtype.ext_iff]

/-- 非空暴露面仍是多胞形，且其极点恰为落在该面内的原多胞形极点。 -/
lemma IsPolytope.face_eq_convexHull {d : ℕ} {P F : Set (Space d)} (hP : IsPolytope P)
    (hF : IsExposed ℝ P F) (hFne : F.Nonempty) :
    F = convexHull ℝ (F ∩ P.extremePoints ℝ) ∧
    F.extremePoints ℝ = F ∩ P.extremePoints ℝ ∧
    IsPolytope F := by
  obtain ⟨l, hl⟩ := hF hFne
  obtain ⟨x₀, hx₀⟩ := hFne
  have hx₀' := hx₀
  rw [hl] at hx₀'
  set M := l x₀
  have hmax : ∀ v ∈ P.extremePoints ℝ, l v ≤ M := fun v hv =>
    hx₀'.2 v (extremePoints_subset hv)
  have hF_inter : {v ∈ P.extremePoints ℝ | l v = M} = F ∩ P.extremePoints ℝ := by
    ext v
    constructor
    · rintro ⟨hv, hlv⟩
      refine ⟨?_, hv⟩
      rw [hl]
      refine ⟨extremePoints_subset hv, fun y hy => ?_⟩
      rw [hlv]
      exact hx₀'.2 y hy
    · rintro ⟨hvF, hv⟩
      refine ⟨hv, ?_⟩
      rw [hl] at hvF
      exact le_antisymm (hx₀'.2 v hvF.1) (hvF.2 x₀ hx₀'.1)
  have hF_conv : F = convexHull ℝ (F ∩ P.extremePoints ℝ) := by
    apply Subset.antisymm
    · intro x hx
      have hx' := hx
      rw [hl] at hx'
      have hlx : l x = M := le_antisymm (hx₀'.2 x hx'.1) (hx'.2 x₀ hx₀'.1)
      have := mem_convexHull_of_max hmax (hP.eq_convexHull_extremePoints ▸ hx'.1) hlx
      rwa [hF_inter] at this
    · exact convexHull_min inter_subset_left (hF.convex hP.convex)
  have hF_ext : F.extremePoints ℝ = F ∩ P.extremePoints ℝ := by
    apply Subset.antisymm
    · have hsub : (convexHull ℝ (F ∩ P.extremePoints ℝ)).extremePoints ℝ ⊆ F ∩ P.extremePoints ℝ :=
        extremePoints_convexHull_subset
      rwa [← hF_conv] at hsub
    · rintro v ⟨hvF, hvP⟩
      refine ⟨hvF, fun x hx y hy hseg => ?_⟩
      exact (mem_extremePoints_iff_left.mp hvP).2 x (hF.subset hx) y (hF.subset hy) hseg
  have hfin : (F ∩ P.extremePoints ℝ).Finite := hP.finite_extremePoints.subset inter_subset_right
  have hne_ext : (F ∩ P.extremePoints ℝ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, convexHull_empty] at hF_conv
    exact Set.Nonempty.ne_empty ⟨x₀, hx₀⟩ hF_conv
  refine ⟨hF_conv, hF_ext, hfin.toFinset, ?_, ?_⟩
  · simpa using hne_ext
  · simpa using hF_conv

/-- 多胞形暴露面的暴露面仍是原多胞形的暴露面。 -/
lemma IsPolytope.isExposed_trans {d : ℕ} {P F G : Set (Space d)} (hP : IsPolytope P)
    (hF : IsExposed ℝ P F) (hG : IsExposed ℝ F G) : IsExposed ℝ P G := by
  intro hGne
  have hFne : F.Nonempty := hGne.mono hG.subset
  obtain ⟨φ, hφ⟩ := hF hFne
  obtain ⟨ψ, hψ⟩ := hG hGne
  obtain ⟨x₀, hx₀G⟩ := hGne
  have hx₀F : x₀ ∈ F := hG.subset hx₀G
  have hx₀P : x₀ ∈ P := hF.subset hx₀F
  have hφx₀ : ∀ y ∈ P, φ y ≤ φ x₀ := (hφ ▸ hx₀F).2
  have hψx₀ : ∀ y ∈ F, ψ y ≤ ψ x₀ := (hψ ▸ hx₀G).2
  set V := hP.finite_extremePoints.toFinset
  set Vout := V.filter (fun v => v ∉ F)
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ Vout, ε * (ψ v - ψ x₀) < φ x₀ - φ v := by
    by_cases hout : Vout.Nonempty
    · have hpos : ∀ v ∈ Vout, 0 < φ x₀ - φ v := by
        intro v hv
        have hvV : v ∈ P.extremePoints ℝ := by
          simpa [V] using (Finset.mem_filter.mp hv).1
        have hvnotF : v ∉ F := (Finset.mem_filter.mp hv).2
        have hle : φ v ≤ φ x₀ := hφx₀ v (extremePoints_subset hvV)
        have hne : φ v ≠ φ x₀ := by
          intro heq
          apply hvnotF
          rw [hφ]
          refine ⟨extremePoints_subset hvV, fun y hy => ?_⟩
          rw [heq]
          exact hφx₀ y hy
        linarith [lt_of_le_of_ne hle hne]
      set δ := Vout.inf' hout (fun v => φ x₀ - φ v)
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hout).mpr hpos
      set B := Vout.sup' hout (fun v => |ψ v - ψ x₀| + 1)
      have hB_pos : 0 < B := by
        obtain ⟨v₀, hv₀⟩ := hout
        have := Finset.le_sup' (f := fun v => |ψ v - ψ x₀| + 1) hv₀
        have : 0 < |ψ v₀ - ψ x₀| + 1 := by positivity
        linarith
      refine ⟨δ / (2 * B), by positivity, fun v hv => ?_⟩
      have h1 : δ ≤ φ x₀ - φ v := Finset.inf'_le _ hv
      have h2 : |ψ v - ψ x₀| + 1 ≤ B := Finset.le_sup' (f := fun v => |ψ v - ψ x₀| + 1) hv
      have h3 : ψ v - ψ x₀ ≤ B := by linarith [le_abs_self (ψ v - ψ x₀)]
      have h4 : δ / (2 * B) * (ψ v - ψ x₀) ≤ δ / 2 := by
        calc δ / (2 * B) * (ψ v - ψ x₀)
            ≤ δ / (2 * B) * B := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = δ / 2 := by field_simp
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hout
      exact ⟨1, zero_lt_one, fun v hv => by simp [hout] at hv⟩
  obtain ⟨ε, hε, hbound⟩ := hε_ex
  let l : Space d →L[ℝ] ℝ := φ + ε • ψ
  refine ⟨l, ?_⟩
  have hl_le_V : ∀ v ∈ P.extremePoints ℝ, l v ≤ l x₀ := by
    intro v hv
    by_cases hvF : v ∈ F
    · have h1 : φ v ≤ φ x₀ := hφx₀ v (extremePoints_subset hv)
      have h2 : ψ v ≤ ψ x₀ := hψx₀ v hvF
      change φ v + ε * ψ v ≤ φ x₀ + ε * ψ x₀
      nlinarith
    · have hvout : v ∈ Vout := Finset.mem_filter.mpr ⟨by simpa [V] using hv, hvF⟩
      have hb := hbound v hvout
      change φ v + ε * ψ v ≤ φ x₀ + ε * ψ x₀
      linarith
  have hl_le_P : ∀ y ∈ P, l y ≤ l x₀ := fun y hy =>
    convexHull_le_of_forall_le hl_le_V y (hP.eq_convexHull_extremePoints ▸ hy)
  ext x
  constructor
  · intro hxG
    have hxF : x ∈ F := hG.subset hxG
    have hxP : x ∈ P := hF.subset hxF
    have hφeq : φ x = φ x₀ := le_antisymm (hφx₀ x hxP) ((hφ ▸ hxF).2 x₀ hx₀P)
    have hψeq : ψ x = ψ x₀ := le_antisymm (hψx₀ x hxF) ((hψ ▸ hxG).2 x₀ hx₀F)
    have hleq : l x = l x₀ := by
      change φ x + ε * ψ x = φ x₀ + ε * ψ x₀
      rw [hφeq, hψeq]
    exact ⟨hxP, fun y hy => hleq.symm ▸ hl_le_P y hy⟩
  · rintro ⟨hxP, hxmax⟩
    have hlx : l x = l x₀ := le_antisymm (hl_le_P x hxP) (hxmax x₀ hx₀P)
    have hx_ch := mem_convexHull_of_max hl_le_V (hP.eq_convexHull_extremePoints ▸ hxP) hlx
    have hsubG : {v ∈ P.extremePoints ℝ | l v = l x₀} ⊆ G := by
      rintro v ⟨hv, hlv⟩
      have hvF : v ∈ F := by
        by_contra hvnotF
        have hvout : v ∈ Vout := Finset.mem_filter.mpr ⟨by simpa [V] using hv, hvnotF⟩
        have hb := hbound v hvout
        change φ v + ε * ψ v = φ x₀ + ε * ψ x₀ at hlv
        linarith
      have hφeq : φ v = φ x₀ := le_antisymm (hφx₀ v (extremePoints_subset hv)) ((hφ ▸ hvF).2 x₀ hx₀P)
      change φ v + ε * ψ v = φ x₀ + ε * ψ x₀ at hlv
      have hψeq : ψ v = ψ x₀ := by
        have : ε * (ψ v - ψ x₀) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · exact ((ne_of_gt hε) h0).elim
        · linarith
      rw [hψ]
      exact ⟨hvF, fun y hy => hψeq.symm ▸ hψx₀ y hy⟩
    exact convexHull_min hsubG (hG.convex (hF.convex hP.convex)) hx_ch

/-- 顶点截面（vertex figure）结构：封装在顶点 u 处用超平面 l(x)=c 截取的多胞形 Q 及其性质。 -/
structure VertexFigure {d : ℕ} (P : Set (Space d)) (u : P.extremePoints ℝ) where
  l : Space d →L[ℝ] ℝ
  c : ℝ
  hc_lt : c < l u.val
  hsep : ∀ v : P.extremePoints ℝ, v ≠ u → l v.val < c

/-- 当多胞形至少有 2 个顶点时，任意顶点 u 存在顶点截面参数。 -/
lemma exists_vertexFigure {d : ℕ} {P : Set (Space d)} (hP : IsPolytope P)
    (u : P.extremePoints ℝ) (h2 : ∃ v : P.extremePoints ℝ, v ≠ u) :
    Nonempty (VertexFigure P u) := by
  obtain ⟨l, hl⟩ := hP.exists_functional_exposing_vertex u.property
  set V := hP.finite_extremePoints.toFinset
  set V' := V.erase u.val
  have hV'_ne : V'.Nonempty := by
    obtain ⟨v, hvu⟩ := h2
    refine ⟨v.val, Finset.mem_erase.mpr ⟨fun h => hvu (Subtype.ext h), by simpa [V] using v.property⟩⟩
  set M := V'.sup' hV'_ne l
  have hM_lt : M < l u.val := by
    rw [Finset.sup'_lt_iff]
    intro v hv
    have hv' := Finset.mem_erase.mp hv
    exact hl v (by simpa [V] using hv'.2) hv'.1
  refine ⟨⟨l, (l u.val + M) / 2, by linarith, fun v hvu => ?_⟩⟩
  have hv_mem : v.val ∈ V' :=
    Finset.mem_erase.mpr ⟨fun h => hvu (Subtype.ext h), by simpa [V] using v.property⟩
  have hle : l v.val ≤ M := Finset.le_sup' (f := l) hv_mem
  linarith

namespace VertexFigure

variable {d : ℕ} {P : Set (Space d)} {u : P.extremePoints ℝ} (vf : VertexFigure P u)

/-- 截面集合 Q = P ∩ {x | l x = c}。 -/
def Q : Set (Space d) := {x ∈ P | vf.l x = vf.c}

/-- 从 u 射向 x 与超平面 l = c 的交点。 -/
noncomputable def proj (x : Space d) : Space d :=
  ((vf.l u.val - vf.c) / (vf.l u.val - vf.l x)) • x +
    ((vf.c - vf.l x) / (vf.l u.val - vf.l x)) • u.val

lemma l_proj {x : Space d} (hx : vf.l x < vf.c) : vf.l (vf.proj x) = vf.c := by
  have hden : vf.l u.val - vf.l x ≠ 0 := ne_of_gt (by linarith [vf.hc_lt])
  simp only [proj, map_add, map_smul, smul_eq_mul]
  field_simp [hden]
  ring

lemma proj_mem_Q (hP : IsPolytope P) {v : P.extremePoints ℝ} (hvu : v ≠ u) :
    vf.proj v.val ∈ vf.Q := by
  have hlv : vf.l v.val < vf.c := vf.hsep v hvu
  have hden : 0 < vf.l u.val - vf.l v.val := by linarith [vf.hc_lt]
  refine ⟨?_, vf.l_proj hlv⟩
  have ha : 0 ≤ (vf.l u.val - vf.c) / (vf.l u.val - vf.l v.val) :=
    div_nonneg (by linarith [vf.hc_lt]) (le_of_lt hden)
  have hb : 0 ≤ (vf.c - vf.l v.val) / (vf.l u.val - vf.l v.val) :=
    div_nonneg (by linarith) (le_of_lt hden)
  have hab : (vf.l u.val - vf.c) / (vf.l u.val - vf.l v.val) +
      (vf.c - vf.l v.val) / (vf.l u.val - vf.l v.val) = 1 := by
    field_simp [ne_of_gt hden]
    ring
  exact hP.convex (extremePoints_subset v.property) (extremePoints_subset u.property) ha hb hab

/-- 截面 Q 恰为所有其他顶点投影的凸包。 -/
lemma Q_eq_convexHull (hP : IsPolytope P) :
    vf.Q = convexHull ℝ (vf.proj '' (P.extremePoints ℝ \ {u.val})) := by
  apply Subset.antisymm
  · rintro x ⟨hxP, hlx⟩
    rw [hP.eq_convexHull_extremePoints, convexHull_eq] at hxP
    obtain ⟨ι, t, w, z, hw0, hw1, hzV, rfl⟩ := hxP
    let t' := t.filter (fun i => z i ≠ u.val)
    let s : ι → ℝ := fun i => w i * (vf.l u.val - vf.l (z i)) / (vf.l u.val - vf.c)
    have hnum_pos : 0 < vf.l u.val - vf.c := sub_pos.mpr vf.hc_lt
    have hs0 : ∀ i ∈ t', 0 ≤ s i := by
      intro i hi
      have hit := (Finset.mem_filter.mp hi).1
      have hne := (Finset.mem_filter.mp hi).2
      have hlv : vf.l (z i) < vf.c := vf.hsep ⟨z i, hzV i hit⟩ (fun h => hne (congrArg Subtype.val h))
      exact div_nonneg (mul_nonneg (hw0 i hit) (by linarith [vf.hc_lt])) (le_of_lt hnum_pos)
    have hsum_all : ∑ i ∈ t, w i * (vf.l u.val - vf.l (z i)) = vf.l u.val - vf.c := by
      have h1 : ∑ i ∈ t, w i * (vf.l u.val - vf.l (z i)) =
          (∑ i ∈ t, w i) * vf.l u.val - ∑ i ∈ t, w i * vf.l (z i) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hw1, one_mul]
      have h2 : vf.l (t.centerMass w z) = ∑ i ∈ t, w i * vf.l (z i) := by
        simp only [Finset.centerMass, hw1, inv_one, one_smul, map_sum, map_smul, smul_eq_mul]
      linarith
    have hsum_t' : ∑ i ∈ t', w i * (vf.l u.val - vf.l (z i)) = vf.l u.val - vf.c := by
      rw [← hsum_all]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hit hit'
      simp only [t', Finset.mem_filter, not_and, not_not] at hit'
      rw [hit' hit, sub_self, mul_zero]
    have hs1 : ∑ i ∈ t', s i = 1 := by
      simp only [s, ← Finset.sum_div, hsum_t', div_self (ne_of_gt hnum_pos)]
    have hcomb : t'.centerMass s (fun i => vf.proj (z i)) = t.centerMass w z := by
      simp only [Finset.centerMass, hw1, hs1, inv_one, one_smul]
      have hterm : ∀ i ∈ t', s i • vf.proj (z i) =
          w i • z i + (w i * (vf.c - vf.l (z i)) / (vf.l u.val - vf.c)) • u.val := by
        intro i hi
        have hit := (Finset.mem_filter.mp hi).1
        have hne := (Finset.mem_filter.mp hi).2
        have hlv : vf.l (z i) < vf.c := vf.hsep ⟨z i, hzV i hit⟩ (fun h => hne (congrArg Subtype.val h))
        have hden : vf.l u.val - vf.l (z i) ≠ 0 := ne_of_gt (by linarith [vf.hc_lt])
        have huc : vf.l u.val - vf.c ≠ 0 := ne_of_gt hnum_pos
        simp only [s, proj, smul_add, smul_smul]
        congr 1
        · congr 1; field_simp [hden, huc]
        · congr 1; field_simp [hden, huc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_smul]
      let tu := t.filter (fun i => z i = u.val)
      have htu_coeff : ∑ i ∈ t', w i * (vf.c - vf.l (z i)) / (vf.l u.val - vf.c) =
          ∑ i ∈ tu, w i := by
        have hdiff_all : ∑ i ∈ t, w i * (vf.c - vf.l (z i)) = 0 := by
          have h1 : ∑ i ∈ t, w i * (vf.c - vf.l (z i)) =
              (∑ i ∈ t, w i) * vf.c - ∑ i ∈ t, w i * vf.l (z i) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [h1, hw1, one_mul]
          have h2 : vf.l (t.centerMass w z) = ∑ i ∈ t, w i * vf.l (z i) := by
            simp only [Finset.centerMass, hw1, inv_one, one_smul, map_sum, map_smul, smul_eq_mul]
          linarith
        have hsplit := Finset.sum_filter_add_sum_filter_not t (fun i => z i = u.val)
          (fun i => w i * (vf.c - vf.l (z i)))
        change (∑ i ∈ tu, w i * (vf.c - vf.l (z i))) + ∑ i ∈ t', w i * (vf.c - vf.l (z i)) = _ at hsplit
        have htu_val : ∑ i ∈ tu, w i * (vf.c - vf.l (z i)) =
            (∑ i ∈ tu, w i) * (vf.c - vf.l u.val) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.mp hi).2]
        rw [htu_val, hdiff_all] at hsplit
        rw [← Finset.sum_div]
        have huc : vf.l u.val - vf.c ≠ 0 := ne_of_gt hnum_pos
        field_simp [huc]
        linarith
      rw [htu_coeff]
      have htu_sum : (∑ i ∈ tu, w i) • u.val = ∑ i ∈ tu, w i • z i := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.mp hi).2]
      rw [htu_sum, add_comm]
      exact Finset.sum_filter_add_sum_filter_not t (fun i => z i = u.val) (fun i => w i • z i)
    rw [← hcomb]
    exact Finset.centerMass_mem_convexHull t' hs0 (hs1.symm ▸ zero_lt_one)
      (fun i hi => ⟨z i, ⟨hzV i (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
  · apply convexHull_min
    · rintro _ ⟨v, ⟨hvP, hvu⟩, rfl⟩
      exact vf.proj_mem_Q hP (v := ⟨v, hvP⟩) (fun h => hvu (congrArg Subtype.val h))
    · intro x hx y hy a b ha hb hab
      refine ⟨hP.convex hx.1 hy.1 ha hb hab, ?_⟩
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx.2, hy.2, ← add_mul, hab, one_mul]

lemma Q_isPolytope (hP : IsPolytope P) (h2 : ∃ v : P.extremePoints ℝ, v ≠ u) :
    IsPolytope vf.Q := by
  have hfin : (vf.proj '' (P.extremePoints ℝ \ {u.val})).Finite :=
    (hP.finite_extremePoints.diff).image vf.proj
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · obtain ⟨v, hvu⟩ := h2
    refine ⟨vf.proj v.val, ?_⟩
    rw [Finite.mem_toFinset]
    exact ⟨v.val, ⟨v.property, fun h => hvu (Subtype.ext h)⟩, rfl⟩
  · rw [Finite.coe_toFinset]
    exact vf.Q_eq_convexHull hP

/-- 投影映射在其他顶点上单射。 -/
lemma injOn_proj : Set.InjOn vf.proj (P.extremePoints ℝ \ {u.val}) := by
  rintro v ⟨hvP, hvu⟩ w ⟨hwP, hwu⟩ heq
  have hlv : vf.l v < vf.c := vf.hsep ⟨v, hvP⟩ (fun h => hvu (congrArg Subtype.val h))
  have hlw : vf.l w < vf.c := vf.hsep ⟨w, hwP⟩ (fun h => hwu (congrArg Subtype.val h))
  have huc : 0 < vf.l u.val - vf.c := sub_pos.mpr vf.hc_lt
  set a := (vf.l u.val - vf.c) / (vf.l u.val - vf.l v)
  set b := (vf.l u.val - vf.c) / (vf.l u.val - vf.l w)
  have ha0 : 0 < a := div_pos huc (by linarith)
  have hb0 : 0 < b := div_pos huc (by linarith)
  have hproj_v : vf.proj v = a • v + (1 - a) • u.val := by
    simp only [proj, a]
    congr 2
    have hden : vf.l u.val - vf.l v ≠ 0 := ne_of_gt (by linarith)
    field_simp [hden]; ring
  have hproj_w : vf.proj w = b • w + (1 - b) • u.val := by
    simp only [proj, b]
    congr 2
    have hden : vf.l u.val - vf.l w ≠ 0 := ne_of_gt (by linarith)
    field_simp [hden]; ring
  rw [hproj_v, hproj_w] at heq
  rcases lt_trichotomy a b with hab | hab | hba
  · have hw_eq : (a / b) • v + (1 - a / b) • u.val = w := by
      have h1 : b • w = a • v + (b - a) • u.val := by
        have := congrArg (fun z => z - (1 - b) • u.val) heq
        rw [add_sub_cancel_right] at this
        rw [← this, add_sub_assoc, ← sub_smul]
        congr 2; ring
      have h2 := congrArg (fun z => b⁻¹ • z) h1
      rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hb0), one_smul, smul_add, smul_smul, smul_smul] at h2
      rw [h2]
      congr 1
      · congr 1; field_simp [ne_of_gt hb0]
      · congr 1; field_simp [ne_of_gt hb0]
    have hseg : w ∈ openSegment ℝ v u.val :=
      ⟨a / b, 1 - a / b, div_pos ha0 hb0, sub_pos.mpr ((div_lt_one hb0).mpr hab), by ring, hw_eq⟩
    have := (mem_extremePoints_iff_left.mp hwP).2 v (extremePoints_subset hvP) u.val
      (extremePoints_subset u.property) hseg
    exact this
  · rw [hab] at heq
    have hbv : b • v = b • w := add_right_cancel heq
    exact smul_right_injective (Space d) (ne_of_gt hb0) hbv
  · have hv_eq : (b / a) • w + (1 - b / a) • u.val = v := by
      have h1 : a • v = b • w + (a - b) • u.val := by
        have := congrArg (fun z => z - (1 - a) • u.val) heq
        rw [add_sub_cancel_right] at this
        rw [this, add_sub_assoc, ← sub_smul]
        congr 2; ring
      have h2 := congrArg (fun z => a⁻¹ • z) h1
      rw [smul_smul, inv_mul_cancel₀ (ne_of_gt ha0), one_smul, smul_add, smul_smul, smul_smul] at h2
      rw [h2]
      congr 1
      · congr 1; field_simp [ne_of_gt ha0]
      · congr 1; field_simp [ne_of_gt ha0]
    have hseg : v ∈ openSegment ℝ w u.val :=
      ⟨b / a, 1 - b / a, div_pos hb0 ha0, sub_pos.mpr ((div_lt_one ha0).mpr hba), by ring, hv_eq⟩
    have := (mem_extremePoints_iff_left.mp hvP).2 w (extremePoints_subset hwP) u.val
      (extremePoints_subset u.property) hseg
    exact this.symm

/-- 顶点截面的极点数严格小于原多胞形的极点数。 -/
lemma ncard_extremePoints_Q_lt (hP : IsPolytope P) :
    (vf.Q.extremePoints ℝ).ncard < (P.extremePoints ℝ).ncard := by
  have hsub : vf.Q.extremePoints ℝ ⊆ vf.proj '' (P.extremePoints ℝ \ {u.val}) := by
    rw [vf.Q_eq_convexHull hP]
    exact extremePoints_convexHull_subset
  have hfin_diff : (P.extremePoints ℝ \ {u.val}).Finite := hP.finite_extremePoints.diff
  have hle1 : (vf.Q.extremePoints ℝ).ncard ≤ (vf.proj '' (P.extremePoints ℝ \ {u.val})).ncard :=
    Set.ncard_le_ncard hsub (hfin_diff.image vf.proj)
  have hle2 : (vf.proj '' (P.extremePoints ℝ \ {u.val})).ncard ≤ (P.extremePoints ℝ \ {u.val}).ncard :=
    Set.ncard_image_le hfin_diff
  have hlt : (P.extremePoints ℝ \ {u.val}).ncard < (P.extremePoints ℝ).ncard := by
    apply Set.ncard_lt_ncard _ hP.finite_extremePoints
    refine ssubset_iff_subset_ne.mpr ⟨diff_subset, fun h => ?_⟩
    have : u.val ∈ P.extremePoints ℝ \ {u.val} := h.symm ▸ u.property
    exact this.2 rfl
  omega

/-- 正向面对应：P 中含 u 的暴露面与 Q 相交仍是 Q 的暴露面，且对其他顶点保持隶属关系。 -/
lemma exposed_inter_Q_of_poly (hP : IsPolytope P) {F : Set (Space d)} (hF : IsExposed ℝ P F)
    (huF : u.val ∈ F) :
    IsExposed ℝ vf.Q (F ∩ vf.Q) ∧
    ∀ v : P.extremePoints ℝ, v ≠ u → (vf.proj v.val ∈ F ∩ vf.Q ↔ v.val ∈ F) := by
  obtain ⟨φ, hφ⟩ := hF ⟨u.val, huF⟩
  have hφu : ∀ y ∈ P, φ y ≤ φ u.val := (hφ ▸ huF).2
  constructor
  · intro hne
    obtain ⟨x₀, hx₀F, hx₀Q⟩ := hne
    refine ⟨φ, ?_⟩
    have hφx₀ : φ x₀ = φ u.val :=
      le_antisymm (hφu x₀ hx₀Q.1) ((hφ ▸ hx₀F).2 u.val (extremePoints_subset u.property))
    ext x
    constructor
    · rintro ⟨hxF, hxQ⟩
      exact ⟨hxQ, fun y hyQ => (hφ ▸ hxF).2 y hyQ.1⟩
    · rintro ⟨hxQ, hxmax⟩
      refine ⟨?_, hxQ⟩
      rw [hφ]
      refine ⟨hxQ.1, fun y hyP => ?_⟩
      have hle : φ x₀ ≤ φ x := hxmax x₀ hx₀Q
      linarith [hφu y hyP]
  · intro v hvu
    have hlv : vf.l v.val < vf.c := vf.hsep v hvu
    have hden_pos : 0 < vf.l u.val - vf.l v.val := by linarith [vf.hc_lt]
    set a := (vf.l u.val - vf.c) / (vf.l u.val - vf.l v.val)
    have ha_pos : 0 < a := div_pos (sub_pos.mpr vf.hc_lt) hden_pos
    have hproj_eq : vf.proj v.val = a • v.val + (1 - a) • u.val := by
      simp only [proj, a]
      congr 2
      field_simp [ne_of_gt hden_pos]; ring
    have hφ_proj : φ (vf.proj v.val) = a * φ v.val + (1 - a) * φ u.val := by
      rw [hproj_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    constructor
    · rintro ⟨hmemF, _⟩
      have h1 : φ (vf.proj v.val) = φ u.val :=
        le_antisymm (hφu _ (hF.subset hmemF)) ((hφ ▸ hmemF).2 u.val (extremePoints_subset u.property))
      have h2 : a * (φ v.val - φ u.val) = 0 := by linarith
      have h3 : φ v.val = φ u.val := by
        rcases mul_eq_zero.mp h2 with h0 | h0
        · exact ((ne_of_gt ha_pos) h0).elim
        · linarith
      rw [hφ]
      exact ⟨extremePoints_subset v.property, fun y hy => h3.symm ▸ hφu y hy⟩
    · intro hvF
      have hvQ : vf.proj v.val ∈ vf.Q := vf.proj_mem_Q hP hvu
      refine ⟨?_, hvQ⟩
      have hb : 0 ≤ 1 - a := by
        dsimp [a]
        rw [sub_nonneg, div_le_one hden_pos]
        linarith
      rw [hproj_eq]
      exact (hF.convex hP.convex) hvF huF (le_of_lt ha_pos) hb (by ring)

/-- 反向面对应：Q 的每个非空暴露面 G 均可抬升为 P 中含 u 的暴露面 F，满足 F ∩ Q = G。 -/
lemma lift_exposed_from_Q (hP : IsPolytope P) {G : Set (Space d)}
    (hG : IsExposed ℝ vf.Q G) (hGne : G.Nonempty) :
    ∃ F : Set (Space d), IsExposed ℝ P F ∧ u.val ∈ F ∧
      (∀ v : P.extremePoints ℝ, v ≠ u → (v.val ∈ F ↔ vf.proj v.val ∈ G)) := by
  obtain ⟨ψ, hψ⟩ := hG hGne
  obtain ⟨y₀, hy₀G⟩ := hGne
  have hy₀Q : y₀ ∈ vf.Q := hG.subset hy₀G
  set m := ψ y₀
  have hψ_le_Q : ∀ y ∈ vf.Q, ψ y ≤ m := (hψ ▸ hy₀G).2
  set α : ℝ := (ψ u.val - m) / (vf.l u.val - vf.c)
  let φ : Space d →L[ℝ] ℝ := ψ - α • vf.l
  have huc : 0 < vf.l u.val - vf.c := sub_pos.mpr vf.hc_lt
  have hφ_Q : ∀ y ∈ vf.Q, φ y = ψ y - α * vf.c := by
    intro y hy
    change ψ y - α * vf.l y = ψ y - α * vf.c
    rw [hy.2]
  have hφ_u : φ u.val = m - α * vf.c := by
    change ψ u.val - α * vf.l u.val = m - α * vf.c
    dsimp [α]
    field_simp [ne_of_gt huc]
    ring
  have hφ_v : ∀ v : P.extremePoints ℝ, v ≠ u →
      φ v.val ≤ m - α * vf.c ∧ (φ v.val = m - α * vf.c ↔ vf.proj v.val ∈ G) := by
    intro v hvu
    have hlv : vf.l v.val < vf.c := vf.hsep v hvu
    have hden_pos : 0 < vf.l u.val - vf.l v.val := by linarith [vf.hc_lt]
    set a := (vf.l u.val - vf.c) / (vf.l u.val - vf.l v.val)
    have ha_pos : 0 < a := div_pos huc hden_pos
    have hproj_eq : vf.proj v.val = a • v.val + (1 - a) • u.val := by
      simp only [proj, a]
      congr 2
      field_simp [ne_of_gt hden_pos]; ring
    have hvQ : vf.proj v.val ∈ vf.Q := vf.proj_mem_Q hP hvu
    have hφ_proj_lin : φ (vf.proj v.val) = a * φ v.val + (1 - a) * (m - α * vf.c) := by
      rw [hproj_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hφ_u]
    have hφ_proj_le : φ (vf.proj v.val) ≤ m - α * vf.c := by
      rw [hφ_Q _ hvQ]
      linarith [hψ_le_Q _ hvQ]
    have hdiff : a * (φ v.val - (m - α * vf.c)) ≤ 0 := by linarith
    have hle : φ v.val ≤ m - α * vf.c := by
      have : φ v.val - (m - α * vf.c) ≤ 0 := nonpos_of_mul_nonpos_right hdiff ha_pos
      linarith
    refine ⟨hle, ?_⟩
    constructor
    · intro heq
      have hψ_eq : ψ (vf.proj v.val) = m := by
        have h1 : φ (vf.proj v.val) = m - α * vf.c := by rw [hφ_proj_lin, heq]; ring
        rw [hφ_Q _ hvQ] at h1
        linarith
      rw [hψ]
      exact ⟨hvQ, fun y hy => hψ_eq.symm ▸ hψ_le_Q y hy⟩
    · intro hmemG
      have hψ_eq : ψ (vf.proj v.val) = m :=
        le_antisymm (hψ_le_Q _ hvQ) ((hψ ▸ hmemG).2 y₀ hy₀Q)
      have h1 : φ (vf.proj v.val) = m - α * vf.c := by rw [hφ_Q _ hvQ, hψ_eq]
      have h2 : a * (φ v.val - (m - α * vf.c)) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h0 | h0
      · exact ((ne_of_gt ha_pos) h0).elim
      · linarith
  have hφ_le_V : ∀ v ∈ P.extremePoints ℝ, φ v ≤ m - α * vf.c := by
    intro v hv
    by_cases hvu : v = u.val
    · rw [hvu, hφ_u]
    · exact (hφ_v ⟨v, hv⟩ (fun h => hvu (congrArg Subtype.val h))).1
  have hφ_le_P : ∀ y ∈ P, φ y ≤ m - α * vf.c := fun y hy =>
    convexHull_le_of_forall_le hφ_le_V y (hP.eq_convexHull_extremePoints ▸ hy)
  let F : Set (Space d) := {x ∈ P | ∀ y ∈ P, φ y ≤ φ x}
  refine ⟨F, fun _ => ⟨φ, rfl⟩, ⟨extremePoints_subset u.property, fun y hy => hφ_u.symm ▸ hφ_le_P y hy⟩, ?_⟩
  intro v hvu
  rw [← (hφ_v v hvu).2]
  constructor
  · intro hvF
    exact le_antisymm (hφ_v v hvu).1 (hφ_u ▸ hvF.2 u.val (extremePoints_subset u.property))
  · intro heq
    exact ⟨extremePoints_subset v.property, fun y hy => heq.symm ▸ hφ_le_P y hy⟩

/-- 顶点对应：对 v ≠ u，π(v) 是截面 Q 的极点当且仅当 {u, v} 是 P 的暴露边。 -/
lemma proj_mem_extremePoints_Q_iff (hP : IsPolytope P) (h2 : ∃ w : P.extremePoints ℝ, w ≠ u)
    {v : P.extremePoints ℝ} (hvu : v ≠ u) :
    vf.proj v.val ∈ vf.Q.extremePoints ℝ ↔
      IsFaceVertexSet P ({u, v} : Set (P.extremePoints ℝ)) := by
  have hQ : IsPolytope vf.Q := vf.Q_isPolytope hP h2
  constructor
  · intro hvQ_ext
    have hsing := hQ.isFaceVertexSet_singleton ⟨vf.proj v.val, hvQ_ext⟩
    obtain ⟨G, hG, hGeq⟩ := hsing
    have hvG : vf.proj v.val ∈ G := by
      have : (⟨vf.proj v.val, hvQ_ext⟩ : vf.Q.extremePoints ℝ) ∈ ({⟨vf.proj v.val, hvQ_ext⟩} : Set _) := rfl
      rw [hGeq] at this
      exact this
    obtain ⟨F, hF, huF, hFiff⟩ := vf.lift_exposed_from_Q hP hG ⟨vf.proj v.val, hvG⟩
    refine ⟨F, hF, ?_⟩
    ext w
    simp only [mem_insert_iff, mem_singleton_iff, mem_preimage]
    by_cases hwu : w = u
    · subst hwu; simp [huF]
    · simp only [hwu, false_or]
      rw [hFiff w hwu]
      constructor
      · rintro rfl; exact hvG
      · intro hwG
        have hGsub : G = {vf.proj v.val} := by
          obtain ⟨hGc, hGe, _⟩ := hQ.face_eq_convexHull hG ⟨vf.proj v.val, hvG⟩
          have hinter : G ∩ vf.Q.extremePoints ℝ = {vf.proj v.val} := by
            ext z
            constructor
            · rintro ⟨hzG, hzE⟩
              have : (⟨z, hzE⟩ : vf.Q.extremePoints ℝ) ∈ Subtype.val ⁻¹' G := hzG
              rw [← hGeq, mem_singleton_iff] at this
              exact congrArg Subtype.val this
            · rintro rfl
              exact ⟨hvG, hvQ_ext⟩
          rw [hGc, hinter, convexHull_singleton]
        rw [hGsub, mem_singleton_iff] at hwG
        have heq := vf.injOn_proj ⟨w.property, fun h => hwu (Subtype.ext h)⟩
          ⟨v.property, fun h => hvu (Subtype.ext h)⟩ hwG
        exact Subtype.ext heq
  · rintro ⟨F, hF, hFeq⟩
    have huF : u.val ∈ F := by
      have : u ∈ ({u, v} : Set (P.extremePoints ℝ)) := Or.inl rfl
      rw [hFeq] at this; exact this
    have hvF : v.val ∈ F := by
      have : v ∈ ({u, v} : Set (P.extremePoints ℝ)) := Or.inr rfl
      rw [hFeq] at this; exact this
    obtain ⟨hFQ, hiff⟩ := vf.exposed_inter_Q_of_poly hP hF huF
    have hvFQ : vf.proj v.val ∈ F ∩ vf.Q := (hiff v hvu).mpr hvF
    obtain ⟨hFQ_ch, hFQ_ext, _⟩ := hQ.face_eq_convexHull hFQ ⟨vf.proj v.val, hvFQ⟩
    have hsub_sing : (F ∩ vf.Q) ∩ vf.Q.extremePoints ℝ ⊆ {vf.proj v.val} := by
      rintro z ⟨hzFQ, hzQext⟩
      have hz_img : z ∈ vf.proj '' (P.extremePoints ℝ \ {u.val}) := by
        rw [vf.Q_eq_convexHull hP] at hzQext
        exact extremePoints_convexHull_subset hzQext
      obtain ⟨w, ⟨hwP, hwu⟩, rfl⟩ := hz_img
      have hwF : w ∈ F := (hiff ⟨w, hwP⟩ (fun h => hwu (congrArg Subtype.val h))).mp hzFQ
      have hw_mem : (⟨w, hwP⟩ : P.extremePoints ℝ) ∈ ({u, v} : Set (P.extremePoints ℝ)) := by
        rw [hFeq]; exact hwF
      rcases hw_mem with h1 | h2'
      · exact (hwu (congrArg Subtype.val h1)).elim
      · have hwv : w = v.val := congrArg Subtype.val (Set.mem_singleton_iff.mp h2')
        rw [hwv]; rfl
    have hne_ext : ((F ∩ vf.Q) ∩ vf.Q.extremePoints ℝ).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, convexHull_empty] at hFQ_ch
      exact Set.Nonempty.ne_empty ⟨vf.proj v.val, hvFQ⟩ hFQ_ch
    obtain ⟨z, hz⟩ := hne_ext
    have hzv : z = vf.proj v.val := hsub_sing hz
    rw [← hzv]
    exact hz.2

/-- 边集决定包含 u 的暴露面：若暴露面 F₁, F₂ 均含 u，且 F₁ 中与 u 相邻的顶点都在 F₂ 中，则 F₁ ⊆ F₂。 -/
lemma face_subset_of_edges_subset (vf : VertexFigure P u) (hP : IsPolytope P)
    (h2 : ∃ w : P.extremePoints ℝ, w ≠ u)
    {s₁ s₂ : Set (P.extremePoints ℝ)}
    (hs₁ : IsFaceVertexSet P s₁) (hs₂ : IsFaceVertexSet P s₂)
    (hu₁ : u ∈ s₁) (hu₂ : u ∈ s₂)
    (hedges : ∀ x ∈ s₁, x ≠ u → IsFaceVertexSet P ({u, x} : Set (P.extremePoints ℝ)) → x ∈ s₂) :
    s₁ ⊆ s₂ := by
  obtain ⟨F₁, hF₁, rfl⟩ := hs₁
  obtain ⟨F₂, hF₂, rfl⟩ := hs₂
  have hQ : IsPolytope vf.Q := vf.Q_isPolytope hP h2
  obtain ⟨hFQ₁, hiff₁⟩ := vf.exposed_inter_Q_of_poly hP hF₁ hu₁
  obtain ⟨hFQ₂, hiff₂⟩ := vf.exposed_inter_Q_of_poly hP hF₂ hu₂
  intro y hy₁
  by_cases hyu : y = u
  · rw [hyu]; exact hu₂
  · have hyFQ₁ : vf.proj y.val ∈ F₁ ∩ vf.Q := (hiff₁ y hyu).mpr hy₁
    obtain ⟨hch₁, _, _⟩ := hQ.face_eq_convexHull hFQ₁ ⟨vf.proj y.val, hyFQ₁⟩
    have hsub : (F₁ ∩ vf.Q) ∩ vf.Q.extremePoints ℝ ⊆ F₂ ∩ vf.Q := by
      rintro z ⟨hzFQ₁, hzQext⟩
      have hz_img : z ∈ vf.proj '' (P.extremePoints ℝ \ {u.val}) := by
        rw [vf.Q_eq_convexHull hP] at hzQext
        exact extremePoints_convexHull_subset hzQext
      obtain ⟨w, ⟨hwP, hwu⟩, rfl⟩ := hz_img
      set w' : P.extremePoints ℝ := ⟨w, hwP⟩
      have hw'ne : w' ≠ u := fun h => hwu (congrArg Subtype.val h)
      have hw'F₁ : w' ∈ Subtype.val ⁻¹' F₁ := (hiff₁ w' hw'ne).mp hzFQ₁
      have hedge : IsFaceVertexSet P ({u, w'} : Set (P.extremePoints ℝ)) :=
        (vf.proj_mem_extremePoints_Q_iff hP h2 hw'ne).mp hzQext
      have hw'F₂ : w' ∈ Subtype.val ⁻¹' F₂ := hedges w' hw'F₁ hw'ne hedge
      exact (hiff₂ w' hw'ne).mpr hw'F₂
    have hyFQ₂ : vf.proj y.val ∈ F₂ ∩ vf.Q := by
      have hconv₂ : Convex ℝ (F₂ ∩ vf.Q) := hFQ₂.convex hQ.convex
      exact convexHull_min hsub hconv₂ (hch₁ ▸ hyFQ₁)
    exact (hiff₂ y hyu).mp hyFQ₂

end VertexFigure

/-- 1-骨架边关系：u ≠ v 且 {u, v} 是暴露面顶点集。 -/
abbrev Edge {d : ℕ} (P : Set (Space d)) (u v : P.extremePoints ℝ) : Prop :=
  u ≠ v ∧ IsFaceVertexSet P ({u, v} : Set (P.extremePoints ℝ))

/-- 多胞形的 1-骨架（边图）连通：利用暴露泛函沿顶点截面单调爬升。 -/
lemma edge_connected {d : ℕ} {P : Set (Space d)} (hP : IsPolytope P)
    (u v : P.extremePoints ℝ) : Relation.ReflTransGen (Edge P) u v := by
  obtain ⟨l, hl⟩ := hP.exists_functional_exposing_vertex v.property
  let _ : Fintype (P.extremePoints ℝ) := hP.finite_extremePoints.fintype
  have hmain : ∀ k : ℕ, ∀ x : P.extremePoints ℝ,
      (Finset.univ.filter (fun z : P.extremePoints ℝ => l x.val < l z.val)).card = k →
      Relation.ReflTransGen (Edge P) x v := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hk
      by_cases hxv : x = v
      · rw [hxv]
      · have hlxv : l x.val < l v.val := hl x.val x.property (fun h => hxv (Subtype.ext h))
        obtain ⟨vf⟩ := exists_vertexFigure hP x ⟨v, fun h => hxv h.symm⟩
        have hQ : IsPolytope vf.Q := vf.Q_isPolytope hP ⟨v, fun h => hxv h.symm⟩
        have hlv_lt : vf.l v.val < vf.c := vf.hsep v (fun h => hxv h.symm)
        have hden_pos : 0 < vf.l x.val - vf.l v.val := by linarith [vf.hc_lt]
        set a := (vf.l x.val - vf.c) / (vf.l x.val - vf.l v.val)
        have ha_pos : 0 < a := div_pos (sub_pos.mpr vf.hc_lt) hden_pos
        have hproj_v_eq : vf.proj v.val = a • v.val + (1 - a) • x.val := by
          simp only [VertexFigure.proj, a]
          congr 2
          field_simp [ne_of_gt hden_pos]; ring
        have hl_proj_v : l x.val < l (vf.proj v.val) := by
          rw [hproj_v_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          nlinarith
        have hvQ : vf.proj v.val ∈ vf.Q := vf.proj_mem_Q hP (fun h => hxv h.symm)
        have hex_ext : ∃ q ∈ vf.Q.extremePoints ℝ, l x.val < l q := by
          by_contra! hle
          have hleQ := convexHull_le_of_forall_le hle (vf.proj v.val)
            (hQ.eq_convexHull_extremePoints ▸ hvQ)
          linarith
        obtain ⟨q, hqext, hlq⟩ := hex_ext
        have hq_img : q ∈ vf.proj '' (P.extremePoints ℝ \ {x.val}) := by
          rw [vf.Q_eq_convexHull hP] at hqext
          exact extremePoints_convexHull_subset hqext
        obtain ⟨w, ⟨hwP, hwx⟩, rfl⟩ := hq_img
        set w' : P.extremePoints ℝ := ⟨w, hwP⟩
        have hwx' : w' ≠ x := fun h => hwx (congrArg Subtype.val h)
        have hlw_lt : vf.l w < vf.c := vf.hsep w' hwx'
        have hden_w : 0 < vf.l x.val - vf.l w := by linarith [vf.hc_lt]
        set b := (vf.l x.val - vf.c) / (vf.l x.val - vf.l w)
        have hb_pos : 0 < b := div_pos (sub_pos.mpr vf.hc_lt) hden_w
        have hproj_w_eq : vf.proj w = b • w + (1 - b) • x.val := by
          simp only [VertexFigure.proj, b]
          congr 2
          field_simp [ne_of_gt hden_w]; ring
        have hlxw : l x.val < l w := by
          rw [hproj_w_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hlq
          have : 0 < b * (l w - l x.val) := by linarith
          have := pos_of_mul_pos_right this (le_of_lt hb_pos)
          linarith
        have hedge : Edge P x w' :=
          ⟨hwx'.symm, (vf.proj_mem_extremePoints_Q_iff hP ⟨v, fun h => hxv h.symm⟩ hwx').mp hqext⟩
        have hcard_lt : (Finset.univ.filter (fun z : P.extremePoints ℝ => l w'.val < l z.val)).card < k := by
          rw [← hk]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            exact hlxw.trans hz
          · have hw_in : w' ∈ Finset.univ.filter (fun z : P.extremePoints ℝ => l x.val < l z.val) := by
              simp [w', hlxw]
            rw [← heq] at hw_in
            simp at hw_in
        exact Relation.ReflTransGen.head hedge (ih _ hcard_lt w' rfl)
  exact hmain _ u rfl

/-- 核心归纳定理：若自同构固定某顶点 w 及其所有相邻顶点，则它是恒等置换。 -/
lemma star_rigid_strong :
    ∀ n : ℕ, ∀ (d : ℕ) (P : Set (Space d)),
      IsPolytope P → (P.extremePoints ℝ).ncard = n →
      ∀ q : Equiv.Perm (P.extremePoints ℝ),
        (∀ s, IsFaceVertexSet P s ↔ IsFaceVertexSet P (q '' s)) →
        (∃ w : P.extremePoints ℝ, q w = w ∧ ∀ x : P.extremePoints ℝ, Edge P w x → q x = x) →
        q = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d P hP hn q hq ⟨w₀, hqw₀, hnbhd₀⟩
    have hfin := hP.finite_extremePoints
    let _ : Fintype (P.extremePoints ℝ) := hfin.fintype
    have hcard_eq : Fintype.card (P.extremePoints ℝ) = n := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hn]
    by_cases hn2 : n ≤ 2
    · apply Equiv.ext; intro x
      by_cases hxw : x = w₀
      · rw [hxw]; exact hqw₀
      · have hne2 : n = 2 := by
          have h2 : 2 ≤ Fintype.card (P.extremePoints ℝ) :=
            Fintype.one_lt_card_iff.mpr ⟨x, w₀, hxw⟩
          omega
        have hqx_ne : q x ≠ w₀ := by
          intro h
          exact hxw (q.injective (h.trans hqw₀.symm))
        have hall : ∀ y : P.extremePoints ℝ, y = w₀ ∨ y = x := by
          intro y
          by_contra! hy
          have h3 : 3 ≤ Fintype.card (P.extremePoints ℝ) := by
            have hsub : ({w₀, x, y} : Finset (P.extremePoints ℝ)) ⊆ Finset.univ := Finset.subset_univ _
            have hc := Finset.card_le_card hsub
            rw [Finset.card_univ, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_singleton] at hc
            · exact hc
            · simp [Ne.symm hy.2]
            · simp [Ne.symm hxw, Ne.symm hy.1]
          omega
        rcases hall (q x) with h1 | h2
        · exact (hqx_ne h1).elim
        · exact h2
    · push Not at hn2
      have hhas_other : ∀ u : P.extremePoints ℝ, ∃ v : P.extremePoints ℝ, v ≠ u := by
        intro u
        have h1lt : 1 < Fintype.card (P.extremePoints ℝ) := by omega
        obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp h1lt
        by_cases hau : a = u
        · exact ⟨b, fun h => hab (hau.trans h.symm)⟩
        · exact ⟨a, hau⟩
      -- 步骤 1：从“固定 v 及 v 的所有邻点”推出“固定包含 v 的每个真暴露面的所有顶点”
      have step_star : ∀ v : P.extremePoints ℝ,
          q v = v → (∀ x : P.extremePoints ℝ, Edge P v x → q x = x) →
          ∀ s : Set (P.extremePoints ℝ), IsFaceVertexSet P s → s ≠ Set.univ → v ∈ s → ∀ x ∈ s, q x = x := by
        intro v hqv hnbhd s hs hproper hvs
        obtain ⟨vf⟩ := exists_vertexFigure hP v (hhas_other v)
        have hqs_sub : s ⊆ q '' s := by
          apply VertexFigure.face_subset_of_edges_subset vf hP (hhas_other v) hs ((hq s).mp hs) hvs
            ⟨v, hvs, hqv⟩
          intro x hxs hxv hedge
          have hqx : q x = x := hnbhd x ⟨hxv.symm, hedge⟩
          exact ⟨x, hxs, hqx⟩
        have hqs_eq : q '' s = s := by
          have hsfin : s.Finite := Set.toFinite s
          have hcard_le : (q '' s).ncard = s.ncard := Set.ncard_image_of_injective s q.injective
          exact (Set.eq_of_subset_of_ncard_le hqs_sub hcard_le.le (hsfin.image q)).symm
        obtain ⟨F, hF, rfl⟩ := hs
        have hFne : F.Nonempty := ⟨v.val, hvs⟩
        obtain ⟨hF_ch, hF_ext, hF_poly⟩ := hP.face_eq_convexHull hF hFne
        have hF_ncard_lt : (F.extremePoints ℝ).ncard < n := by
          rw [← hn, hF_ext]
          apply Set.ncard_lt_ncard _ hfin
          refine ssubset_iff_subset_ne.mpr ⟨inter_subset_right, fun heq => hproper ?_⟩
          ext y
          simp only [Set.mem_preimage, Set.mem_univ, iff_true]
          have : y.val ∈ F ∩ P.extremePoints ℝ := heq.symm ▸ y.property
          exact this.1
        -- 构造 q 在 F 的极点上的限制自同构 qF
        have hy_prop : ∀ y : F.extremePoints ℝ, y.val ∈ F ∧ y.val ∈ P.extremePoints ℝ :=
          fun y => (Set.ext_iff.mp hF_ext y.val).mp y.property
        let emb : F.extremePoints ℝ → P.extremePoints ℝ := fun y => ⟨y.val, (hy_prop y).2⟩
        have hemb_inj : Function.Injective emb := by
          intro a b h
          exact Subtype.ext (congrArg (fun z : P.extremePoints ℝ => z.val) h)
        have hq_pres_F : ∀ y : F.extremePoints ℝ, (q (emb y)).val ∈ F.extremePoints ℝ := by
          intro y
          have hy_in : emb y ∈ Subtype.val ⁻¹' F := (hy_prop y).1
          have hq_in : q (emb y) ∈ Subtype.val ⁻¹' F := by
            rw [← hqs_eq]; exact ⟨_, hy_in, rfl⟩
          rw [hF_ext]
          exact ⟨hq_in, (q (emb y)).property⟩
        have hqinv_pres_F : ∀ y : F.extremePoints ℝ, (q.symm (emb y)).val ∈ F.extremePoints ℝ := by
          intro y
          have hy_in : emb y ∈ q '' (Subtype.val ⁻¹' F) := by
            rw [hqs_eq]; exact (hy_prop y).1
          obtain ⟨z, hzF, hz_eq⟩ := hy_in
          have hsymm : q.symm (emb y) = z := q.symm_apply_eq.mpr hz_eq.symm
          rw [hsymm, hF_ext]
          exact ⟨hzF, z.property⟩
        let qF : Equiv.Perm (F.extremePoints ℝ) := {
          toFun := fun y => ⟨(q (emb y)).val, hq_pres_F y⟩
          invFun := fun y => ⟨(q.symm (emb y)).val, hqinv_pres_F y⟩
          left_inv := fun y => Subtype.ext (by simp [emb])
          right_inv := fun y => Subtype.ext (by simp [emb])
        }
        have hqF_comm : ∀ y : F.extremePoints ℝ, emb (qF y) = q (emb y) := fun y => Subtype.ext rfl
        have hface_F_iff : ∀ t : Set (F.extremePoints ℝ),
            IsFaceVertexSet F t ↔ IsFaceVertexSet P (emb '' t) := by
          intro t
          constructor
          · rintro ⟨G, hG, rfl⟩
            refine ⟨G, hP.isExposed_trans hF hG, ?_⟩
            ext z
            constructor
            · rintro ⟨y, hyG, rfl⟩; exact hyG
            · intro hzG
              have hzF : z.val ∈ F := hG.subset hzG
              have hz_ext : z.val ∈ F.extremePoints ℝ := by
                rw [hF_ext]; exact ⟨hzF, z.property⟩
              exact ⟨⟨z.val, hz_ext⟩, hzG, Subtype.ext rfl⟩
          · rintro ⟨G, hG, hGeq⟩
            have hGF : IsExposed ℝ F (G ∩ F) := by
              intro hne
              obtain ⟨φ, hφ⟩ := hG (hne.mono inter_subset_left)
              refine ⟨φ, ?_⟩
              ext x
              constructor
              · rintro ⟨hxG, hxF⟩
                exact ⟨hxF, fun y hyF => (hφ ▸ hxG).2 y (hF.subset hyF)⟩
              · rintro ⟨hxF, hxmax⟩
                refine ⟨?_, hxF⟩
                obtain ⟨x₀, hx₀G, hx₀F⟩ := hne
                rw [hφ]
                refine ⟨hF.subset hxF, fun y hyP => ?_⟩
                have h1 : φ x₀ ≤ φ x := hxmax x₀ hx₀F
                have h2 : φ y ≤ φ x₀ := (hφ ▸ hx₀G).2 y hyP
                linarith
            refine ⟨G ∩ F, hGF, ?_⟩
            ext y
            constructor
            · intro hyt
              have : emb y ∈ emb '' t := ⟨y, hyt, rfl⟩
              rw [hGeq] at this
              exact ⟨this, (hy_prop y).1⟩
            · rintro ⟨hyG, _⟩
              have : emb y ∈ emb '' t := by rw [hGeq]; exact hyG
              obtain ⟨y', hy't, heq⟩ := this
              rw [← hemb_inj heq]
              exact hy't
        have hqF_aut : ∀ t : Set (F.extremePoints ℝ),
            IsFaceVertexSet F t ↔ IsFaceVertexSet F (qF '' t) := by
          intro t
          rw [hface_F_iff t, hface_F_iff (qF '' t), hq (emb '' t)]
          have himg : emb '' (qF '' t) = q '' (emb '' t) := by
            ext z
            constructor
            · rintro ⟨_, ⟨y, hyt, rfl⟩, rfl⟩; exact ⟨emb y, ⟨y, hyt, rfl⟩, (hqF_comm y).symm⟩
            · rintro ⟨_, ⟨y, hyt, rfl⟩, rfl⟩; exact ⟨qF y, ⟨y, hyt, rfl⟩, hqF_comm y⟩
          rw [himg]
        let vF : F.extremePoints ℝ := ⟨v.val, by rw [hF_ext]; exact ⟨hvs, v.property⟩⟩
        have hqF_v : qF vF = vF := hemb_inj ((hqF_comm vF).trans hqv)
        have hqF_nbhd : ∀ y : F.extremePoints ℝ, Edge F vF y → qF y = y := by
          intro y ⟨hvy, hedgeF⟩
          have hedgeP : IsFaceVertexSet P ({v, emb y} : Set (P.extremePoints ℝ)) := by
            have h1 := (hface_F_iff {vF, y}).mp hedgeF
            have h2 : emb '' ({vF, y} : Set (F.extremePoints ℝ)) = {v, emb y} :=
              Set.image_pair emb vF y
            rwa [h2] at h1
          have hqy : q (emb y) = emb y := hnbhd (emb y) ⟨fun h => hvy (hemb_inj h), hedgeP⟩
          exact hemb_inj ((hqF_comm y).trans hqy)
        have hqF_one : qF = 1 := ih _ hF_ncard_lt d F hF_poly rfl qF hqF_aut ⟨vF, hqF_v, hqF_nbhd⟩
        intro x hxF
        let xF : F.extremePoints ℝ := ⟨x.val, by rw [hF_ext]; exact ⟨hxF, x.property⟩⟩
        have hfix : qF xF = xF := congrArg (fun g => g xF) hqF_one
        have hfix' : q (emb xF) = emb xF := (hqF_comm xF).symm.trans (congrArg emb hfix)
        exact hfix'
      -- 步骤 2：沿边传播：若 v 满足邻点固定且 (v, u) 为边，则 u 也满足邻点固定
      have step_edge : ∀ v u : P.extremePoints ℝ,
          q v = v → (∀ x : P.extremePoints ℝ, Edge P v x → q x = x) → Edge P v u →
          q u = u ∧ ∀ x : P.extremePoints ℝ, Edge P u x → q x = x := by
        intro v u hqv hnbhd_v hvu
        have hqu : q u = u := hnbhd_v u hvu
        refine ⟨hqu, ?_⟩
        obtain ⟨vf⟩ := exists_vertexFigure hP u (hhas_other u)
        have hQ : IsPolytope vf.Q := vf.Q_isPolytope hP (hhas_other u)
        have hQ_lt : (vf.Q.extremePoints ℝ).ncard < n := hn ▸ vf.ncard_extremePoints_Q_lt hP
        -- 建立 Q 的极点与 u 的邻点之间的对应，并诱导 qQ : Perm (Q.extremePoints ℝ)
        have hQ_lift : ∀ z : vf.Q.extremePoints ℝ,
            ∃ x : P.extremePoints ℝ, x ≠ u ∧ vf.proj x.val = z.val ∧ Edge P u x := by
          intro z
          have hz_img : z.val ∈ vf.proj '' (P.extremePoints ℝ \ {u.val}) := by
            have hsub : vf.Q.extremePoints ℝ ⊆ vf.proj '' (P.extremePoints ℝ \ {u.val}) := by
              rw [vf.Q_eq_convexHull hP]
              exact extremePoints_convexHull_subset
            exact hsub z.property
          obtain ⟨x, ⟨hxP, hxu⟩, hxz⟩ := hz_img
          set x' : P.extremePoints ℝ := ⟨x, hxP⟩
          have hx'u : x' ≠ u := fun h => hxu (congrArg Subtype.val h)
          have hedge := (vf.proj_mem_extremePoints_Q_iff hP (hhas_other u) hx'u).mp (hxz.symm ▸ z.property)
          exact ⟨x', hx'u, hxz, ⟨hx'u.symm, hedge⟩⟩
        have hq_edge : ∀ x : P.extremePoints ℝ, Edge P u x → Edge P u (q x) := by
          intro x ⟨hux, hface⟩
          refine ⟨fun h => hux (q.injective (hqu.trans h)), ?_⟩
          have h1 := (hq {u, x}).mp hface
          have h2 : q '' ({u, x} : Set (P.extremePoints ℝ)) = {u, q x} := by
            rw [Set.image_pair, hqu]
          rwa [h2] at h1
        have hqinv_edge : ∀ x : P.extremePoints ℝ, Edge P u x → Edge P u (q.symm x) := by
          intro x ⟨hux, hface⟩
          have hquinv : q.symm u = u := q.symm_apply_eq.mpr hqu.symm
          refine ⟨fun h => hux (q.symm.injective (hquinv.trans h)), ?_⟩
          have h1 := (hq {u, q.symm x}).mpr
          have h2 : q '' ({u, q.symm x} : Set (P.extremePoints ℝ)) = {u, x} := by
            rw [Set.image_pair, hqu, Equiv.apply_symm_apply]
          exact h1 (h2.symm ▸ hface)
        let lift : vf.Q.extremePoints ℝ → P.extremePoints ℝ := fun z => (hQ_lift z).choose
        have hlift_spec : ∀ z : vf.Q.extremePoints ℝ,
            lift z ≠ u ∧ vf.proj (lift z).val = z.val ∧ Edge P u (lift z) :=
          fun z => (hQ_lift z).choose_spec
        have hproj_lift : ∀ (x : P.extremePoints ℝ) (hxu : x ≠ u) (hz : vf.proj x.val ∈ vf.Q.extremePoints ℝ),
            lift ⟨vf.proj x.val, hz⟩ = x := by
          intro x hxu hz
          have hspec := hlift_spec ⟨vf.proj x.val, hz⟩
          have heq := vf.injOn_proj
            ⟨(lift ⟨vf.proj x.val, hz⟩).property, fun h => hspec.1 (Subtype.ext h)⟩
            ⟨x.property, fun h => hxu (Subtype.ext h)⟩
            hspec.2.1
          exact Subtype.ext heq
        let qQ : Equiv.Perm (vf.Q.extremePoints ℝ) := {
          toFun := fun z =>
            let h := hq_edge (lift z) (hlift_spec z).2.2
            ⟨vf.proj (q (lift z)).val, (vf.proj_mem_extremePoints_Q_iff hP (hhas_other u) h.1.symm).mpr h.2⟩
          invFun := fun z =>
            let h := hqinv_edge (lift z) (hlift_spec z).2.2
            ⟨vf.proj (q.symm (lift z)).val, (vf.proj_mem_extremePoints_Q_iff hP (hhas_other u) h.1.symm).mpr h.2⟩
          left_inv := fun z => by
            apply Subtype.ext
            change vf.proj (q.symm (lift ⟨vf.proj (q (lift z)).val, _⟩)).val = z.val
            rw [hproj_lift (q (lift z)) (hq_edge (lift z) (hlift_spec z).2.2).1.symm,
              Equiv.symm_apply_apply]
            exact (hlift_spec z).2.1
          right_inv := fun z => by
            apply Subtype.ext
            change vf.proj (q (lift ⟨vf.proj (q.symm (lift z)).val, _⟩)).val = z.val
            rw [hproj_lift (q.symm (lift z)) (hqinv_edge (lift z) (hlift_spec z).2.2).1.symm,
              Equiv.apply_symm_apply]
            exact (hlift_spec z).2.1
        }
        have hqQ_proj : ∀ (x : P.extremePoints ℝ) (hxu : x ≠ u) (hz : vf.proj x.val ∈ vf.Q.extremePoints ℝ),
            (qQ ⟨vf.proj x.val, hz⟩).val = vf.proj (q x).val := by
          intro x hxu hz
          dsimp [qQ]
          rw [hproj_lift x hxu hz]
        have hqQ_lift : ∀ z : vf.Q.extremePoints ℝ, lift (qQ z) = q (lift z) := by
          intro z
          exact hproj_lift (q (lift z)) (hq_edge (lift z) (hlift_spec z).2.2).1.symm _
        -- 证明 qQ 保持 Q 的暴露面顶点集
        have hqQ_pres : ∀ t : Set (vf.Q.extremePoints ℝ),
            IsFaceVertexSet vf.Q t → IsFaceVertexSet vf.Q (qQ '' t) := by
          intro t ht
          by_cases ht_empty : t = ∅
          · subst ht_empty
            exact ⟨∅, isExposed_empty, by simp⟩
          · obtain ⟨z₀, hz₀⟩ := Set.nonempty_iff_ne_empty.mpr ht_empty
            obtain ⟨G, hG, hGeq⟩ := ht
            have hz₀G : z₀.val ∈ G := by rw [hGeq] at hz₀; exact hz₀
            obtain ⟨F, hF, huF, hFiff⟩ := vf.lift_exposed_from_Q hP hG ⟨z₀.val, hz₀G⟩
            have hs_face : IsFaceVertexSet P (Subtype.val ⁻¹' F) := ⟨F, hF, rfl⟩
            obtain ⟨F', hF', hF'eq⟩ := (hq (Subtype.val ⁻¹' F)).mp hs_face
            have huF' : u.val ∈ F' := by
              have : u ∈ q '' (Subtype.val ⁻¹' F) := ⟨u, huF, hqu⟩
              rw [hF'eq] at this; exact this
            obtain ⟨hFQ', hiff'⟩ := vf.exposed_inter_Q_of_poly hP hF' huF'
            refine ⟨F' ∩ vf.Q, hFQ', ?_⟩
            ext z
            constructor
            · rintro ⟨w, hwt, rfl⟩
              have hwG : w.val ∈ G := by rw [hGeq] at hwt; exact hwt
              have hlwF : (lift w).val ∈ F := by
                rw [hFiff (lift w) (hlift_spec w).1, (hlift_spec w).2.1]
                exact hwG
              have hqlwF' : (q (lift w)).val ∈ F' := by
                have : q (lift w) ∈ q '' (Subtype.val ⁻¹' F) := ⟨lift w, hlwF, rfl⟩
                rw [hF'eq] at this; exact this
              have hmem := (hiff' (q (lift w)) (hq_edge (lift w) (hlift_spec w).2.2).1.symm).mpr hqlwF'
              exact hmem
            · intro hzFQ'
              have hspec := hlift_spec z
              have hqlzF' : (lift z).val ∈ F' :=
                (hiff' (lift z) hspec.1).mp (hspec.2.1.symm ▸ hzFQ')
              have hmem_im : lift z ∈ q '' (Subtype.val ⁻¹' F) := by rw [hF'eq]; exact hqlzF'
              obtain ⟨x, hxF, hqx_eq⟩ := hmem_im
              have hxu : x ≠ u := fun h => hspec.1 (hqx_eq.symm.trans (h ▸ hqu))
              have hxG : vf.proj x.val ∈ G := (hFiff x hxu).mp hxF
              have hx_edge : Edge P u x := by
                have h1 := hqinv_edge (lift z) hspec.2.2
                rwa [← hqx_eq, Equiv.symm_apply_apply] at h1
              let w : vf.Q.extremePoints ℝ :=
                ⟨vf.proj x.val, (vf.proj_mem_extremePoints_Q_iff hP (hhas_other u) hxu).mpr hx_edge.2⟩
              refine ⟨w, ?_, ?_⟩
              · rw [hGeq]; exact hxG
              · apply Subtype.ext
                rw [hqQ_proj x hxu, hqx_eq, hspec.2.1]
        have hqQ_aut : ∀ t : Set (vf.Q.extremePoints ℝ),
            IsFaceVertexSet vf.Q t ↔ IsFaceVertexSet vf.Q (qQ '' t) := by
          intro t
          constructor
          · exact hqQ_pres t
          · intro hqt
            -- 用有限阶迭代或同样对 qQ.symm 证明：直接复刻对称方向
            have hord_pos : 0 < orderOf qQ := by
              let _ : Fintype (vf.Q.extremePoints ℝ) := hQ.finite_extremePoints.fintype
              exact orderOf_pos qQ
            have hpow : ∀ m : ℕ, IsFaceVertexSet vf.Q ((qQ ^ m) '' (qQ '' t)) := by
              intro m
              induction m with
              | zero => simpa using hqt
              | succ m ihm =>
                have h1 := hqQ_pres _ ihm
                have h2 : qQ '' ((qQ ^ m) '' (qQ '' t)) = (qQ ^ (m + 1)) '' (qQ '' t) := by
                  ext z
                  constructor
                  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
                    exact ⟨y, hy, by rw [pow_succ']; rfl⟩
                  · rintro ⟨y, hy, rfl⟩
                    exact ⟨(qQ ^ m) y, ⟨y, hy, rfl⟩, by rw [pow_succ']; rfl⟩
                rwa [h2] at h1
            have hback := hpow (orderOf qQ - 1)
            have hmul : (qQ ^ (orderOf qQ - 1)) '' (qQ '' t) = t := by
              ext z
              constructor
              · rintro ⟨_, ⟨y, hyt, rfl⟩, rfl⟩
                have h1 : (qQ ^ (orderOf qQ - 1)) (qQ y) = (qQ ^ orderOf qQ) y := by
                  have hsucc : orderOf qQ = orderOf qQ - 1 + 1 := (Nat.sub_add_cancel hord_pos).symm
                  conv_rhs => rw [hsucc, pow_succ]
                  rfl
                rw [h1, pow_orderOf_eq_one]
                exact hyt
              · intro hzt
                refine ⟨qQ z, ⟨z, hzt, rfl⟩, ?_⟩
                have h1 : (qQ ^ (orderOf qQ - 1)) (qQ z) = (qQ ^ orderOf qQ) z := by
                  have hsucc : orderOf qQ = orderOf qQ - 1 + 1 := (Nat.sub_add_cancel hord_pos).symm
                  conv_rhs => rw [hsucc, pow_succ]
                  rfl
                rw [h1, pow_orderOf_eq_one]
                rfl
            rwa [hmul] at hback
        -- 证明 qQ 固定顶点 π(v) 及其在 Q 中的所有邻点
        have huv_face : IsFaceVertexSet P ({u, v} : Set (P.extremePoints ℝ)) := by
          have : ({u, v} : Set (P.extremePoints ℝ)) = {v, u} := by ext z; simp [or_comm]
          rw [this]; exact hvu.2
        have huv_edge : Edge P u v := ⟨hvu.1.symm, huv_face⟩
        let vQ : vf.Q.extremePoints ℝ :=
          ⟨vf.proj v.val, (vf.proj_mem_extremePoints_Q_iff hP (hhas_other u) hvu.1).mpr huv_face⟩
        have hqQ_vQ : qQ vQ = vQ := by
          apply Subtype.ext
          rw [hqQ_proj v hvu.1, hqv]
        have hqQ_one : qQ = 1 := by
          by_cases hQ2 : (vf.Q.extremePoints ℝ).ncard ≤ 2
          · let _ : Fintype (vf.Q.extremePoints ℝ) := hQ.finite_extremePoints.fintype
            have hQcard : Fintype.card (vf.Q.extremePoints ℝ) = (vf.Q.extremePoints ℝ).ncard := by
              rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
            apply Equiv.ext; intro z
            by_cases hzv : z = vQ
            · rw [hzv]; exact hqQ_vQ
            · have hqz_ne : qQ z ≠ vQ := fun h => hzv (qQ.injective (h.trans hqQ_vQ.symm))
              have hall : ∀ y : vf.Q.extremePoints ℝ, y = vQ ∨ y = z := by
                intro y
                by_contra! hy
                have h3 : 3 ≤ Fintype.card (vf.Q.extremePoints ℝ) := by
                  have hc := Finset.card_le_card (Finset.subset_univ ({vQ, z, y} : Finset _))
                  rw [Finset.card_univ, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                    Finset.card_singleton] at hc
                  · exact hc
                  · simp [Ne.symm hy.2]
                  · simp [Ne.symm hzv, Ne.symm hy.1]
                omega
              rcases hall (qQ z) with h1 | h2
              · exact (hqz_ne h1).elim
              · exact h2
          · push Not at hQ2
            apply ih _ hQ_lt d vf.Q hQ rfl qQ hqQ_aut
            refine ⟨vQ, hqQ_vQ, fun z hzQ => ?_⟩
            obtain ⟨G, hG, hGeq⟩ := hzQ.2
            have hvG : vQ.val ∈ G := by
              have : vQ ∈ ({vQ, z} : Set (vf.Q.extremePoints ℝ)) := Or.inl rfl
              rw [hGeq] at this; exact this
            have hzG : z.val ∈ G := by
              have : z ∈ ({vQ, z} : Set (vf.Q.extremePoints ℝ)) := Or.inr rfl
              rw [hGeq] at this; exact this
            obtain ⟨F, hF, huF, hFiff⟩ := vf.lift_exposed_from_Q hP hG ⟨vQ.val, hvG⟩
            have hs_ne_univ : (Subtype.val ⁻¹' F : Set (P.extremePoints ℝ)) ≠ Set.univ := by
              intro huniv
              have hsub_all : ∀ y : vf.Q.extremePoints ℝ, y ∈ ({vQ, z} : Set (vf.Q.extremePoints ℝ)) := by
                intro y
                have hlyF : (lift y).val ∈ F := by
                  have : lift y ∈ (Set.univ : Set (P.extremePoints ℝ)) := trivial
                  rw [← huniv] at this; exact this
                have hyG : y.val ∈ G := by
                  rw [← (hlift_spec y).2.1]
                  exact (hFiff (lift y) (hlift_spec y).1).mp hlyF
                rw [hGeq]; exact hyG
              have hcard_le : (vf.Q.extremePoints ℝ).ncard ≤ 2 := by
                let _ : Fintype (vf.Q.extremePoints ℝ) := hQ.finite_extremePoints.fintype
                have hQcard : Fintype.card (vf.Q.extremePoints ℝ) = (vf.Q.extremePoints ℝ).ncard := by
                  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
                rw [← hQcard]
                have huniv_sub : (Finset.univ : Finset (vf.Q.extremePoints ℝ)) ⊆ {vQ, z} := by
                  intro y _; simpa using hsub_all y
                exact (Finset.card_le_card huniv_sub).trans Finset.card_le_two
              omega
            have hvF : v ∈ (Subtype.val ⁻¹' F : Set (P.extremePoints ℝ)) :=
              (hFiff v hvu.1).mpr hvG
            have hlzF : lift z ∈ (Subtype.val ⁻¹' F : Set (P.extremePoints ℝ)) :=
              (hFiff (lift z) (hlift_spec z).1).mpr ((hlift_spec z).2.1.symm ▸ hzG)
            have hqlz : q (lift z) = lift z :=
              step_star v hqv hnbhd_v (Subtype.val ⁻¹' F) ⟨F, hF, rfl⟩ hs_ne_univ hvF (lift z) hlzF
            apply Subtype.ext
            rw [← (hlift_spec z).2.1, ← hqlz, ← hqQ_lift z]
            exact (hlift_spec (qQ z)).2.1.symm
        intro x hx_edge
        let xQ : vf.Q.extremePoints ℝ :=
          ⟨vf.proj x.val, (vf.proj_mem_extremePoints_Q_iff hP (hhas_other u) hx_edge.1.symm).mpr hx_edge.2⟩
        have hfix : qQ xQ = xQ := congrArg (fun g => g xQ) hqQ_one
        have hval : vf.proj (q x).val = vf.proj x.val := by
          have := congrArg Subtype.val hfix
          rwa [hqQ_proj x hx_edge.1.symm] at this
        have hqxu : q x ≠ u := (hq_edge x hx_edge).1.symm
        have heq := vf.injOn_proj
          ⟨(q x).property, fun h => hqxu (Subtype.ext h)⟩
          ⟨x.property, fun h => hx_edge.1.symm (Subtype.ext h)⟩
          hval
        exact Subtype.ext heq
      -- 步骤 3：利用 1-骨架连通性，将邻点固定性质从 w₀ 传播至全体顶点
      have hprop : ∀ z : P.extremePoints ℝ,
          q z = z ∧ ∀ x : P.extremePoints ℝ, Edge P z x → q x = x := by
        intro z
        have hpath := edge_connected hP w₀ z
        induction hpath with
        | refl => exact ⟨hqw₀, hnbhd₀⟩
        | tail _ hstep ihp => exact step_edge _ _ ihp.1 ihp.2 hstep
      apply Equiv.ext; intro z
      exact (hprop z).1

end StarRigidity

theorem OMA.solution : OMA.R_mo_223642_R1_H2_R1.H1 := by
  intro d P hP q hq ⟨w, hstar⟩
  have hpoly : StarRigidity.IsPolytope P := hP
  have hfin := hpoly.finite_extremePoints
  let _ : Fintype (P.extremePoints ℝ) := hfin.fintype
  have hcard : Fintype.card (P.extremePoints ℝ) = (P.extremePoints ℝ).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  by_cases h1 : (P.extremePoints ℝ).ncard ≤ 1
  · apply Equiv.ext; intro x
    have hsub : Subsingleton (P.extremePoints ℝ) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact Subsingleton.elim _ _
  · push Not at h1
    have hsing_ne : ({w} : Set (P.extremePoints ℝ)) ≠ Set.univ := by
      intro heq
      have hc : (P.extremePoints ℝ).ncard ≤ 1 := by
        rw [← hcard]
        have hsub : (Finset.univ : Finset (P.extremePoints ℝ)) ⊆ {w} := by
          intro x _
          have : x ∈ ({w} : Set (P.extremePoints ℝ)) := heq.symm ▸ Set.mem_univ x
          simpa using this
        exact (Finset.card_le_card hsub).trans (by simp)
      omega
    have hqw : q w = w := hstar {w} (hpoly.isFaceVertexSet_singleton w) hsing_ne rfl w rfl
    by_cases h2 : (P.extremePoints ℝ).ncard = 2
    · apply Equiv.ext; intro x
      by_cases hxw : x = w
      · rw [hxw]; exact hqw
      · have hqx_ne : q x ≠ w := fun h => hxw (q.injective (h.trans hqw.symm))
        have hall : ∀ y : P.extremePoints ℝ, y = w ∨ y = x := by
          intro y
          by_contra! hy
          have h3 : 3 ≤ Fintype.card (P.extremePoints ℝ) := by
            have hc := Finset.card_le_card (Finset.subset_univ ({w, x, y} : Finset _))
            rw [Finset.card_univ, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_singleton] at hc
            · exact hc
            · simp [Ne.symm hy.2]
            · simp [Ne.symm hxw, Ne.symm hy.1]
          omega
        rcases hall (q x) with h1' | h2'
        · exact (hqx_ne h1').elim
        · exact h2'
    · have hge3 : 3 ≤ (P.extremePoints ℝ).ncard := by omega
      apply StarRigidity.star_rigid_strong _ d P hpoly rfl q hq
      refine ⟨w, hqw, fun x ⟨_, hedge⟩ => ?_⟩
      have hne_univ : ({w, x} : Set (P.extremePoints ℝ)) ≠ Set.univ := by
        intro heq
        have hc : (P.extremePoints ℝ).ncard ≤ 2 := by
          rw [← hcard]
          have hsub : (Finset.univ : Finset (P.extremePoints ℝ)) ⊆ {w, x} := by
            intro y _
            have : y ∈ ({w, x} : Set (P.extremePoints ℝ)) := heq.symm ▸ Set.mem_univ y
            simpa using this
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
        omega
      exact hstar {w, x} hedge hne_univ (Or.inl rfl) x (Or.inr rfl)
