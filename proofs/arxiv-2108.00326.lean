/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @max-otc (upstream commit bbc21115c975a40006e151e93c6037c75edf545d).
Proof from @xor2k (PR #168157, commit 1242277ed0e0e5e333210b70b4fcb276e91c8089).
Source: https://github.com/xor2k/open-math-agents/blob/1242277ed0e0e5e333210b70b4fcb276e91c8089/proofs/arxiv-2108.00326.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2108_00326

/-!
Extending the two sides next to a chosen side produces the outer triangle of
Gronchi and Longinetti. An affine normalization by a maximum-area inscribed
triangle bounds the perimeter in terms of area, and the sum of the exterior
angles then bounds the area of at least one of the outer triangles.
-/

open MeasureTheory Set
open scoped BigOperators ENNReal Pointwise

namespace OMA.PolygonCover

noncomputable section

-- The determinant formula for the area of a triangle follows
-- MoserWorm.convex_mosers_worm_problem_lower_bound.
namespace TriangleAreaAux

private abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

private def det2 (u v : Plane2) : ℝ := u 0 * v 1 - u 1 * v 0

private def linOf (M : Matrix (Fin 2) (Fin 2) ℝ) : Plane2 →ₗ[ℝ] Plane2 :=
  Matrix.toLin (PiLp.basisFun 2 ℝ (Fin 2)) (PiLp.basisFun 2 ℝ (Fin 2)) M

@[simp] private theorem linOf_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (p : Plane2) (i : Fin 2) :
    linOf M p i = ∑ j, M i j * p j := rfl

@[simp] private theorem det_linOf (M : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearMap.det (linOf M) = M.det :=
  LinearMap.det_toLin _ _

private theorem smul_add_smul_apply (s t : ℝ) (x y : Plane2) (i : Fin 2) :
    (s • x + t • y) i = s * x i + t * y i := by
  simp

private def square : Set Plane2 :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1}

private theorem convex_square : Convex ℝ square := by
  rintro x ⟨hx0, hx1, hx2, hx3⟩ y ⟨hy0, hy1, hy2, hy3⟩ s t hs ht hst
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [smul_add_smul_apply] <;> nlinarith

private theorem volume_square : volume square = 1 := by
  have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane2) ⁻¹' square = Set.Icc 0 1 := by
    ext x
    change
      (0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1) ↔
        ((∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ 1)
    simp only [Fin.forall_fin_two]
    tauto
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    (convex_square.nullMeasurableSet _), hpre, Real.volume_Icc_pi]
  simp

private def diagonal : Submodule ℝ Plane2 where
  carrier := {p : Plane2 | p 0 = p 1}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change (a + b) 0 = (a + b) 1
    simp [show a 0 = a 1 from ha, show b 0 = b 1 from hb]
  smul_mem' := by
    intro c a ha
    change (c • a) 0 = (c • a) 1
    simp [show a 0 = a 1 from ha]

private theorem volume_diagonal : volume {p : Plane2 | p 0 = p 1} = 0 := by
  have hne : diagonal ≠ ⊤ := by
    intro h
    have hm : (!₂[(1 : ℝ), 0] : Plane2) ∈ diagonal := by
      rw [h]
      trivial
    have : (1 : ℝ) = 0 := hm
    norm_num at this
  exact Measure.addHaar_submodule volume diagonal hne

private def lowerTriangle : Set Plane2 :=
  {p | 0 ≤ p 1 ∧ p 1 ≤ p 0 ∧ p 0 ≤ 1}

private def upperTriangle : Set Plane2 :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ p 1 ∧ p 1 ≤ 1}

private theorem convex_lowerTriangle : Convex ℝ lowerTriangle := by
  rintro x ⟨hx0, hx1, hx2⟩ y ⟨hy0, hy1, hy2⟩ s t hs ht hst
  refine ⟨?_, ?_, ?_⟩ <;> simp only [smul_add_smul_apply] <;> nlinarith

private theorem convex_upperTriangle : Convex ℝ upperTriangle := by
  rintro x ⟨hx0, hx1, hx2⟩ y ⟨hy0, hy1, hy2⟩ s t hs ht hst
  refine ⟨?_, ?_, ?_⟩ <;> simp only [smul_add_smul_apply] <;> nlinarith

private theorem lower_union_upper : lowerTriangle ∪ upperTriangle = square := by
  ext p
  constructor
  · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
    · exact ⟨by linarith, h2, h0, by linarith⟩
    · exact ⟨h0, by linarith, by linarith, h2⟩
  · rintro ⟨h0, h1, h2, h3⟩
    rcases le_total (p 1) (p 0) with h | h
    · exact Or.inl ⟨h2, h, h1⟩
    · exact Or.inr ⟨h0, h, h3⟩

private theorem lower_inter_upper_subset_diagonal :
    lowerTriangle ∩ upperTriangle ⊆ {p : Plane2 | p 0 = p 1} := by
  rintro p ⟨⟨-, h1, -⟩, ⟨-, h2, -⟩⟩
  exact le_antisymm h2 h1

private theorem swap_preimage_lower :
    (linOf !![0, 1; 1, 0] : Plane2 → Plane2) ⁻¹' lowerTriangle = upperTriangle := by
  ext p
  have e0 : (linOf !![(0 : ℝ), 1; 1, 0] p) 0 = p 1 := by
    simp [linOf_apply, Fin.sum_univ_two]
  have e1 : (linOf !![(0 : ℝ), 1; 1, 0] p) 1 = p 0 := by
    simp [linOf_apply, Fin.sum_univ_two]
  change
    (0 ≤ (linOf !![(0 : ℝ), 1; 1, 0] p) 1 ∧
      (linOf !![(0 : ℝ), 1; 1, 0] p) 1 ≤ (linOf !![(0 : ℝ), 1; 1, 0] p) 0 ∧
      (linOf !![(0 : ℝ), 1; 1, 0] p) 0 ≤ 1) ↔
      (0 ≤ p 0 ∧ p 0 ≤ p 1 ∧ p 1 ≤ 1)
  rw [e0, e1]

private theorem volume_upperTriangle : volume upperTriangle = volume lowerTriangle := by
  have hdet : LinearMap.det (linOf !![(0 : ℝ), 1; 1, 0]) ≠ 0 := by
    rw [det_linOf, Matrix.det_fin_two]
    norm_num
  rw [← swap_preimage_lower, Measure.addHaar_preimage_linearMap volume hdet, det_linOf,
    Matrix.det_fin_two]
  norm_num

private theorem lowerTriangle_subset_square : lowerTriangle ⊆ square := by
  rw [← lower_union_upper]
  exact Set.subset_union_left

private theorem volume_lowerTriangle_ne_top : volume lowerTriangle ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [volume_square]; exact ENNReal.one_ne_top)
    (measure_mono lowerTriangle_subset_square)

private theorem volume_lowerTriangle : volume lowerTriangle = ENNReal.ofReal (1 / 2) := by
  have hinter : volume (lowerTriangle ∩ upperTriangle) = 0 :=
    measure_mono_null lower_inter_upper_subset_diagonal volume_diagonal
  have hsum :
      volume (lowerTriangle ∪ upperTriangle) + volume (lowerTriangle ∩ upperTriangle) =
        volume lowerTriangle + volume upperTriangle :=
    measure_union_add_inter₀ lowerTriangle (convex_upperTriangle.nullMeasurableSet volume)
  rw [lower_union_upper, hinter, volume_square, volume_upperTriangle, add_zero] at hsum
  have hfin := volume_lowerTriangle_ne_top
  have htwo : (volume lowerTriangle).toReal + (volume lowerTriangle).toReal = 1 := by
    have := congrArg ENNReal.toReal hsum.symm
    rwa [ENNReal.toReal_add hfin hfin, ENNReal.toReal_one] at this
  have hhalf : (volume lowerTriangle).toReal = 1 / 2 := by
    linarith
  rw [← ENNReal.ofReal_toReal hfin, hhalf]

private theorem convexHull_base :
    convexHull ℝ ({0, !₂[1, 0], !₂[1, 1]} : Set Plane2) = lowerTriangle := by
  refine subset_antisymm (convexHull_min ?_ convex_lowerTriangle) ?_
  · rintro x (rfl | rfl | rfl)
    · exact ⟨le_refl 0, le_refl 0, zero_le_one⟩
    · exact ⟨by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num, by norm_num⟩
  · rintro p ⟨h0, h1, h2⟩
    have hsum :
        ∑ i : Fin 3, (![1 - p 0, p 0 - p 1, p 1] : Fin 3 → ℝ) i •
          (![0, !₂[1, 0], !₂[1, 1]] : Fin 3 → Plane2) i = p := by
      ext i
      fin_cases i <;> simp [Fin.sum_univ_three]
    refine hsum ▸ (convex_convexHull ℝ _).sum_mem ?_ ?_ ?_
    · intro i _
      fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]
    · intro i _
      fin_cases i <;> exact subset_convexHull ℝ _ (by simp)

private theorem volume_convexHull_zero (u v : Plane2) :
    volume (convexHull ℝ ({0, u, v} : Set Plane2)) =
      ENNReal.ofReal (|det2 u v| / 2) := by
  set M : Matrix (Fin 2) (Fin 2) ℝ :=
    !![u 0, v 0 - u 0; u 1, v 1 - u 1] with hM
  have hL0 : linOf M 0 = 0 := map_zero _
  have hL1 : linOf M !₂[1, 0] = u := by
    ext i
    fin_cases i <;> simp [hM, linOf_apply, Fin.sum_univ_two]
  have hL2 : linOf M !₂[1, 1] = v := by
    ext i
    fin_cases i <;> simp [hM, linOf_apply, Fin.sum_univ_two]
  have himg :
      (linOf M) '' ({0, !₂[1, 0], !₂[1, 1]} : Set Plane2) = {0, u, v} := by
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, hL0, hL1, hL2]
  have hdet : LinearMap.det (linOf M) = det2 u v := by
    rw [det_linOf, hM, Matrix.det_fin_two_of, det2]
    ring
  rw [← himg, ← LinearMap.image_convexHull, convexHull_base,
    Measure.addHaar_image_linearMap, volume_lowerTriangle, hdet,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  ring

private theorem volume_convexHull_three (a b c : Plane2) :
    volume (convexHull ℝ ({a, b, c} : Set Plane2)) =
      ENNReal.ofReal (|det2 (b - a) (c - a)| / 2) := by
  have hset : ({a, b, c} : Set Plane2) = a +ᵥ ({0, b - a, c - a} : Set Plane2) := by
    rw [← Set.image_vadd]
    simp [Set.image_insert_eq]
  rw [hset, convexHull_vadd, measure_vadd, volume_convexHull_zero]

end TriangleAreaAux

private def detC (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private theorem volume_convexHull_three (a b c : ℂ) :
    volume (convexHull ℝ ({a, b, c} : Set ℂ)) =
      ENNReal.ofReal (|detC (b - a) (c - a)| / 2) := by
  let e := Complex.orthonormalBasisOneI.repr
  have hpre :
      e.symm ⁻¹' convexHull ℝ ({a, b, c} : Set ℂ) =
        e '' convexHull ℝ ({a, b, c} : Set ℂ) := by
    ext x
    constructor
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  have hmeasure :
      volume (e '' convexHull ℝ ({a, b, c} : Set ℂ)) =
        volume (convexHull ℝ ({a, b, c} : Set ℂ)) := by
    rw [← hpre]
    exact Complex.orthonormalBasisOneI.measurePreserving_repr_symm.measure_preimage
      ((convex_convexHull ℝ _).nullMeasurableSet volume)
  have himage :
      e '' convexHull ℝ ({a, b, c} : Set ℂ) =
        convexHull ℝ ({e a, e b, e c} : Set TriangleAreaAux.Plane2) := by
    change e.toLinearEquiv.toLinearMap '' convexHull ℝ ({a, b, c} : Set ℂ) = _
    rw [e.toLinearEquiv.toLinearMap.image_convexHull]
    simp [Set.image_insert_eq]
  rw [← hmeasure, himage, TriangleAreaAux.volume_convexHull_three]
  simp [TriangleAreaAux.det2, detC, e]


private def turn (a b c : ℂ) : ℝ := detC (b - a) (c - a)

private lemma turn_cycle (a b c : ℂ) : turn a b c = turn b c a := by
  simp [turn, detC]
  ring

private lemma turn_swap (a b c : ℂ) : turn a b c = -turn a c b := by
  simp [turn, detC]
  ring

@[simp] private lemma turn_self_left (a b : ℂ) : turn a a b = 0 := by simp [turn, detC]
@[simp] private lemma turn_self_right (a b : ℂ) : turn a b b = 0 := by simp [turn, detC]; ring
@[simp] private lemma turn_self_outer (a b : ℂ) : turn a b a = 0 := by simp [turn, detC]

private def lerp (a b : ℂ) (t : ℝ) : ℂ := (1-t) • a + t • b

private lemma lerp_mem_segment (a b : ℂ) {t : ℝ} (h : t ∈ Icc 0 1) :
    lerp a b t ∈ segment ℝ a b := by
  exact ⟨1-t, t, by linarith [h.2], h.1, by ring, rfl⟩

private lemma segment_exists_lerp {a b x : ℂ} (h : x ∈ segment ℝ a b) :
    ∃ t ∈ Icc (0 : ℝ) 1, x = lerp a b t := by
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := h
  have he : s = 1-t := by linarith
  exact ⟨t, ⟨ht,by linarith⟩, by rw [he]; rfl⟩

private lemma turn_lerp (a b c d : ℂ) (t : ℝ) :
    turn a b (lerp c d t) = (1-t)*turn a b c + t*turn a b d := by
  simp only [turn, detC, lerp, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

private lemma turn_line {a b x : ℂ} (hab : a ≠ b) (h : turn a b x = 0) :
    ∃ t : ℝ, x = lerp a b t := by
  simp only [turn, detC, Complex.sub_re, Complex.sub_im] at h
  by_cases he : b.re - a.re = 0
  · have hi : b.im - a.im ≠ 0 := by
      intro hi
      apply hab
      exact Complex.ext (by linarith) (by linarith)
    rw [he, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
    refine ⟨(x.im-a.im)/(b.im-a.im), Complex.ext ?_ ?_⟩
    · simp only [lerp, Complex.add_re, Complex.smul_re, smul_eq_mul]
      linear_combination h.resolve_left hi - ((x.im-a.im)/(b.im-a.im))*he
    · simp only [lerp, Complex.add_im, Complex.smul_im, smul_eq_mul]; field_simp [hi]; ring
  · refine ⟨(x.re-a.re)/(b.re-a.re), Complex.ext ?_ ?_⟩
    · simp only [lerp, Complex.add_re, Complex.smul_re, smul_eq_mul]; field_simp [he]; ring
    · simp only [lerp, Complex.add_im, Complex.smul_im, smul_eq_mul]; field_simp [he]; linear_combination h

private lemma lerp_split (a b : ℂ) {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    (s ≤ t → lerp a b s ∈ segment ℝ a (lerp a b t)) ∧
    (t ≤ s → lerp a b s ∈ segment ℝ (lerp a b t) b) := by
  constructor
  · intro h
    by_cases hz : t = 0
    · have hzs : s = 0 := le_antisymm (hz ▸ h) hs.1
      simp [hzs, hz, lerp]
    have ht' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
    have hm := lerp_mem_segment a (lerp a b t)
      ⟨div_nonneg hs.1 ht.1, (div_le_one ht').2 h⟩
    convert hm using 1
    apply Complex.ext <;> simp only [lerp, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> field_simp [hz] <;> ring
  · intro h
    by_cases hz : t = 1
    · have hzs : s = 1 := le_antisymm hs.2 (hz ▸ h)
      simp [hzs, hz, lerp]
    have ht' : 0 < 1-t := sub_pos.mpr (lt_of_le_of_ne ht.2 hz)
    have hm := lerp_mem_segment (lerp a b t) b
      ⟨div_nonneg (sub_nonneg.mpr h) ht'.le, (div_le_one ht').2 (by linarith [hs.2])⟩
    convert hm using 1
    apply Complex.ext <;> simp only [lerp, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> field_simp [ht'.ne'] <;> ring

private lemma turn_hull {S : Set ℂ} {a b : ℂ}
    (h : ∀ x ∈ S, 0 ≤ turn a b x) {x : ℂ} (hx : x ∈ convexHull ℝ S) :
    0 ≤ turn a b x := by
  apply convexHull_min h _ hx
  intro u hu v hv s t hs ht hst
  change 0 ≤ turn a b (s • u + t • v)
  have he : s = 1-t := by linarith
  rw [he]
  change 0 ≤ turn a b (lerp u v t)
  rw [turn_lerp]
  exact add_nonneg (mul_nonneg (by linarith) hu) (mul_nonneg ht hv)

/-- A cap bounded by the continuations of the two neighboring sides. -/
private lemma cap_subset {K : Set ℂ} {a b c d e : ℂ}
    (hK : Convex ℝ K) (hb : b ∈ K) (hc : c ∈ K)
    (hleft : ∀ x ∈ K, 0 ≤ turn a b x) (hbase : ∀ x ∈ K, 0 ≤ turn b c x)
    (hright : ∀ x ∈ K, 0 ≤ turn c d x) (h₁ : 0 < turn a b c)
    (h₂ : 0 < turn c d b) (he₁ : turn a b e = 0) (he₂ : turn c d e = 0)
    (he : turn b c e < 0) {x : ℂ} (hx : x ∈ convexHull ℝ (insert e K)) :
    x ∈ K ∪ convexHull ℝ ({e,b,c} : Set ℂ) ∧ (0 ≤ turn b c x → x ∈ K) := by
  rw [convexHull_insert ⟨b,hb⟩, hK.convexHull_eq, convexJoin_singleton_left] at hx
  simp only [mem_iUnion] at hx
  obtain ⟨y,hy,hxy⟩ := hx
  obtain ⟨s,hs,rfl⟩ := segment_exists_lerp hxy
  let t := -turn b c e / (turn b c y - turn b c e)
  have hd : 0 < turn b c y - turn b c e := by linarith [hbase y hy]
  have ht : t ∈ Icc 0 1 :=
    ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith [hbase y hy])⟩
  let z := lerp e y t
  have hz : turn b c z = 0 := by
    change turn b c (lerp e y t) = 0
    rw [turn_lerp]
    dsimp [t]
    field_simp
    ring
  have hbc : b ≠ c := by rintro rfl; simp at h₁
  obtain ⟨u,hu⟩ := turn_line hbc hz
  have hza : 0 ≤ turn a b z := by
    change 0 ≤ turn a b (lerp e y t)
    rw [turn_lerp, he₁, mul_zero, zero_add]
    exact mul_nonneg ht.1 (hleft y hy)
  have hzd : 0 ≤ turn c d z := by
    change 0 ≤ turn c d (lerp e y t)
    rw [turn_lerp, he₂, mul_zero, zero_add]
    exact mul_nonneg ht.1 (hright y hy)
  rw [hu, turn_lerp, turn_self_right, mul_zero, zero_add] at hza
  rw [hu, turn_lerp, turn_self_outer, mul_zero, add_zero] at hzd
  have hzseg : z ∈ segment ℝ b c := by
    rw [hu]
    exact lerp_mem_segment _ _ ⟨nonneg_of_mul_nonneg_left hza h₁,
      sub_nonneg.mp (nonneg_of_mul_nonneg_left hzd h₂)⟩
  have hzK := hK.segment_subset hb hc hzseg
  have h1 (hst : t ≤ s) : lerp e y s ∈ K :=
    hK.segment_subset hzK hy ((lerp_split _ _ hs ht).2 hst)
  constructor
  · rcases le_total t s with h | h
    · exact Or.inl (h1 h)
    · apply Or.inr
      refine (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp)) ?_
        ((lerp_split _ _ hs ht).1 h)
      exact segment_subset_convexHull (by simp) (by simp) hzseg
  · intro h
    apply h1
    have hh := turn_lerp b c e y s
    have ht0 := turn_lerp b c e y t
    change turn b c (lerp e y t) = 0 at hz
    rw [hz] at ht0
    by_contra! hst
    nlinarith [mul_pos (sub_pos.mpr hst) hd]

private def VertexSet (k : ℕ) {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Finset E) : Prop :=
  S.card = k ∧ ∀ p ∈ S, p ∉ convexHull ℝ ((S : Set E) \ {p})

private lemma cap_cover {n : ℕ} {S : Finset ℂ} (hS : VertexSet n S)
    {a b c d : ℂ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hdb : d ≠ b) (hdc : d ≠ c)
    (left : ∀ x ∈ S, 0 ≤ turn a b x) (right : ∀ x ∈ S, 0 ≤ turn c d x)
    (base : ∀ x ∈ S, x ≠ b → x ≠ c → 0 < turn b c x)
    (huv : 0 < detC (b-a) (c-b)) (hvw : 0 < detC (c-b) (d-c))
    (huw : 0 < detC (b-a) (d-c)) :
    ∃ T : Finset ℂ, VertexSet (n-1) T ∧ convexHull ℝ (S : Set ℂ) ⊆ convexHull ℝ (T : Set ℂ) ∧
      volume (convexHull ℝ (T : Set ℂ)) ≤ volume (convexHull ℝ (S : Set ℂ)) +
      ENNReal.ofReal (detC (b-a) (c-b) * detC (c-b) (d-c) / (2 * detC (b-a) (d-c))) := by
  classical
  let u := b-a
  let v := c-b
  let w := d-c
  let r := detC v w / detC u w
  let s := detC u v / detC u w
  change 0 < detC u v at huv
  change 0 < detC v w at hvw
  change 0 < detC u w at huw
  have hr : 0 < r := div_pos hvw huw
  have hs : 0 < s := div_pos huv huw
  have coord : r • u + s • w = v := by
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    all_goals dsimp only [r,s]; field_simp [huw.ne']; simp only [detC]; ring
  let e := b + r • u
  have ee : e = c - s • w := by
    dsimp only [e]
    calc
      b + r • u = b + (r • u + s • w) - s • w := by abel
      _ = c - s • w := by rw [coord]; dsimp [v]; abel
  have he₁ : turn a b e = 0 := by
    simp only [e, u, turn, detC, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have he₂ : turn c d e = 0 := by
    simp only [ee, w, turn, detC, Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have he : turn b c e = -r * detC u v := by
    simp only [e, u, v, turn, detC, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have he' : turn b c e < 0 := by rw [he]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hr) huv
  have h₁ : 0 < turn a b c := by
    convert huv using 1
    simp [turn, detC, u, v]
    ring
  have h₂ : 0 < turn c d b := by
    convert hvw using 1
    simp [turn, detC, v, w]
    ring
  have hbc : b ≠ c := by
    rintro rfl
    simp at h₁
  have hbase (x : ℂ) (hx : x ∈ S) : 0 ≤ turn b c x := by
    by_cases h : x = b ∨ x = c
    · rcases h with rfl | rfl <;> simp
    · push Not at h
      exact (base x hx h.1 h.2).le
  have hen : e ∉ S := fun h => he'.not_ge (hbase _ h)
  let R := (S.erase b).erase c
  let T := insert e R
  have memR (x : ℂ) : x ∈ R ↔ x ≠ c ∧ x ≠ b ∧ x ∈ S := by simp [R]
  have haR : a ∈ R := (memR _).2 ⟨hac, hab,ha⟩
  have hdR : d ∈ R := (memR _).2 ⟨hdc, hdb,hd⟩
  have heR : e ∉ R := fun h => hen ((memR _).1 h).2.2
  have hcard : T.card = n-1 := by
    rw [Finset.card_insert_of_notMem heR, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc.symm,hc⟩),
      Finset.card_erase_of_mem hb, hS.1]
    have hn' := Finset.card_pos.mpr ⟨a,haR⟩
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc.symm,hc⟩),
      Finset.card_erase_of_mem hb, hS.1] at hn'
    omega
  have hcover : convexHull ℝ (S : Set ℂ) ⊆ convexHull ℝ (T : Set ℂ) := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    intro x hx
    have memT (y : ℂ) (hy : y ∈ R) : y ∈ convexHull ℝ (T : Set ℂ) :=
      subset_convexHull ℝ _ (Finset.mem_insert_of_mem hy)
    have mee : e ∈ convexHull ℝ (T : Set ℂ) :=
      subset_convexHull ℝ _ (Finset.mem_insert_self _ _)
    have mid (p q : ℂ) (t : ℝ) (ht : 0 < t) (heq : e = q + t • (q-p)) :
        q ∈ segment ℝ p e := by
      have h := lerp_mem_segment p e (t := 1/(1+t))
        ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
      convert h using 1
      rw [heq]
      apply Complex.ext <;>
        simp only [lerp, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> field_simp [show (1:ℝ)+t ≠ 0 by positivity] <;> ring
    rcases eq_or_ne x b with hxb | hxb
    · rw [hxb]
      exact (convex_convexHull ℝ _).segment_subset (memT _ haR) mee (mid a b r hr rfl)
    rcases eq_or_ne x c with hxc | hxc
    · rw [hxc]
      apply (convex_convexHull ℝ _).segment_subset (memT _ hdR) mee
      apply mid d c s hs
      rw [ee]
      dsimp [w]
      ring
    exact memT _ ((memR _).2 ⟨hxc,hxb,hx⟩)
  have cut {J : Set ℂ} (hJ : J ⊆ (S : Set ℂ)) (hbJ : b ∈ J) (hcJ : c ∈ J)
      {x : ℂ} (hx : x ∈ convexHull ℝ (insert e J)) :
      x ∈ convexHull ℝ J ∪ convexHull ℝ ({e,b,c} : Set ℂ) ∧
        (0 ≤ turn b c x → x ∈ convexHull ℝ J) :=
    cap_subset (convex_convexHull ℝ _) (subset_convexHull ℝ J hbJ) (subset_convexHull ℝ J hcJ)
      (fun z hz => turn_hull (fun p hp => left p (hJ hp)) hz)
      (fun z hz => turn_hull (fun p hp => hbase p (hJ hp)) hz)
      (fun z hz => turn_hull (fun p hp => right p (hJ hp)) hz)
      h₁ h₂ he₁ he₂ he' (convexHull_mono (Set.insert_subset_insert (subset_convexHull ℝ J)) hx)
  refine ⟨T, ⟨hcard,?_⟩, hcover, ?_⟩
  · intro p hp hph
    rcases Finset.mem_insert.mp hp with rfl | hpR
    · have hsub : (↑T : Set ℂ) \ {e} ⊆ ↑S := by
        intro x hx
        rcases Finset.mem_insert.mp hx.1 with rfl | hh
        · exact False.elim (hx.2 (by simp))
        · exact ((memR _).1 hh).2.2
      exact he'.not_ge (turn_hull hbase (convexHull_mono hsub hph))
    · have ⟨hpc,hpb,hpS⟩ := (memR _).1 hpR
      have hsub : (↑T : Set ℂ) \ {p} ⊆ insert e ((S : Set ℂ) \ {p}) := by
        intro x hx
        rcases Finset.mem_insert.mp hx.1 with rfl | hh
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨((memR _).1 hh).2.2,hx.2⟩
      have hpold := (cut Set.sdiff_subset ⟨hb, by simpa using hpb.symm⟩
        ⟨hc,by simpa using hpc.symm⟩ (convexHull_mono hsub hph)).2 (hbase _ hpS)
      exact hS.2 p hpS hpold
  · have hsub : (↑T : Set ℂ) ⊆ insert e (S : Set ℂ) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxR
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ((memR _).1 hxR).2.2
    calc
      _ ≤ volume (convexHull ℝ (S : Set ℂ) ∪ convexHull ℝ ({e,b,c} : Set ℂ)) :=
        measure_mono (fun x hx => (cut Subset.rfl hb hc (convexHull_mono hsub hx)).1)
      _ ≤ _ := by
        refine (measure_union_le _ _).trans ?_
        rw [volume_convexHull_three]
        change _ + ENNReal.ofReal (|turn e b c| / 2) ≤ _
        rw [turn_cycle, abs_of_neg he', he]
        apply add_le_add_right
        apply le_of_eq
        congr 1
        dsimp only [r, u, v, w]
        ring

private lemma noncollinear_vertices {S : Finset ℂ} {a b c : ℂ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hS : ∀ p ∈ S, p ∉ convexHull ℝ ((S : Set ℂ) \ {p})) :
    turn a b c ≠ 0 := by
  intro hz
  obtain ⟨t,ht⟩ := turn_line hab hz
  have bad (p q r : ℂ) (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
      (hpq : p ≠ q) (hpr : p ≠ r) (hs : p ∈ segment ℝ q r) : False :=
    hS p hp (segment_subset_convexHull (s := (S : Set ℂ) \ {p}) ⟨hq,hpq.symm⟩ ⟨hr,hpr.symm⟩ hs)
  rcases le_or_gt 0 t with hp | hp
  · rcases le_or_gt t 1 with hq | hq
    · exact bad c a b hc ha hb hac.symm hbc.symm (ht ▸ lerp_mem_segment a b ⟨hp,hq⟩)
    · apply bad b a c hb ha hc hab.symm hbc
      have hh := lerp_mem_segment a c (t := 1/t)
        ⟨by positivity, (div_le_one (by linarith)).2 hq.le⟩
      convert hh using 1
      rw [ht]
      apply Complex.ext <;>
        simp only [lerp, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
        field_simp [show t ≠ 0 by linarith] <;> ring
  · apply bad a c b ha hc hb hac hab
    have hh := lerp_mem_segment c b (t := -t/(1-t))
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    convert hh using 1
    rw [ht]
    apply Complex.ext <;>
      simp only [lerp, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
      field_simp [show 1-t ≠ 0 by linarith] <;> ring

private lemma triangle_outer {S : Finset ℂ} {a b c d : ℂ} (hc : c ∈ S)
    (hab : a ≠ c) (hcb : b ≠ c) (hcd : d ≠ c)
    (hS : ∀ p ∈ S, p ∉ convexHull ℝ ((S : Set ℂ) \ {p}))
    (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S)
    (h₁ : 0 < turn a b c) (h₂ : 0 < turn a c d) (h₃ : 0 < turn a b d) :
    0 < turn b c d := by
  let r := turn a c d / turn a b d
  let s := turn a b c / turn a b d
  have hr : 0 ≤ r := (div_pos h₂ h₃).le
  have hs : 0 ≤ s := (div_pos h₁ h₃).le
  have ht : 1-r-s = -(turn b c d / turn a b d) := by
    dsimp only [r,s]
    field_simp [h₃.ne']
    simp [turn, detC]
    ring
  by_contra! h
  have ht' : 0 ≤ 1-r-s := by rw [ht, neg_nonneg]; exact div_nonpos_of_nonpos_of_nonneg h h₃.le
  have eq : (1-r-s) • a + r • b + s • d = c := by
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
      dsimp only [r,s] <;> field_simp [h₃.ne'] <;> simp [turn, detC] <;> ring
  apply hS c hc
  have mem (p : ℂ) (hp : p ∈ S) (hne : p ≠ c) :
      p ∈ convexHull ℝ ((S : Set ℂ) \ {c}) := subset_convexHull ℝ _ ⟨hp,hne⟩
  let f : Fin 3 → ℂ := ![a,b,d]
  let w : Fin 3 → ℝ := ![1-r-s,r,s]
  have hh := (convex_convexHull ℝ ((S : Set ℂ) \ {c})).sum_mem
    (t := Finset.univ) (w := w) (z := f)
    (by intro i _; fin_cases i <;> assumption)
    (by simp [w,Fin.sum_univ_three]; ring)
    (by intro i _; fin_cases i; exact mem _ ha hab; exact mem _ hb hcb; exact mem _ hd hcd)
  have hm : (1-r-s) • a + r • b + s • d ∈ convexHull ℝ ((S : Set ℂ) \ {c}) := by
    simpa [f,w,Fin.sum_univ_three] using hh
  rwa [eq] at hm

-- A generic projection of a finite point set, as in arxiv-2606.27961.R1.H2.
private lemma generic_projection (S : Finset ℂ) :
    ∃ t : ℝ, Set.InjOn (fun z : ℂ => z.re + t*z.im) (S : Set ℂ) := by
  classical
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ((S-S).image (fun z : ℂ => -z.re/z.im))
  refine ⟨t,?_⟩
  intro a ha b hb he
  change a.re + t*a.im = b.re + t*b.im at he
  by_cases e : (a-b).im = 0
  · exact Complex.ext (by simp only [Complex.sub_im, sub_eq_zero] at e; rw [e] at he; linarith) (sub_eq_zero.mp e)
  · exfalso
    apply ht
    refine Finset.mem_image.mpr ⟨a-b,Finset.sub_mem_sub ha hb,(div_eq_iff e).2 ?_⟩
    simp only [Complex.sub_re,Complex.sub_im]
    linear_combination -he

private lemma convex_order {n : ℕ} (hn : 0 < n) (S : Finset ℂ) (hS : VertexSet n S) :
    ∃ v : Fin n → ℂ, Function.Injective v ∧ range v = (S : Set ℂ) ∧
      ∀ i j k, i < j → j < k → 0 < turn (v i) (v j) (v k) := by
  classical
  obtain ⟨t,ht⟩ := generic_projection S
  let f (z : ℂ) := z.re + t*z.im
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image S f (Finset.card_pos.mp (hS.1 ▸ hn))
  let R := S.erase a
  let g (z : ℂ) := (z.im-a.im)/(f z-f a)
  have hc : R.card = n-1 := by simp [R,Finset.card_erase_of_mem ha,hS.1]
  have hp (z : ℂ) (hz : z ∈ R) : 0 < f z-f a := by
    have h := Finset.mem_erase.mp hz
    exact sub_pos.mpr ((hmin z h.2).lt_of_ne (fun he => h.1 (ht ha h.2 he).symm))
  have orient (z w : ℂ) (hz : z ∈ R) (hw : w ∈ R) :
      turn a z w = (g w-g z)*(f z-f a)*(f w-f a) := by
    dsimp only [g]
    field_simp [(hp z hz).ne',(hp w hw).ne']
    simp [f,turn,detC]
    ring
  have hg : Set.InjOn g (R : Set ℂ) := by
    intro z hz w hw he
    by_contra hh
    have hz' := Finset.mem_erase.mp hz
    have hw' := Finset.mem_erase.mp hw
    apply noncollinear_vertices ha hz'.2 hw'.2 hz'.1.symm hh hw'.1.symm hS.2
    rw [orient z w hz hw,he,sub_self,zero_mul,zero_mul]
  let D := R.image g
  have hD : D.card = n-1 := (Finset.card_image_of_injOn hg).trans hc
  let q : R ≃ D := Equiv.ofBijective (fun z : R => ⟨g z, Finset.mem_image_of_mem g z.2⟩)
    ⟨fun z w h => Subtype.ext (hg z.2 w.2 (congrArg Subtype.val h)), by
      intro z
      obtain ⟨w,hw,he⟩ := Finset.mem_image.mp z.2
      exact ⟨⟨w,hw⟩,Subtype.ext he⟩⟩
  let e := (D.orderIsoOfFin hD).toEquiv.trans q.symm
  have ge (i : Fin (n-1)) : g (e i) = (D.orderIsoOfFin hD i).val :=
    congrArg Subtype.val (q.apply_symm_apply _)
  have de (i j : Fin (n-1)) (h : i < j) : 0 < turn a (e i) (e j) := by
    rw [orient _ _ (e i).2 (e j).2, ge, ge]
    exact mul_pos (mul_pos (sub_pos.mpr ((D.orderIsoOfFin hD).strictMono h))
      (hp _ (e i).2)) (hp _ (e j).2)
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1, by omega⟩
  have hm : m+1-1 = m := Nat.add_sub_cancel m 1
  let e' : Fin m ≃ R := (finCongr hm.symm).trans e
  have de' (i j : Fin m) (h : i < j) : 0 < turn a (e' i) (e' j) := de _ _ h
  let v : Fin (m+1) → ℂ := Fin.cases a (fun i => (e' i).val)
  have hv : Function.Injective v := by
    intro i j
    refine Fin.cases ?_ (fun u => ?_) i <;> refine Fin.cases ?_ (fun w => ?_) j
    · intro _; rfl
    · intro h
      exact False.elim ((Finset.mem_erase.mp (e' w).2).1 h.symm)
    · intro h
      exact False.elim ((Finset.mem_erase.mp (e' u).2).1 h)
    · intro h
      exact congrArg Fin.succ (e'.injective (Subtype.ext h))
  refine ⟨v,hv,?_,?_⟩
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨i,rfl⟩
      refine Fin.cases ha (fun i => (Finset.mem_erase.mp (e' i).2).2) i
    · intro z hz
      by_cases h : z = a
      · exact ⟨0,h.symm⟩
      · obtain ⟨i,hi⟩ := e'.surjective ⟨z,Finset.mem_erase.mpr ⟨h,hz⟩⟩
        exact ⟨i.succ,congrArg Subtype.val hi⟩
  · intro i j k
    refine Fin.cases ?_ (fun u => ?_) i
    · refine Fin.cases ?_ (fun w => ?_) j
      · intro h; exact (lt_irrefl _ h).elim
      · refine Fin.cases ?_ (fun z => ?_) k
        · intro _ h; exact (Fin.not_lt_zero _ h).elim
        · intro _ h; exact de' w z (Fin.succ_lt_succ_iff.mp h)
    · refine Fin.cases ?_ (fun w => ?_) j
      · intro h; exact (Fin.not_lt_zero _ h).elim
      · refine Fin.cases ?_ (fun z => ?_) k
        · intro _ h; exact (Fin.not_lt_zero _ h).elim
        · intro hij hjk
          have h₁ : u < w := Fin.succ_lt_succ_iff.mp hij
          have h₂ : w < z := Fin.succ_lt_succ_iff.mp hjk
          exact triangle_outer (Finset.mem_erase.mp (e' w).2).2
            (Finset.mem_erase.mp (e' w).2).1.symm
            (fun h => h₁.ne (e'.injective (Subtype.ext h)))
            (fun h => h₂.ne (e'.injective (Subtype.ext h.symm)))
            hS.2 ha (Finset.mem_erase.mp (e' u).2).2 (Finset.mem_erase.mp (e' z).2).2
            (de' _ _ h₁) (de' _ _ h₂) (de' _ _ (h₁.trans h₂))

open Real in
private lemma tan_rational_lower {x : ℝ} (hx : 0 ≤ x) (hxp : x < π/2) :
    x / (1-x^2/3) ≤ tan x := by
  let f (z : ℝ) := sin z * (1-z^2/3) - z*cos z
  have hf (z : ℝ) : HasDerivAt f (z/3 * (sin z-z*cos z)) z := by
    have hh := ((hasDerivAt_sin z).mul ((hasDerivAt_const z (1 : ℝ)).sub
      (((hasDerivAt_id z).pow 2).div_const 3))).sub ((hasDerivAt_id z).mul (hasDerivAt_cos z))
    change HasDerivAt f _ z at hh
    convert hh using 1
    simp [id]
    ring
  have hmono : MonotoneOn f (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun z _ => (hf z).continuousAt.continuousWithinAt)
      (fun z _ => (hf z).differentiableAt.differentiableWithinAt)
    intro z hz
    rw [(hf z).deriv]
    have hz' : z ∈ Icc (0:ℝ) x := interior_subset hz
    have hzp := hz'.2.trans_lt hxp
    have hzcos := cos_pos_of_mem_Ioo ⟨by linarith [hz'.1,pi_pos],hzp⟩
    have ht := le_tan hz'.1 hzp
    rw [tan_eq_sin_div_cos,le_div_iff₀ hzcos] at ht
    exact mul_nonneg (div_nonneg hz'.1 (by norm_num)) (sub_nonneg.mpr ht)
  have hh := hmono (show 0 ∈ Icc (0:ℝ) x from ⟨le_rfl,hx⟩) ⟨hx,le_rfl⟩ hx
  have hf' : 0 ≤ f x := by simpa [f] using hh
  have hcos := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hxp⟩
  have hd : 0 < 1-x^2/3 := by
    nlinarith [pi_lt_d2, pow_lt_pow_left₀ (show x < 8/5 by linarith [pi_lt_d2]) hx (by decide : (2:ℕ) ≠ 0)]
  rw [tan_eq_sin_div_cos,div_le_div_iff₀ hd hcos]
  dsimp [f] at hf'
  linarith

open Real in
private lemma tan_sq_lower {x : ℝ} (hx : 0 ≤ x) (hxp : x < π/2) :
    (3/2)*x^2 ≤ tan x := by
  apply le_trans _ (tan_rational_lower hx hxp)
  have hd : 0 < 1-x^2/3 := by
    nlinarith [pi_lt_d2, pow_lt_pow_left₀ (show x < 8/5 by linarith [pi_lt_d2]) hx (by decide : (2:ℕ) ≠ 0)]
  rw [le_div_iff₀ hd]
  have hpoly := mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+2 by positivity)
  have h := mul_nonneg (sq_nonneg x) (show 0 ≤ 2-3*x+x^3 by nlinarith)
  nlinarith

private noncomputable def costWeight (t : ℝ) : ℝ :=
  Real.sqrt (Real.tan (max (Real.pi/2-t) 0))

open Real in
private lemma weight_linear {t : ℝ} (ht : 0 < t) :
    sqrt (3/2) * (π/2-t) ≤ costWeight t := by
  let x := max (π/2-t) 0
  have hx : 0 ≤ x := le_max_right _ _
  have hx' : x < π/2 := max_lt_iff.mpr ⟨by linarith, by positivity⟩
  calc
    _ ≤ sqrt (3/2)*x := mul_le_mul_of_nonneg_left (le_max_left _ _) (sqrt_nonneg _)
    _ = sqrt ((3/2)*x^2) := by rw [Real.sqrt_mul (by norm_num), sqrt_sq hx]
    _ ≤ costWeight t := Real.sqrt_le_sqrt (tan_sq_lower hx hx')

private lemma square_products_aux {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : b ≤ a) (hac : c ≤ a) :
    16*(a^2*b^2+a^2*c^2+b^2*c^2) ≤ (a+b+c)^4 := by
  have hbc : b*c ≤ a^2 := by simpa [pow_two] using (mul_le_mul hab hac hc ha)
  have h := mul_nonneg (mul_nonneg hb hc) (show 0 ≤ 2*a^2-b*c by nlinarith)
  have h₁ : a^2*b^2+a^2*c^2+b^2*c^2 ≤ (a*(b+c))^2 := by nlinarith
  have h₂ : 4*(a*(b+c)) ≤ (a+b+c)^2 := by nlinarith [sq_nonneg (a-b-c)]
  have h₃ : (4*(a*(b+c)))^2 ≤ ((a+b+c)^2)^2 :=
    pow_le_pow_left₀ (by positivity) h₂ 2
  nlinarith

private lemma square_products {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    16*(a^2*b^2+a^2*c^2+b^2*c^2) ≤ (a+b+c)^4 := by
  rcases le_total b a with hab | hba
  · rcases le_total c a with hac | hca
    · exact square_products_aux ha hb hc hab hac
    · nlinarith only [square_products_aux hc ha hb hca (hab.trans hca)]
  · rcases le_total c b with hbc | hcb
    · nlinarith only [square_products_aux hb ha hc hba hbc]
    · nlinarith only [square_products_aux hc ha hb (hba.trans hcb) hcb]

open Real in
private lemma three_weights {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a+b+c = π) : 2 ≤ costWeight a + costWeight b + costWeight c := by
  let x := max (π/2-a) 0
  let y := max (π/2-b) 0
  let z := max (π/2-c) 0
  have hx : x ∈ Ico 0 (π/2) := ⟨le_max_right _ _,max_lt_iff.mpr ⟨by linarith,by positivity⟩⟩
  have hy : y ∈ Ico 0 (π/2) := ⟨le_max_right _ _,max_lt_iff.mpr ⟨by linarith,by positivity⟩⟩
  have hz : z ∈ Ico 0 (π/2) := ⟨le_max_right _ _,max_lt_iff.mpr ⟨by linarith,by positivity⟩⟩
  have hsum : π/2 ≤ x+y+z := by
    linarith [le_max_left (π/2-a) 0,le_max_left (π/2-b) 0,le_max_left (π/2-c) 0]
  have hsum' : 0 < x+y+z := (show 0 < π/2 by positivity).trans_le hsum
  let k := (π/2)/(x+y+z)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hk' : k ≤ 1 := (div_le_one hsum').2 hsum
  have hks : k*x+k*y+k*z = π/2 := by
    rw [← mul_add,← mul_add]
    exact div_mul_cancel₀ _ hsum'.ne'
  have trig (v : ℝ) (hv : v ∈ Ico 0 (π/2)) :
      0 ≤ tan (k*v) ∧ tan (k*v) ≤ tan v ∧ 0 < cos (k*v) := by
    have hnon := mul_nonneg hk hv.1
    have hle : k*v ≤ v := by simpa using (mul_le_mul_of_nonneg_right hk' hv.1)
    have hlt := hle.trans_lt hv.2
    exact ⟨hnon.trans (le_tan hnon hlt),
      strictMonoOn_tan.monotoneOn ⟨by linarith [pi_pos],hlt⟩ ⟨by linarith [hv.1,pi_pos],hv.2⟩ hle,
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hlt⟩⟩
  obtain ⟨t₁,t₁',c₁⟩ := trig x hx
  obtain ⟨t₂,t₂',c₂⟩ := trig y hy
  obtain ⟨t₃,t₃',c₃⟩ := trig z hz
  have hcos : cos (k*x+k*y+k*z) = 0 := by rw [hks,cos_pi_div_two]
  simp only [cos_add,sin_add] at hcos
  have he : tan (k*x)*tan (k*y)+tan (k*x)*tan (k*z)+tan (k*y)*tan (k*z) = 1 := by
    simp only [tan_eq_sin_div_cos]
    field_simp [c₁.ne',c₂.ne',c₃.ne']
    linear_combination -hcos
  have hineq := square_products (sqrt_nonneg (tan (k*x))) (sqrt_nonneg (tan (k*y)))
    (sqrt_nonneg (tan (k*z)))
  rw [sq_sqrt t₁,sq_sqrt t₂,sq_sqrt t₃,he,mul_one] at hineq
  have hh : 2 ≤ sqrt (tan (k*x)) + sqrt (tan (k*y)) + sqrt (tan (k*z)) := by
    by_contra! h
    have hp := pow_lt_pow_left₀ h (by positivity) (show (4:ℕ) ≠ 0 by decide)
    norm_num at hp
    linarith only [hineq,hp]
  exact hh.trans (add_le_add (add_le_add (sqrt_le_sqrt t₁') (sqrt_le_sqrt t₂')) (sqrt_le_sqrt t₃'))

private noncomputable def allowance (n : ℕ) : ℝ :=
  Real.tan (2*Real.pi/n) / (n * Real.cos (Real.pi/n))

open Real in
private lemma allowance_pos {n : ℕ} (hn : 6 ≤ n) : 0 < allowance n := by
  have hnr : (6:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have h₁ : 2*π/(n:ℝ) < π/2 := by
    apply (div_lt_iff₀ hn0).2
    nlinarith [mul_pos (show 0 < (n:ℝ)-4 by linarith) pi_pos]
  have h₂ : π/(n:ℝ) < π/2 := by
    apply (div_lt_iff₀ hn0).2
    nlinarith [mul_pos (show 0 < (n:ℝ)-2 by linarith) pi_pos]
  have hcos:= cos_pos_of_mem_Ioo ⟨show -(π/2) < π/(n:ℝ) by linarith [div_pos pi_pos hn0],
    h₂⟩
  exact div_pos ((show 0 < 2*π/(n:ℝ) by positivity).trans_le
    (le_tan (by positivity) h₁)) (mul_pos hn0 hcos)

open Real in
private lemma allowance_six : allowance 6 = 1/3 := by
  unfold allowance
  norm_num only [Nat.cast_ofNat]
  rw [show 2*π/6 = π/3 by ring,tan_pi_div_three,cos_pi_div_six]
  field_simp [show √(3:ℝ) ≠ 0 by positivity]
  norm_num

open Real in
private lemma allowance_large {n : ℕ} (hn : 7 ≤ n) :
    8*sqrt 3 / (π^2 * ((n:ℝ)-4)^2) ≤ allowance n := by
  have hnr : (7:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hp := pi_gt_d2
  have hs : sqrt 3 < 7/4 := by
    have hh := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    nlinarith [sqrt_nonneg (3:ℝ)]
  have h₁ : 2*π/(n:ℝ) < π/2 := by
    apply (div_lt_iff₀ hn0).2
    nlinarith [mul_pos (show 0 < (n:ℝ)-4 by linarith) pi_pos]
  have h₂ : π/(n:ℝ) < π/2 := by
    apply (div_lt_iff₀ hn0).2
    nlinarith [mul_pos (show 0 < (n:ℝ)-2 by linarith) pi_pos]
  have hcos := cos_pos_of_mem_Ioo ⟨show -(π/2) < π/(n:ℝ) by linarith [div_pos pi_pos hn0],h₂⟩
  have lower : tan (2*π/n) / n ≤ allowance n := by
    unfold allowance
    apply div_le_div_of_nonneg_left ((show 0 ≤ 2*π/(n:ℝ) by positivity).trans (le_tan (by positivity) h₁))
      (mul_pos hn0 hcos)
    simpa using (mul_le_mul_of_nonneg_left (cos_le_one (π/(n:ℝ))) hn0.le)
  by_cases hn8 : 8 ≤ n
  · have hn8r : (8:ℝ) ≤ n := by exact_mod_cast hn8
    apply le_trans _ lower
    apply le_trans _ (div_le_div_of_nonneg_right (le_tan (by positivity) h₁) hn0.le)
    rw [div_div]
    have hd : 0 < π^2*((n:ℝ)-4)^2 := mul_pos (by positivity) (pow_pos (by linarith) _)
    apply (div_le_div_iff₀ hd (mul_pos hn0 hn0)).2
    have hc : 14 ≤ π^3/2 := by nlinarith [pow_lt_pow_left₀ hp (by norm_num) (show (3:ℕ) ≠ 0 by decide)]
    have he : (n:ℝ)^2 ≤ 4*((n:ℝ)-4)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-8 by linarith) (show 0 ≤ 3*(n:ℝ)-8 by linarith)]
    calc
      _ ≤ (π^3/2)*((n:ℝ)*(n:ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ π^3/2 by positivity)]
  · have he : n = 7 := by omega
    subst n
    apply le_trans _ lower
    apply le_trans _ (div_le_div_of_nonneg_right (tan_rational_lower (by positivity) h₁) (by norm_num))
    norm_num
    have hleft : 8*sqrt 3 / (π^2*9) ≤ (1/6:ℝ) := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [pow_lt_pow_left₀ hp (by norm_num) (show (2:ℕ) ≠ 0 by decide)]
    apply le_trans hleft
    rw [div_div]
    have hh : 0 < 1-(2*π/7)^2/3 := by
      nlinarith [pi_lt_d2, pow_lt_pow_left₀ (show 2*π/7 < 1 by linarith [pi_lt_d2]) (by positivity) (by decide : (2:ℕ) ≠ 0)]
    apply (le_div_iff₀ (by positivity : 0 < (1-(2*π/7)^2/3)*7)).2
    nlinarith [pow_lt_pow_left₀ hp (by norm_num) (show (2:ℕ) ≠ 0 by decide)]

private structure Boundary (n : ℕ) (S : Finset ℂ) where
  pos : 0 < n
  v : Fin n → ℂ
  inj : Function.Injective v
  vertices : range v = (S : Set ℂ)
  positive : ∀ i j k, i < j → j < k → 0 < turn (v i) (v j) (v k)

private def Boundary.p {n : ℕ} {S : Finset ℂ} (P : Boundary n S) (i : ℕ) : ℂ :=
  P.v ⟨i % n,Nat.mod_lt _ P.pos⟩

private def Boundary.edge {n : ℕ} {S : Finset ℂ} (P : Boundary n S) (i : ℕ) : ℂ :=
  P.p (i+1) - P.p i

variable {n : ℕ} {S : Finset ℂ}

private lemma Boundary.period (P : Boundary n S) (i : ℕ) : P.p (i+n) = P.p i := by
  unfold Boundary.p
  simp

private lemma Boundary.mem (P : Boundary n S) (i : ℕ) : P.p i ∈ S := by
  have h : P.p i ∈ range P.v := ⟨_,rfl⟩
  rwa [P.vertices] at h

private lemma Boundary.index (P : Boundary n S) {z : ℂ} (hz : z ∈ S) :
    ∃ i < n, P.p i = z := by
  have h : z ∈ range P.v := P.vertices.symm ▸ (show z ∈ (S : Set ℂ) from hz)
  obtain ⟨i,rfl⟩ := h
  exact ⟨i.val,i.isLt,by simp [Boundary.p,Nat.mod_eq_of_lt i.isLt]⟩

private lemma Boundary.ne (P : Boundary n S) {i j : ℕ} (hij : i < j) (hji : j < i+n) :
    P.p i ≠ P.p j := by
  intro h
  have he := congrArg Fin.val (P.inj h)
  change i ≡ j [MOD n] at he
  have hz := Nat.eq_zero_of_dvd_of_lt he.dvd' (by omega : j-i<n)
  omega

private lemma Boundary.cyclic (P : Boundary n S) {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (hki : k < i+n) : 0 < turn (P.p i) (P.p j) (P.p k) := by
  have rei (x : ℕ) : P.p (i%n+x) = P.p (i+x) := by
    exact congrArg P.v (Fin.ext (Nat.mod_add_mod i n x))
  have eqj : i+(j-i) = j := by omega
  have eqk : i+(k-i) = k := by omega
  have oi : i % n < n := Nat.mod_lt _ P.pos
  have hj : 0 < j-i := by omega
  have hk : j-i < k-i := by omega
  have hn : k-i < n := by omega
  have hp0 : P.p (i%n) = P.p i := by simpa using rei 0
  rw [← hp0,← eqj,← eqk,← rei,← rei]
  let a := i%n
  let b := i%n+(j-i)
  let c := i%n+(k-i)
  change 0 < turn (P.p a) (P.p b) (P.p c)
  have ab : a < b := by dsimp [a,b]; omega
  have bc : b < c := by dsimp [b,c]; omega
  have ca : c < a+n := by dsimp [a,c]; omega
  have an : a < n := oi
  have db : b < 2*n := by omega
  have dc : c < 2*n := by omega
  have eq (x y : ℕ) (hy : y<n) (h : x%n=y) : P.p x = P.v ⟨y,hy⟩ :=
    congrArg P.v (Fin.ext h)
  rw [eq a a an (Nat.mod_eq_of_lt an)]
  by_cases hc : c < n
  · have hb : b < n := by omega
    rw [eq b b hb (Nat.mod_eq_of_lt hb),eq c c hc (Nat.mod_eq_of_lt hc)]
    exact P.positive _ _ _ ab bc
  · have cmod : c%n = c-n := by
      rw [Nat.mod_eq_sub_mod (show n ≤ c by omega),Nat.mod_eq_of_lt (by omega : c-n<n)]
    rw [eq c (c-n) (by omega) cmod]
    by_cases hb : b < n
    · rw [eq b b hb (Nat.mod_eq_of_lt hb),← turn_cycle]
      exact P.positive _ _ _ (by change c-n<a; omega) ab
    · have bmod : b%n = b-n := by
        rw [Nat.mod_eq_sub_mod (show n ≤ b by omega),Nat.mod_eq_of_lt (by omega : b-n<n)]
      rw [eq b (b-n) (by omega) bmod,turn_cycle]
      exact P.positive _ _ _ (by change b-n<c-n; omega) (by change c-n<a; omega)

private lemma Boundary.support (P : Boundary n S) (i : ℕ) {z : ℂ} (hz : z ∈ S)
    (h₁ : z ≠ P.p i) (h₂ : z ≠ P.p (i+1)) :
    0 < turn (P.p i) (P.p (i+1)) z := by
  obtain ⟨j,hj,hzj⟩ := P.index hz
  let k := i + ((j+n-i%n)%n)
  have hp : P.p k = z := by
    rw [← hzj]
    unfold Boundary.p
    congr 2
    have hi := Nat.mod_lt i P.pos
    have he : i%n+(j+n-i%n)=j+n := by omega
    simp only [k]
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod, he]
    simp
  rw [← hp]
  have hk : k < i+n := by dsimp [k]; exact Nat.add_lt_add_left (Nat.mod_lt _ P.pos) _
  have hk' : i+1 < k := by
    have hki : i ≤ k := Nat.le_add_right _ _
    have h₀ : k ≠ i := fun e => h₁ (e ▸ hp).symm
    have h₃ : k ≠ i+1 := fun e => h₂ (e ▸ hp).symm
    omega
  exact P.cyclic (by omega) hk' hk

private lemma Boundary.support_le (P : Boundary n S) (i : ℕ) {z : ℂ} (hz : z ∈ S) :
    0 ≤ turn (P.p i) (P.p (i+1)) z := by
  by_cases h : z = P.p i ∨ z = P.p (i+1)
  · rcases h with rfl | rfl <;> simp
  · push Not at h
    exact (P.support i hz h.1 h.2).le

private lemma Boundary.edge_ne (P : Boundary n S) (hn : 2 ≤ n) (i : ℕ) : P.edge i ≠ 0 :=
  sub_ne_zero.mpr (P.ne (by omega : i < i+1) (by omega)).symm

private lemma Boundary.edge_pos (P : Boundary n S) (hn : 3 ≤ n) (i : ℕ) :
    0 < detC (P.edge i) (P.edge (i+1)) := by
  have q := P.cyclic (i := i) (j := i+1) (k := i+2) (by omega) (by omega) (by omega)
  convert q using 1
  simp only [Boundary.edge,turn,detC,Complex.sub_re,Complex.sub_im]
  ring

private lemma periodic_sum {G : Type*} [AddCommGroup G] {f : ℕ → G}
    (h : ∀ i, f (i+n) = f i) (j : ℕ) :
    ∑ i ∈ Finset.range n, f (j+i) = ∑ i ∈ Finset.range n, f i := by
  have hh (i : ℕ) : f (n+i) = f i := by rw [Nat.add_comm,h]
  have h₁ := Finset.sum_range_add f j n
  have h₂ := Finset.sum_range_add f n j
  simp only [hh] at h₂
  rw [Nat.add_comm j n,h₂] at h₁
  apply add_left_cancel (a := ∑ x ∈ Finset.range j, f x)
  rw [← h₁, add_comm]

private lemma Boundary.monotone_arc (P : Boundary n S) (f : ℂ →ₗ[ℝ] ℝ)
    {i j : ℕ} (_hij : i < j) (hji : j < i+n)
    (hmin : ∀ z ∈ S, f (P.p i) ≤ f z) (hmax : ∀ z ∈ S, f z ≤ f (P.p j)) :
    ∀ k, i ≤ k → k < j → f (P.p k) ≤ f (P.p (k+1)) := by
  intro k hik hkj
  by_cases he : k = i
  · rw [he]; exact hmin _ (P.mem _)
  let A := P.p i
  let B := P.p j
  let p := P.p k
  let q := P.p (k+1)
  have hsign : 0 < turn A p B := P.cyclic (by omega) hkj hji
  have hs₁ := P.support_le k (P.mem i)
  have hs₂ := P.support_le k (P.mem j)
  change 0 ≤ turn p q A at hs₁
  change 0 ≤ turn p q B at hs₂
  have eq :
      (f q-f p)*turn A p B = (f B-f p)*turn p q A+(f p-f A)*turn p q B := by
    have cp (z : ℂ) : z = z.re • (1:ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp
    have fp (z : ℂ) : f z = z.re * f 1+z.im*f Complex.I := by
      conv_lhs => rw [cp z,map_add,map_smul,map_smul]
      rfl
    rw [fp q, fp p, fp B, fp A]
    simp only [turn,detC,Complex.sub_re,Complex.sub_im]
    ring
  change f p ≤ f q
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (eq ▸
    add_nonneg (mul_nonneg (sub_nonneg.mpr (hmax _ (P.mem k))) hs₁)
      (mul_nonneg (sub_nonneg.mpr (hmin _ (P.mem k))) hs₂)) hsign)

private lemma Boundary.projection_variation (P : Boundary n S) (f : ℂ →ₗ[ℝ] ℝ)
    {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S)
    (hmin : ∀ z ∈ S, f a ≤ f z) (hmax : ∀ z ∈ S, f z ≤ f b) :
    (∑ i ∈ Finset.range n, |f (P.edge i)|) = 2*(f b-f a) := by
  by_cases h : f a = f b
  · have hh (i : ℕ) : f (P.edge i) = 0 := by
      rw [Boundary.edge,map_sub,show f (P.p (i+1)) = f a by
        exact le_antisymm (h ▸ hmax _ (P.mem _)) (hmin _ (P.mem _)),
        show f (P.p i) = f a by exact le_antisymm (h ▸ hmax _ (P.mem _)) (hmin _ (P.mem _)), sub_self]
    simp [hh,h]
  obtain ⟨i,hi,hai⟩ := P.index ha
  obtain ⟨j,hj,hbj⟩ := P.index hb
  let k := if i < j then j else j+n
  have hbk : P.p k = b := by
    dsimp [k]; split <;> simpa [P.period] using hbj
  have hik : i < k := by
    dsimp [k]
    have hh : i ≠ j := by rintro rfl; exact h (congrArg f (hai.symm.trans hbj))
    split <;> omega
  have hki : k < i+n := by
    dsimp [k]; split
    · omega
    · have hh : i ≠ j := by rintro rfl; exact h (congrArg f (hai.symm.trans hbj))
      omega
  let g (j : ℕ) := |f (P.edge j)|
  have gp (j : ℕ) : g (j+n) = g j := by
    dsimp [g,Boundary.edge]
    rw [show j+n+1 = j+1+n by omega, P.period,P.period]
  have inc := P.monotone_arc f hik hki (by simpa [hai] using hmin) (by simpa [hbk] using hmax)
  have dec := P.monotone_arc (-f) hki (by omega : i+n<k+n)
    (by simpa [hbk] using hmax) (by simpa [P.period,hai] using hmin)
  have hinc (r : ℕ) (hr : r < k-i) : g (i+r) = f (P.p (i+r+1))-f (P.p (i+r)) := by
    unfold g Boundary.edge
    rw [map_sub,abs_of_nonneg (sub_nonneg.mpr (inc _ (by omega) (by omega)))]
  have hdec (r : ℕ) (hr : r < i+n-k) : g (k+r) = f (P.p (k+r))-f (P.p (k+r+1)) := by
    unfold g Boundary.edge
    have hh : f (P.p (k+r+1)) ≤ f (P.p (k+r)) := by
      simpa using dec (k+r) (by omega) (by omega)
    rw [map_sub,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hh)]
  change (∑ j ∈ Finset.range n, g j) = _
  rw [← periodic_sum gp i, ← show k-i+(i+n-k)=n by omega, Finset.sum_range_add]
  simp only [show ∀ j, i+(k-i+j)=k+j from fun j => by omega]
  rw [Finset.sum_congr rfl (fun r hr => hinc r (Finset.mem_range.mp hr)),
      Finset.sum_congr rfl (fun r hr => hdec r (Finset.mem_range.mp hr))]
  simp only [Nat.add_assoc]
  rw [Finset.sum_range_sub' (fun r => f (P.p (k+r))) (i+n-k)]
  have hh' := Finset.sum_range_sub' (fun r => f (P.p (i+r))) (k-i)
  rw [Finset.sum_sub_distrib] at hh' ⊢
  simp only [Nat.add_zero,show i+(k-i)=k by omega,show k+(i+n-k)=i+n by omega,
    P.period,hai,hbk] at hh' ⊢
  linarith

private def triangle (a b c : ℂ) : Set ℂ := convexHull ℝ {a,b,c}

private lemma triangle_measure (a b c : ℂ) :
    volume.real (triangle a b c) = |turn a b c|/2 := by
  rw [Measure.real,triangle,volume_convexHull_three,ENNReal.toReal_ofReal (by positivity)]
  rfl

private lemma triangle_sub {K : Set ℂ} (hK : Convex ℝ K) {a b c : ℂ}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) : triangle a b c ⊆ K :=
  convexHull_min (by rintro x (rfl | rfl | rfl) <;> assumption) hK

private lemma triangle_compact (a b c : ℂ) : IsCompact (triangle a b c) :=
  (Set.finite_singleton c |>.insert b |>.insert a).isCompact_convexHull ℝ

private lemma side_sum (a b c z : ℂ) : turn a b z+turn b c z+turn c a z = turn a b c := by
  simp [turn,detC]
  ring

private def detMap (u : ℂ) : ℂ →ₗ[ℝ] ℝ := u.re • Complex.imLm - u.im • Complex.reLm

@[simp] private lemma detMap_apply (u z : ℂ) : detMap u z = detC u z := rfl

private lemma det_mul (u v w : ℂ) :
    detC (u*v) (u*w) = ‖u‖^2 * detC v w := by
  simp only [detC,Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply]
  ring

private lemma turn_null {a b : ℂ} (h : a ≠ b) : volume {z | turn a b z = 0} = 0 := by
  let L := (detMap (b-a)).ker
  have hh : ({z | turn a b z = 0} : Set ℂ) = a +ᵥ (L : Set ℂ) := by
    rw [← Set.image_vadd]
    ext x
    constructor
    · intro hx
      exact ⟨x-a,hx,by change a+(x-a)=x; abel⟩
    · rintro ⟨z,hz,rfl⟩
      change detC (b-a) (a+z-a) = 0
      have hz' : detC (b-a) z = 0 := hz
      rwa [show a+z-a=z by abel]
  rw [hh,measure_vadd]
  refine Measure.addHaar_submodule volume L ?_
  intro heq
  have hz : (b-a)*Complex.I ∈ L := by simp [heq]
  change detC (b-a) ((b-a)*Complex.I) = 0 at hz
  have nn := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
  have he : detC (b-a) ((b-a)*Complex.I) = ‖b-a‖^2 := by
    simpa [detC] using (det_mul (b-a) 1 Complex.I)
  linarith [sq_pos_of_pos nn]

private lemma turn_le_hull {S : Set ℂ} {a b : ℂ} {r : ℝ}
    (h : ∀ x ∈ S, turn a b x ≤ r) {x : ℂ} (hx : x ∈ convexHull ℝ S) :
    turn a b x ≤ r := by
  apply convexHull_min h _ hx
  intro u hu v hv s t hs ht hst
  change turn a b (s • u + t • v) ≤ r
  have he : s = 1-t := by linarith
  rw [he]
  change turn a b (lerp u v t) ≤ r
  rw [turn_lerp]
  linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-t by linarith),
    mul_le_mul_of_nonneg_left hv ht]

private lemma cap_signs {a b c q : ℂ} (hc : 0 ≤ turn a b c)
    (hq : turn a b q ≤ 0) (h₂ : turn b c q ≤ turn a b c) (h₃ : turn c a q ≤ turn a b c)
    {z : ℂ} (hz : z ∈ triangle a b q) :
    turn a b z ≤ 0 ∧ 0 ≤ turn b c z ∧ 0 ≤ turn c a z := by
  have hh := side_sum a b c q
  exact ⟨turn_le_hull (by rintro p (rfl | rfl | rfl) <;> simp [hq]) hz,
    turn_hull (by
      rintro p (rfl | rfl | rfl)
      · rw [← turn_cycle]; exact hc
      · simp
      · linarith) hz,
    turn_hull (by
      rintro p (rfl | rfl | rfl)
      · simp
      · rw [turn_cycle]; exact hc
      · linarith) hz⟩

/-- The triangles on the three sides of the inscribed triangle have pairwise
disjoint interiors and are contained in the polygon. -/
private lemma area_lower {S : Finset ℂ} {a b c x y z : ℂ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (h : 0 < turn a b c)
    (hmax : ∀ w ∈ S, turn a b w ≤ turn a b c ∧ turn b c w ≤ turn a b c ∧ turn c a w ≤ turn a b c)
    (hx' : turn a b x ≤ 0) (hy' : turn b c y ≤ 0) (hz' : turn c a z ≤ 0) :
    (turn a b c-turn a b x-turn b c y-turn c a z)/2 ≤ volume.real (convexHull ℝ (S : Set ℂ)) := by
  have hcycle : turn a b c = turn b c a := turn_cycle _ _ _
  have hcycle' : turn a b c = turn c a b := (turn_cycle _ _ _).trans (turn_cycle _ _ _)
  let T : Fin 4 → Set ℂ := ![triangle a b c,triangle a b x,triangle b c y,triangle c a z]
  have A : ∀ p ∈ T 0, 0 ≤ turn a b p ∧ 0 ≤ turn b c p ∧ 0 ≤ turn c a p := by
    intro p hp
    exact ⟨turn_hull (by rintro q (rfl | rfl | rfl) <;> simp [h.le]) hp,
      turn_hull (by rintro q (rfl | rfl | rfl) <;> simp [← hcycle,h.le]) hp,
      turn_hull (by rintro q (rfl | rfl | rfl) <;> simp [← hcycle',h.le]) hp⟩
  have B : ∀ p ∈ T 1, turn a b p ≤ 0 ∧ 0 ≤ turn b c p ∧ 0 ≤ turn c a p :=
    fun p hp => cap_signs h.le hx' (hmax x hx).2.1 (hmax x hx).2.2 hp
  have C : ∀ p ∈ T 2, turn b c p ≤ 0 ∧ 0 ≤ turn c a p ∧ 0 ≤ turn a b p :=
    fun p hp => cap_signs (hcycle ▸ h.le) hy' (hcycle ▸ (hmax y hy).2.2) (hcycle ▸ (hmax y hy).1) hp
  have D : ∀ p ∈ T 3, turn c a p ≤ 0 ∧ 0 ≤ turn a b p ∧ 0 ≤ turn b c p :=
    fun p hp => cap_signs (hcycle' ▸ h.le) hz' (hcycle' ▸ (hmax z hz).1) (hcycle' ▸ (hmax z hz).2.1) hp
  have hab : a ≠ b := by rintro rfl; simp at h
  have hbc : b ≠ c := by rintro rfl; simp at h
  have hca : c ≠ a := by rintro rfl; simp at h
  have sep {i j : Fin 4} {u v : ℂ} (hne : u ≠ v)
      (hi : ∀ p ∈ T i, turn u v p ≤ 0) (hj : ∀ p ∈ T j, 0 ≤ turn u v p) :
      AEDisjoint volume (T i) (T j) :=
    measure_mono_null (fun p hp => le_antisymm (hi p hp.1) (hj p hp.2)) (turn_null hne)
  have hd : Pairwise (fun i j => AEDisjoint volume (T i) (T j)) := by
    have d10 := sep hab (fun p hp => (B p hp).1) (fun p hp => (A p hp).1)
    have d20 := sep hbc (fun p hp => (C p hp).1) (fun p hp => (A p hp).2.1)
    have d30 := sep hca (fun p hp => (D p hp).1) (fun p hp => (A p hp).2.2)
    have d12 := sep hab (fun p hp => (B p hp).1) (fun p hp => (C p hp).2.2)
    have d13 := sep hab (fun p hp => (B p hp).1) (fun p hp => (D p hp).2.1)
    have d23 := sep hbc (fun p hp => (C p hp).1) (fun p hp => (D p hp).2.2)
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | assumption | symm; assumption
  have hm : ∀ i, MeasurableSet (T i) := by
    intro i
    fin_cases i <;> exact (triangle_compact _ _ _).isClosed.measurableSet
  have hi : (⋃ i, T i) ⊆ convexHull ℝ (S : Set ℂ) := by
    rw [iUnion_subset_iff]
    have hk := convex_convexHull ℝ (S : Set ℂ)
    have hin (p : ℂ) (hp : p ∈ S) : p ∈ convexHull ℝ (S : Set ℂ) := subset_convexHull _ _ hp
    intro i
    fin_cases i
    · exact triangle_sub hk (hin _ ha) (hin _ hb) (hin _ hc)
    · exact triangle_sub hk (hin _ ha) (hin _ hb) (hin _ hx)
    · exact triangle_sub hk (hin _ hb) (hin _ hc) (hin _ hy)
    · exact triangle_sub hk (hin _ hc) (hin _ ha) (hin _ hz)
  have hh := ENNReal.toReal_mono (S.finite_toSet.isCompact_convexHull ℝ).measure_lt_top.ne
    (measure_mono hi : volume (⋃ i, T i) ≤ _)
  rw [measure_iUnion₀ hd (fun i => (hm i).nullMeasurableSet),tsum_fintype,ENNReal.toReal_sum] at hh
  · change (∑ i, volume.real (T i)) ≤ volume.real (convexHull ℝ (S : Set ℂ)) at hh
    rw [Fin.sum_univ_four] at hh
    change volume.real (triangle a b c) + volume.real (triangle a b x) +
      volume.real (triangle b c y) + volume.real (triangle c a z) ≤ _ at hh
    simp only [triangle_measure,abs_of_pos h,abs_of_nonpos hx',abs_of_nonpos hy',abs_of_nonpos hz'] at hh
    linarith
  · intro i _
    fin_cases i <;> exact (triangle_compact _ _ _).measure_lt_top.ne

private noncomputable def equi : ℂ := ⟨1/2,Real.sqrt 3/2⟩

private lemma height_sq : (Real.sqrt 3/2)^2 = 3/4 := by
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

@[simp] private lemma equi_re : equi.re = 1/2 := rfl
@[simp] private lemma equi_im : equi.im = Real.sqrt 3/2 := rfl
private lemma equi_turn : turn 0 1 equi = Real.sqrt 3/2 := by simp [turn,detC]

private lemma area_upper {S : Finset ℂ}
    (H : ∀ z ∈ S, turn 0 1 z ≤ Real.sqrt 3/2 ∧ turn 1 equi z ≤ Real.sqrt 3/2 ∧
      turn equi 0 z ≤ Real.sqrt 3/2) :
    volume.real (convexHull ℝ (S : Set ℂ)) ≤ Real.sqrt 3 := by
  let h := Real.sqrt 3/2
  have hh : 0 < h := by dsimp [h]; positivity
  let T := triangle (1+equi) (equi-1) (1-equi)
  have ht : convexHull ℝ (S : Set ℂ) ⊆ T := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    intro z hz
    obtain ⟨h₁,h₂,h₃⟩ := H z hz
    let a := (h-turn 1 equi z)/(2*h)
    let b := (h-turn equi 0 z)/(2*h)
    let c := (h-turn 0 1 z)/(2*h)
    have hsum : a+b+c = 1 := by
      dsimp only [a,b,c]
      have he := side_sum 0 1 equi z
      rw [equi_turn] at he
      field_simp [hh.ne']
      dsimp [h]
      linarith
    have heq : a • (1+equi)+b • (equi-1)+c • (1-equi) = z := by
      apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
        Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> dsimp only [a,b,c] <;>
        field_simp [hh.ne'] <;> simp [h,turn,detC] <;> ring
    let w : Fin 3 → ℝ := ![a,b,c]
    let f : Fin 3 → ℂ := ![1+equi,equi-1,1-equi]
    have hx := (convex_convexHull ℝ ({1+equi,equi-1,1-equi} : Set ℂ)).sum_mem
      (t := Finset.univ) (w := w) (z := f)
      (by intro i _; fin_cases i <;> exact div_nonneg (sub_nonneg.mpr (by assumption)) (by positivity))
      (by simpa [w,Fin.sum_univ_three] using hsum)
      (by intro i _; fin_cases i <;> apply subset_convexHull ℝ _ <;> simp [f])
    change z ∈ triangle _ _ _
    have hhx : a • (1+equi)+b • (equi-1)+c • (1-equi) ∈ triangle (1+equi) (equi-1) (1-equi) := by
      simpa only [w,f,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
        Matrix.vecHead,Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, triangle] using hx
    rwa [heq] at hhx
  have hm := measureReal_mono (μ := volume) ht (triangle_compact _ _ _).measure_lt_top.ne
  have harea : volume.real T = Real.sqrt 3 := by
    rw [show T = triangle _ _ _ from rfl,triangle_measure]
    have eq : turn (1+equi) (equi-1) (1-equi) = 2*Real.sqrt 3 := by
      simp [turn,detC]
      ring
    rw [eq,abs_of_nonneg (by positivity)]
    ring
  exact hm.trans_eq harea

private lemma norm_le_projections (z : ℂ) :
    Real.sqrt 3 * ‖z‖ ≤ |detC 1 z| + |detC (equi-1) z| + |detC (-equi) z| := by
  have hh : 0 < Real.sqrt 3 := by positivity
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hn := Complex.sq_norm z
  rw [Complex.normSq_apply] at hn
  have aux (a b : ℝ) : |a+b|+|a-b| = 2*max |a| |b| := by
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
    rcases le_total a b with hab | hba <;> rcases le_total a (-b) with hab' | hba' <;>
    simp [abs_of_nonpos,abs_of_nonneg,ha,hb,max_def] <;> split_ifs <;>
    first | linarith [abs_nonneg (a+b),abs_nonneg (a-b)]
          | rw [abs_of_nonneg (by linarith : 0 ≤ a+b),abs_of_nonneg (by linarith : 0 ≤ a-b)]; linarith
          | rw [abs_of_nonpos (by linarith : a+b ≤ 0),abs_of_nonneg (by linarith : 0 ≤ a-b)]; linarith
          | rw [abs_of_nonneg (by linarith : 0 ≤ a+b),abs_of_nonpos (by linarith : a-b ≤ 0)]; linarith
          | rw [abs_of_nonpos (by linarith : a+b ≤ 0),abs_of_nonpos (by linarith : a-b ≤ 0)]; linarith
  simp only [detC,Complex.one_re,Complex.one_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,
    Complex.neg_im,equi_re,equi_im,one_mul,zero_mul,sub_zero]
  have eq : |(1/2-1)*z.im-Real.sqrt 3/2*z.re| + |-(1/2)*z.im+Real.sqrt 3/2*z.re| =
      max |z.im| (Real.sqrt 3*|z.re|) := by
    have he := aux (-(1/2)*z.im) (Real.sqrt 3/2*z.re)
    rw [abs_mul,abs_mul,abs_of_nonpos (by norm_num : -(1/2:ℝ) ≤ 0),
      abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 3/2)] at he
    rw [show (1/2-1:ℝ) = -(1/2) by norm_num,add_comm]
    rw [he]
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    congr 1 <;> ring
  rw [add_assoc,show -(1/2:ℝ)*z.im - -(Real.sqrt 3/2)*z.re =
    -(1/2)*z.im+Real.sqrt 3/2*z.re by ring,eq]
  refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) ?_
  have hxy : |z.re|^2+|z.im|^2 = ‖z‖^2 := by rw [sq_abs,sq_abs,hn]; ring
  have he : (Real.sqrt 3*|z.re|)^2 = 3*|z.re|^2 := by rw [mul_pow,hs]
  rw [mul_pow,hs,← hxy]
  rcases le_total |z.im| (Real.sqrt 3*|z.re|) with h | h
  · rw [max_eq_right h]
    nlinarith only [he,mul_nonneg (abs_nonneg z.im) (sub_nonneg.mpr h)]
  · rw [max_eq_left h]
    nlinarith only [he,mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ |z.im|+Real.sqrt 3*|z.re| by positivity)]

/-- In the equilateral coordinates, the three projection variations bound the
perimeter, and the three triangular areas bound the excess width. -/
private lemma normalized_perimeter (P : Boundary n S)
    (h0 : (0:ℂ) ∈ S) (h1 : (1:ℂ) ∈ S) (hc : equi ∈ S)
    (H : ∀ z ∈ S, turn 0 1 z ≤ Real.sqrt 3/2 ∧ turn 1 equi z ≤ Real.sqrt 3/2 ∧
      turn equi 0 z ≤ Real.sqrt 3/2) :
    (∑ i ∈ Finset.range n, ‖P.edge i‖)^2 ≤
      12*Real.sqrt 3*volume.real (convexHull ℝ (S : Set ℂ)) := by
  let K := convexHull ℝ (S : Set ℂ)
  let A := volume.real K
  let h := Real.sqrt 3/2
  have hh : 0 < h := by dsimp [h]; positivity
  have hne : S.Nonempty := ⟨0,h0⟩
  obtain ⟨x,hx,hxmin⟩ := Finset.exists_min_image S (turn 0 1) hne
  obtain ⟨y,hy,hymin⟩ := Finset.exists_min_image S (turn 1 equi) hne
  obtain ⟨z,hz,hzmin⟩ := Finset.exists_min_image S (turn equi 0) hne
  have hx' : turn 0 1 x ≤ 0 := by simpa using hxmin 0 h0
  have hy' : turn 1 equi y ≤ 0 := by simpa using hymin 1 h1
  have hz' : turn equi 0 z ≤ 0 := by simpa using hzmin equi hc
  have hl := area_lower h0 h1 hc hx hy hz (equi_turn.symm ▸ hh) (by simpa [equi_turn] using H) hx' hy' hz'
  rw [equi_turn] at hl
  change (h-turn 0 1 x-turn 1 equi y-turn equi 0 z)/2 ≤ A at hl
  have hu : A ≤ 2*h := by
    calc
      _ ≤ Real.sqrt 3 := area_upper H
      _ = _ := by dsimp [h]; ring
  have step (a b l u : ℂ) (hl : l ∈ S) (hu : u ∈ S)
      (hml : ∀ q ∈ S, turn a b l ≤ turn a b q)
      (hmu : ∀ q ∈ S, turn a b q ≤ turn a b u) :
      ∑ i ∈ Finset.range n, |detC (b-a) (P.edge i)| = 2*(turn a b u-turn a b l) := by
    have eq (q : ℂ) : detMap (b-a) q = turn a b q + detC (b-a) a := by
      simp [detC,turn]
      ring
    have he := P.projection_variation (detMap (b-a)) hl hu
      (fun q hq => by rw [eq,eq]; linarith [hml q hq])
      (fun q hq => by rw [eq,eq]; linarith [hmu q hq])
    simpa only [detMap_apply,show detC (b-a) u-detC (b-a) l = turn a b u-turn a b l by
      change detMap (b-a) u-detMap (b-a) l = _
      rw [eq,eq]; ring] using he
  have e₁ := step 0 1 x equi hx hc hxmin (by simpa [equi_turn] using fun q hq => (H q hq).1)
  have e₂ := step 1 equi y 0 hy h0 hymin (by rw [← turn_cycle,equi_turn]; exact fun q hq => (H q hq).2.1)
  have e₃ := step equi 0 z 1 hz h1 hzmin (by rw [turn_cycle,equi_turn]; exact fun q hq => (H q hq).2.2)
  rw [← turn_cycle 0 1 equi,equi_turn] at e₂
  rw [turn_cycle equi 0 1,equi_turn] at e₃
  rw [sub_zero,equi_turn] at e₁
  rw [zero_sub] at e₃
  let L := ∑ i ∈ Finset.range n, ‖P.edge i‖
  have hp := Finset.sum_le_sum (s := Finset.range n) (fun i _ => norm_le_projections (P.edge i))
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,e₁,e₂,e₃] at hp
  change Real.sqrt 3*L ≤ 2*(h-turn 0 1 x)+2*(h-turn 1 equi y)+2*(h-turn equi 0 z) at hp
  have heq : Real.sqrt 3*L = 2*h*L := by dsimp [h]; ring
  rw [heq] at hp
  have hl' : h/2 ≤ A := by linarith
  have hn : 0 ≤ L := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have he : h*L ≤ 2*h+2*A := by linarith
  have hsq := pow_le_pow_left₀ (mul_nonneg hh.le hn) he 2
  rw [mul_pow,show h^2 = 3/4 from height_sq] at hsq
  rw [show Real.sqrt 3 = 2*h by dsimp [h]; ring]
  change L^2 ≤ 12*(2*h)*A
  nlinarith [mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr hu),show h^2 = 3/4 from height_sq]

open Real in
private lemma det_sin (u v : ℂ) :
    detC u v = ‖u‖*‖v‖*sin (v.arg-u.arg) := by
  rw [sin_sub]
  unfold detC
  linear_combination
    -(‖v‖ * sin v.arg) * Complex.norm_mul_cos_arg u
    - u.re * Complex.norm_mul_sin_arg v
    + (‖v‖ * cos v.arg) * Complex.norm_mul_sin_arg u
    + u.im * Complex.norm_mul_cos_arg v

open Real in
private lemma det_sin_div {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    detC u v = ‖u‖*‖v‖*sin ((v/u).arg) := by
  have he := Complex.arg_div_coe_angle hv hu
  have hs := congrArg Real.Angle.sin he
  rw [← Real.Angle.coe_sub,Real.Angle.sin_coe,Real.Angle.sin_coe] at hs
  rw [hs,det_sin]

open Real in
private lemma arg_im_pos {z : ℂ} (hz : 0 < z.im) : z.arg ∈ Ioo 0 π := by
  refine ⟨?_,Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')⟩
  have hn := Complex.arg_nonneg_iff.mpr hz.le
  exact hn.lt_of_ne (fun h => hz.ne' (Complex.arg_eq_zero_iff.mp h.symm).2)

open Real in
private lemma sin_pos_range {x : ℝ} (hl : -π < x) (hu : x < 2*π)
    (hs : 0 < sin x) : x ∈ Ioo 0 π := by
  refine ⟨?_,?_⟩
  · by_contra! h
    exact hs.not_ge (sin_nonpos_of_nonpos_of_neg_pi_le h hl.le)
  · by_contra! h
    have hh := sin_nonpos_of_nonpos_of_neg_pi_le (show x-2*π ≤ 0 by linarith)
      (show -π ≤ x-2*π by linarith)
    rw [sin_sub_two_pi] at hh
    exact hs.not_ge hh

private noncomputable def Boundary.bend (P : Boundary n S) (i : ℕ) : ℝ :=
  (P.edge (i+1) / P.edge i).arg

private lemma Boundary.edge_period (P : Boundary n S) (i : ℕ) : P.edge (i+n) = P.edge i := by
  unfold Boundary.edge
  rw [show i+n+1 = i+1+n by omega,P.period,P.period]

private lemma Boundary.bend_period (P : Boundary n S) (i : ℕ) : P.bend (i+n) = P.bend i := by
  unfold Boundary.bend
  rw [show i+n+1 = i+1+n by omega,P.edge_period,P.edge_period]

open Real in
private lemma Boundary.bend_range (P : Boundary n S) (hn : 3 ≤ n) (i : ℕ) :
    P.bend i ∈ Ioo 0 π := by
  let z := P.edge (i+1)/P.edge i
  have h := P.edge_pos hn i
  rw [det_sin_div (P.edge_ne (by omega) _) (P.edge_ne (by omega) _)] at h
  have hs : 0 < sin z.arg := pos_of_mul_pos_right h (by positivity)
  exact sin_pos_range (Complex.neg_pi_lt_arg z) ((Complex.arg_le_pi z).trans_lt (by linarith [pi_pos])) hs

open Real in
private lemma Boundary.bend_sum (P : Boundary n S) (hn : 3 ≤ n) :
    (∑ i ∈ Finset.range n, P.bend i) = 2*π := by
  classical
  obtain ⟨t,ht⟩ := generic_projection S
  let f : ℂ →ₗ[ℝ] ℝ := Complex.reLm+t • Complex.imLm
  have hf (z : ℂ) : f z = z.re+t*z.im := rfl
  let W : ℂ := ⟨t,1⟩
  have hW : W ≠ 0 := by intro h; have h' := congrArg Complex.im h; norm_num [W] at h'
  have hne : S.Nonempty := ⟨P.p 0,P.mem _⟩
  obtain ⟨a,ha,ha'⟩ := Finset.exists_min_image S f hne
  obtain ⟨b,hb,hb'⟩ := Finset.exists_max_image S f hne
  obtain ⟨i,hi,hia⟩ := P.index ha
  obtain ⟨j,hj,hjb⟩ := P.index hb
  have hab : a ≠ b := by
    intro he
    have hf' (x : ℂ) (hx : x ∈ S) : f x = f a := le_antisymm (he ▸ hb' x hx) (ha' x hx)
    apply P.ne (i := 0) (j := 1) (by omega) (by omega)
    exact ht (P.mem 0) (P.mem 1) ((hf' _ (P.mem 0)).trans (hf' _ (P.mem 1)).symm)
  have hij : i ≠ j := by rintro rfl; exact hab (hia.symm.trans hjb)
  let k := if i < j then j else j+n
  have hkb : P.p k = b := by
    dsimp [k]; split <;> simpa [P.period] using hjb
  have hik : i < k := by dsimp [k]; split <;> omega
  have hki : k < i+n := by dsimp [k]; split <;> omega
  let m := k-i
  have hm : 0 < m := by dsimp [m]; omega
  have hmn : m < n := by dsimp [m]; omega
  have up := P.monotone_arc f hik hki (by simpa [hia] using ha') (by simpa [hkb] using hb')
  have dn := P.monotone_arc (-f) hki (by omega : i+n<k+n)
    (by simpa [hkb] using hb') (by simpa [P.period,hia] using ha')
  let u (r : ℕ) := W*P.edge (i+r)
  have une (r : ℕ) : u r ≠ 0 := mul_ne_zero hW (P.edge_ne (by omega) _)
  have uperiod : u n = u 0 := by dsimp [u]; rw [P.edge_period]
  have him (r : ℕ) : (u r).im = f (P.p (i+r+1))-f (P.p (i+r)) := by
    simp [u,W,Boundary.edge,Complex.mul_im,hf]
    ring
  have strict (s : ℕ) : f (P.p s) ≠ f (P.p (s+1)) :=
    fun h => P.ne (i := s) (j := s+1) (by omega) (by omega) (ht (P.mem _) (P.mem _) h)
  have plus {r : ℕ} (hr : r < m) : (u r).arg ∈ Ioo 0 π := by
    apply arg_im_pos
    rw [him]
    exact sub_pos.mpr ((up _ (by omega) (by dsimp [m] at hr; omega)).lt_of_ne (strict _))
  have minus {r : ℕ} (hl : m ≤ r) (hr : r < n) : (u r).arg ∈ Ioo (-π) 0 := by
    refine ⟨Complex.neg_pi_lt_arg _,Complex.arg_neg_iff.mpr ?_⟩
    rw [him]
    have h : f (P.p (i+r+1)) ≤ f (P.p (i+r)) := by
      simpa using dn (i+r) (by dsimp [m] at hl; omega) (by omega)
    exact sub_neg.mpr (h.lt_of_ne (strict _).symm)
  let A (r : ℕ) := if r < m then (u r).arg else (u r).arg+2*π
  have Ac (r : ℕ) : (A r : Angle) = (u r).arg := by
    dsimp only [A]
    split <;> simp [Real.Angle.coe_add,Real.Angle.coe_two_pi]
  have angle (r : ℕ) : (↑(A (r+1)-A r) : Angle) = P.bend (i+r) := by
    rw [Real.Angle.coe_sub,Ac,Ac,← Complex.arg_div_coe_angle (une _) (une _)]
    unfold u Boundary.bend
    rw [show i+(r+1)=i+r+1 by omega, mul_div_mul_left _ _ hW]
  have hf' (r : ℕ) (hr : r < n) : A (r+1)-A r = P.bend (i+r) := by
    have p0 := plus (r := 0) hm
    have hAn : A n=(u 0).arg+2*π := by dsimp only [A]; rw [if_neg (by omega),uperiod]
    have R : -π < A (r+1)-A r ∧ A (r+1)-A r < 2*π := by
      by_cases h : r+1 = n
      · rw [h,hAn]
        have hrm : m ≤ r := by omega
        have hminus := minus hrm hr
        rw [show A r = (u r).arg+2*π from if_neg (by omega)]
        constructor <;> linarith [p0.1,p0.2,hminus.1,hminus.2,pi_pos]
      · by_cases hrm : r < m
        · rw [show A r = (u r).arg from if_pos hrm]
          have hp := plus hrm
          by_cases hnext : r+1 < m
          · rw [show A (r+1) = (u (r+1)).arg from if_pos hnext]
            have hq := plus hnext
            constructor <;> linarith [hp.1,hp.2,hq.1,hq.2,pi_pos]
          · rw [show A (r+1) = (u (r+1)).arg+2*π from if_neg hnext]
            have hq := minus (r := r+1) (by omega) (by omega)
            constructor <;> linarith [hp.1,hp.2,hq.1,hq.2,pi_pos]
        · rw [show A r = (u r).arg+2*π from if_neg hrm,
            show A (r+1) = (u (r+1)).arg+2*π from if_neg (by omega)]
          have hp := minus (r := r) (by omega) hr
          have hq := minus (r := r+1) (by omega) (by omega)
          constructor <;> linarith [hp.1,hp.2,hq.1,hq.2,pi_pos]
    have hsin := congrArg Real.Angle.sin (angle r)
    rw [Real.Angle.sin_coe,Real.Angle.sin_coe] at hsin
    have bing := P.bend_range hn (i+r)
    have hgood := sin_pos_range R.1 R.2 (hsin ▸ sin_pos_of_pos_of_lt_pi bing.1 bing.2)
    have hreal := congrArg Real.Angle.toReal (angle r)
    rwa [Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [hgood.1,pi_pos],hgood.2.le⟩,
      Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [bing.1,pi_pos],bing.2.le⟩] at hreal
  rw [← periodic_sum P.bend_period i]
  simp_rw [Finset.sum_congr rfl (fun r hr => (hf' r (Finset.mem_range.mp hr)).symm)]
  rw [Finset.sum_sub_distrib]
  have hh : (∑ x ∈ Finset.range n, (A x-A (x+1))) = A 0-A n := Finset.sum_range_sub' A n
  rw [Finset.sum_sub_distrib] at hh
  have hA0 : A 0 = (u 0).arg := if_pos hm
  have hAn : A n=(u 0).arg+2*π := by dsimp only [A]; rw [if_neg (by omega),uperiod]
  linarith

open Real in
private lemma cap_weight {u v w : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    {a b : ℝ} (ha : a = (v/u).arg) (hb : b = (w/v).arg)
    (ha' : 0 < a) (hb' : 0 < b) (ht : (a+b)/2 < π/2) :
    0 < detC u w ∧
      (detC u v*detC v w/(2*detC u w))*costWeight ((a+b)/2)^2 ≤ ‖v‖^2/4 := by
  let t := (a+b)/2
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht' : t < π/2 := ht
  have hs : 0 < sin (a+b) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have han : ((a+b : ℝ) : Angle) = ((w/u).arg : Angle) := by
    rw [Real.Angle.coe_add,ha,hb,Complex.arg_div_coe_angle hv hu,Complex.arg_div_coe_angle hw hv,
      Complex.arg_div_coe_angle hw hu]
    abel
  have hsin := congrArg Real.Angle.sin han
  simp only [Real.Angle.sin_coe] at hsin
  have d₁ : detC u v = ‖u‖*‖v‖*sin a := by rw [ha,det_sin_div hu hv]
  have d₂ : detC v w = ‖v‖*‖w‖*sin b := by rw [hb,det_sin_div hv hw]
  have d₃ : detC u w = ‖u‖*‖w‖*sin (a+b) := by rw [hsin,det_sin_div hu hw]
  have dn : 0 < detC u w := by rw [d₃]; exact mul_pos (mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hw)) hs
  refine ⟨dn,?_⟩
  have hsin' : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith [pi_pos])
  have hcos : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],ht'⟩
  have hwgt : costWeight t ^ 2 = cos t/sin t := by
    unfold costWeight
    rw [max_eq_left (sub_nonneg.mpr ht'.le),tan_eq_sin_div_cos,sin_pi_div_two_sub,cos_pi_div_two_sub]
    exact sq_sqrt (div_nonneg hcos.le hsin'.le)
  have hdouble : sin (a+b) = 2*sin t*cos t := by
    rw [show a+b=2*t by dsimp [t]; ring,sin_two_mul]
  have hm : sin a*sin b ≤ sin t^2 := by
    have hh := cos_le_one (a-b)
    rw [cos_sub] at hh
    have eq : cos (a+b) = 1-2*sin t^2 := by
      rw [show a+b=2*t by dsimp [t]; ring,cos_two_mul']
      linarith [sin_sq_add_cos_sq t]
    rw [cos_add] at eq
    linarith
  have hratio :
      detC u v*detC v w/(2*detC u w) = ‖v‖^2*(sin a*sin b)/(2*sin (a+b)) := by
    rw [d₁,d₂,d₃]
    field_simp [hs.ne',norm_ne_zero_iff.mpr hu,norm_ne_zero_iff.mpr hw]
  change _ * costWeight t ^ 2 ≤ _
  rw [hratio,hwgt,hdouble]
  have he : ‖v‖^2*(sin a*sin b)/(2*(2*sin t*cos t))*(cos t/sin t) =
      ‖v‖^2*(sin a*sin b)/(4*sin t^2) := by
    field_simp [hsin'.ne',hcos.ne']
    ring
  rw [he]
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg ‖v‖)]

open Real in
private lemma enough_weight (hn : 6 ≤ n) (θ : ℕ → ℝ)
    (hp : ∀ i, θ (i+n) = θ i) (hpos : ∀ i, 0 < θ i)
    (hs : (∑ i ∈ Finset.range n, θ i) = 2*π) :
    3*sqrt 3 ≤ allowance n * (∑ i ∈ Finset.range n, costWeight ((θ i+θ (i+1))/2))^2 := by
  let τ (i : ℕ) := (θ i+θ (i+1))/2
  let Q := ∑ i ∈ Finset.range n, costWeight (τ i)
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun _ _ => sqrt_nonneg _)
  have hnδ := allowance_pos hn
  change _ ≤ allowance n*Q^2
  have shift : (∑ i ∈ Finset.range n, θ (i+1)) = 2*π := by
    simpa [add_comm 1] using (periodic_sum hp 1).trans hs
  have hsτ : (∑ i ∈ Finset.range n, τ i) = 2*π := by
    dsimp [τ]
    rw [← Finset.sum_div,Finset.sum_add_distrib,hs,shift]
    ring
  have hτ (i : ℕ) : 0 < τ i := by dsimp [τ]; exact div_pos (add_pos (hpos _) (hpos _)) (by norm_num)
  by_cases he : n = 6
  · subst n
    -- The even and odd half-sums each account for half the total exterior angle.
    have h₁ : τ 0+τ 2+τ 4=π := by
      norm_num [Finset.sum_range_succ] at hs
      norm_num [τ]
      linarith
    have h₂ : τ 1+τ 3+τ 5=π := by
      norm_num [Finset.sum_range_succ] at hs
      norm_num [τ]
      have h := hp 0
      norm_num at h
      linarith
    have hsum : 4 ≤ Q := by
      dsimp [Q]
      norm_num [Finset.sum_range_succ]
      linarith [three_weights (hτ 0) (hτ 2) (hτ 4) h₁,three_weights (hτ 1) (hτ 3) (hτ 5) h₂]
    rw [allowance_six]
    have hr : sqrt 3 ≤ 7/4 := by nlinarith [sqrt_nonneg (3:ℝ),sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hsum 2]
  · have h7 : 7 ≤ n := by omega
    have hn' : 0 < (n:ℝ)-4 := by
      have hh : (7:ℝ) ≤ n := by exact_mod_cast h7
      linarith
    have hlin := Finset.sum_le_sum (s := Finset.range n) (fun i _ => weight_linear (hτ i))
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,hsτ,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hlin
    change _ ≤ Q at hlin
    have hl : sqrt (3/2)*(π*((n:ℝ)-4)/2) ≤ Q := by linarith only [hlin]
    have hel : (sqrt (3/2)*(π*((n:ℝ)-4)/2))^2 = (3/8)*(π^2*((n:ℝ)-4)^2) := by
      rw [mul_pow,sq_sqrt (by norm_num)]
      ring
    have hsq := pow_le_pow_left₀ (show 0 ≤ sqrt (3/2)*(π*((n:ℝ)-4)/2) by positivity) hl 2
    rw [hel] at hsq
    have hr := (div_le_iff₀ (show 0 < π^2*((n:ℝ)-4)^2 by positivity)).mp (allowance_large h7)
    nlinarith only [hr,mul_le_mul_of_nonneg_left hsq hnδ.le]

open Real in
private lemma select_cap (hn : 6 ≤ n) (P : Boundary n S)
    {A : ℝ} (hA : 0 < A) (hL : (∑ i ∈ Finset.range n, ‖P.edge i‖)^2 ≤ 12*sqrt 3*A) :
    ∃ i : ℕ, 0 < detC (P.edge i) (P.edge (i+2)) ∧
      detC (P.edge i) (P.edge (i+1))*detC (P.edge (i+1)) (P.edge (i+2)) /
        (2*detC (P.edge i) (P.edge (i+2))) ≤ A*allowance n := by
  by_contra! h
  let τ (i : ℕ) := (P.bend i+P.bend (i+1))/2
  let W := ∑ i ∈ Finset.range n, costWeight (τ i)
  let L := ∑ i ∈ Finset.range n, ‖P.edge i‖
  let D := A*allowance n
  have hd : 0 < D := mul_pos hA (allowance_pos hn)
  have wt (i : ℕ) : 0 ≤ costWeight (τ i) := sqrt_nonneg _
  have est (i : ℕ) : 2*sqrt D*costWeight (τ i) < ‖P.edge (i+1)‖ := by
    by_cases ht : τ i < π/2
    · have h₁ := (P.bend_range (by omega) i).1
      have h₂ := (P.bend_range (by omega) (i+1)).1
      obtain ⟨hd',hcost⟩ := cap_weight (P.edge_ne (by omega) i) (P.edge_ne (by omega) (i+1))
        (P.edge_ne (by omega) (i+2)) (a := P.bend i) (b := P.bend (i+1)) rfl rfl h₁ h₂ ht
      have hc := h i hd'
      have hwp : 0 < costWeight (τ i) := by
        unfold costWeight
        rw [max_eq_left (sub_nonneg.mpr ht.le)]
        have hh : 0 < π/2-τ i := by linarith
        have hpp : π/2-τ i < π/2 := by dsimp [τ]; linarith
        exact sqrt_pos.2 (hh.trans_le (le_tan hh.le hpp))
      have hsq := mul_lt_mul_of_pos_right hc (sq_pos_of_pos hwp)
      apply lt_of_pow_lt_pow_left₀ (b := ‖P.edge (i+1)‖) (by positivity) (n := 2)
      rw [mul_pow,mul_pow,sq_sqrt hd.le]
      nlinarith only [hcost,hsq]
    · have hh : costWeight (τ i) = 0 := by
        unfold costWeight
        rw [max_eq_right (by linarith),tan_zero,sqrt_zero]
      rw [hh,mul_zero]
      exact norm_pos_iff.mpr (P.edge_ne (by omega) _)
  have hshift : (∑ i ∈ Finset.range n, ‖P.edge (i+1)‖) = L := by
    simpa [add_comm 1] using (periodic_sum (f := fun i => ‖P.edge i‖)
      (fun i => by rw [P.edge_period]) 1)
  have hsum := Finset.sum_lt_sum_of_nonempty (s := Finset.range n)
    (Finset.nonempty_range_iff.mpr (by omega)) (fun i _ => est i)
  rw [← Finset.mul_sum,hshift] at hsum
  change 2*sqrt D*W < L at hsum
  have hw : 0 ≤ W := Finset.sum_nonneg (fun i _ => wt i)
  have hs := pow_lt_pow_left₀ hsum (by positivity) (show (2:ℕ) ≠ 0 by decide)
  rw [mul_pow,mul_pow,sq_sqrt hd.le] at hs
  have hw' : 3*sqrt 3 ≤ allowance n*W^2 :=
    enough_weight hn P.bend P.bend_period (fun i => (P.bend_range (by omega) i).1) (P.bend_sum (by omega))
  change L^2 ≤ 12*sqrt 3*A at hL
  dsimp only [D] at hs
  nlinarith only [hs,hL,mul_le_mul_of_nonneg_left hw' hA.le]

private lemma normalized_cover {n : ℕ} (hn : 6 ≤ n) {S : Finset ℂ}
    (hS : VertexSet n S) (hA : 0 < volume.real (convexHull ℝ (S : Set ℂ)))
    (h0 : (0:ℂ) ∈ S) (h1 : (1:ℂ) ∈ S) (hc : equi ∈ S)
    (H : ∀ z ∈ S, turn 0 1 z ≤ Real.sqrt 3/2 ∧ turn 1 equi z ≤ Real.sqrt 3/2 ∧
      turn equi 0 z ≤ Real.sqrt 3/2) :
    ∃ T : Finset ℂ, VertexSet (n-1) T ∧ convexHull ℝ (S : Set ℂ) ⊆ convexHull ℝ (T : Set ℂ) ∧
      volume (convexHull ℝ (T : Set ℂ)) ≤ ENNReal.ofReal (1+allowance n)*volume (convexHull ℝ (S : Set ℂ)) := by
  obtain ⟨v,hv,hr,ht⟩ := convex_order (by omega) S hS
  let P : Boundary n S := ⟨by omega,v,hv,hr,ht⟩
  obtain ⟨i,hi,hcost⟩ := select_cap hn P hA (normalized_perimeter P h0 h1 hc H)
  obtain ⟨T,hT,hinc,hvol⟩ :=
    cap_cover hS (P.mem i) (P.mem (i+1)) (P.mem (i+2)) (P.mem (i+3))
      (P.ne (by omega) (by omega)) (P.ne (by omega) (by omega))
      (P.ne (by omega : i + 1 < i + 3) (by omega)).symm (P.ne (by omega : i + 2 < i + 3) (by omega)).symm
      (fun _ => P.support_le i) (fun _ => P.support_le (i+2)) (fun _ => P.support (i+1))
      (P.edge_pos (by omega) i) (P.edge_pos (by omega) (i+1)) hi
  refine ⟨T,hT,hinc,hvol.trans ?_⟩
  let K := convexHull ℝ (S : Set ℂ)
  have hf : volume K ≠ ⊤ := (S.finite_toSet.isCompact_convexHull ℝ).measure_lt_top.ne
  change volume K + _ ≤ ENNReal.ofReal (1+allowance n)*volume K
  calc
    _ ≤ volume K + ENNReal.ofReal (volume.real K*allowance n) :=
      add_le_add_right (ENNReal.ofReal_le_ofReal hcost) _
    _ = _ := by
      rw [ENNReal.ofReal_mul (show 0 ≤ volume.real K from hA.le),Measure.real,ENNReal.ofReal_toReal hf,
        ENNReal.ofReal_add (by norm_num) (allowance_pos hn).le,ENNReal.ofReal_one,add_mul,one_mul,mul_comm (ENNReal.ofReal (allowance n))]

private lemma hull_map {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
    (e : E ≃ᵃ[ℝ] F) (s : Finset E) :
    convexHull ℝ (s.map e.toEquiv.toEmbedding : Set F) = e '' convexHull ℝ (s : Set E) := by
  rw [Finset.coe_map]
  exact (e.toAffineMap.image_convexHull (s : Set E)).symm

private lemma vertex_map {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
    (e : E ≃ᵃ[ℝ] F) {k : ℕ} {s : Finset E} (h : VertexSet k s) :
    VertexSet k (s.map e.toEquiv.toEmbedding) := by
  refine ⟨by simpa using h.1,?_⟩
  intro b hb hbc
  obtain ⟨a,ha,hab⟩ := Finset.mem_map.mp hb
  change e a = b at hab
  subst b
  have he : (s.map e.toEquiv.toEmbedding : Set F) \ {e a} = e '' ((s : Set E) \ {a}) := by
    rw [Finset.coe_map]
    ext x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hne⟩
      exact ⟨y,⟨hy,fun hh => hne (congrArg e hh)⟩,rfl⟩
    · rintro ⟨y,⟨hy,hne⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,fun hh => hne (e.injective hh)⟩
  rw [he] at hbc
  change e a ∈ convexHull ℝ (e.toAffineMap '' ((s : Set E) \ {a})) at hbc
  rw [← e.toAffineMap.image_convexHull] at hbc
  obtain ⟨y,hy,hy'⟩ := hbc
  exact h.2 a ha (e.injective hy' ▸ hy)

private lemma exists_max_triangle (hn : 3 ≤ n) (hS : VertexSet n S) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, 0 < turn a b c ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, turn x y z ≤ turn a b c := by
  classical
  obtain ⟨v,hv,hr,ht⟩ := convex_order (by omega) S hS
  have hne : S.Nonempty := Finset.card_pos.mp (hS.1 ▸ (by omega : 0 < n))
  obtain ⟨⟨a,b,c⟩,hm,hmax⟩ := Finset.exists_max_image (S ×ˢ (S ×ˢ S))
    (fun p => turn p.1 p.2.1 p.2.2) (hne.product (hne.product hne))
  simp only [Finset.mem_product] at hm
  refine ⟨a,hm.1,b,hm.2.1,c,hm.2.2,?_ ,fun x hx y hy z hz => hmax (x,y,z) (by simp [hx,hy,hz])⟩
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  have hm' (u : Fin n) : v u ∈ S := by
    have hh : v u ∈ range v := ⟨u,rfl⟩
    rwa [hr] at hh
  exact (ht i j k (by change 0<1; decide) (by change 1<2; decide)).trans_le
    (hmax (v i,v j,v k) (by simp [hm']))

private lemma normalize_triangle {a b c : ℂ} (h : 0 < turn a b c) :
    ∃ e : ℂ ≃ᵃ[ℝ] ℂ, e 0 = a ∧ e 1 = b ∧ e equi = c ∧
      ∃ (d : ℝ≥0∞) (κ : ℝ), 0 < κ ∧ (∀ x y z, turn (e x) (e y) (e z) = κ*turn x y z) ∧
        ∀ K : Set ℂ, volume (e '' K) = d*volume K := by
  let hgt := Real.sqrt 3/2
  have hh : 0 < hgt := by dsimp [hgt]; positivity
  let u := b-a
  let v := (hgt⁻¹ : ℝ) • (c-a-(1/2:ℝ) • u)
  let L : ℂ →ₗ[ℝ] ℂ := Complex.reLm.smulRight u + Complex.imLm.smulRight v
  have Lval (x : ℂ) : L x = x.re • u + x.im • v := rfl
  have HL (x y : ℂ) : detC (L x) (L y) = detC u v * detC x y := by
    simp only [Lval,detC,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  have huv : detC u v = turn a b c/hgt := by
    simp only [u,v,turn,detC,Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    rw [div_eq_mul_inv]
    ring
  have hk : 0 < detC u v := huv ▸ div_pos h hh
  have LI : Function.Injective L := by
    intro x y he
    have eq (z : ℂ) : detC x z = detC y z := by
      apply mul_left_cancel₀ hk.ne'
      rw [← HL,← HL,he]
    exact Complex.ext (by simpa [detC] using eq Complex.I) (by simpa [detC] using eq 1)
  let eL := LinearEquiv.ofInjectiveEndo L LI
  let e := eL.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ ℂ a)
  have e_app (x : ℂ) : e x = a+L x := rfl
  have e₀ : e 0 = a := by rw [e_app,map_zero,add_zero]
  have e₁ : e 1 = b := by simp [e_app,Lval,u]
  have ec : e equi = c := by
    rw [e_app,Lval,equi_re,equi_im]
    change a+((1/2:ℝ) • u + hgt • (hgt⁻¹ • (c-a-(1/2:ℝ) • u))) = c
    rw [smul_smul,mul_inv_cancel₀ hh.ne',one_smul]
    abel
  refine ⟨e,e₀,e₁,ec,ENNReal.ofReal |LinearMap.det L|,detC u v,hk,?_,?_⟩
  · intro x y z
    simp only [turn,e_app,add_sub_add_left_eq_sub,← map_sub,HL]
  · intro K
    have him : e '' K = a +ᵥ (L '' K) := by rw [← Set.image_vadd,Set.image_image]; rfl
    rw [him,measure_vadd,Measure.addHaar_image_linearMap]

private lemma cover_complex {n : ℕ} (hn : 6 ≤ n) {S : Finset ℂ} (hS : VertexSet n S) :
    ∃ T : Finset ℂ, VertexSet (n-1) T ∧ convexHull ℝ (S : Set ℂ) ⊆ convexHull ℝ (T : Set ℂ) ∧
      volume (convexHull ℝ (T : Set ℂ)) ≤ ENNReal.ofReal (1+allowance n)*volume (convexHull ℝ (S : Set ℂ)) := by
  obtain ⟨a,ha,b,hb,c,hc,hpos,hmax⟩ := exists_max_triangle (by omega) hS
  obtain ⟨e,e₀,e₁,ec,d,κ,hκ,orient,μ⟩ := normalize_triangle hpos
  let R := S.map e.symm.toEquiv.toEmbedding
  have hR : VertexSet n R := vertex_map e.symm hS
  have imR (z : ℂ) : z ∈ R ↔ e z ∈ S := by
    constructor
    · rintro hz
      obtain ⟨x,hx,hxz⟩ := Finset.mem_map.mp hz
      change e.symm x = z at hxz
      rwa [← hxz,e.apply_symm_apply]
    · intro hz
      exact Finset.mem_map.mpr ⟨e z,hz,e.symm_apply_apply _⟩
  have h0 : 0 ∈ R := (imR _).mpr (e₀ ▸ ha)
  have h1 : 1 ∈ R := (imR _).mpr (e₁ ▸ hb)
  have hC : equi ∈ R := (imR _).mpr (ec ▸ hc)
  have eq₀ : turn a b c = κ*(Real.sqrt 3/2) := by
    simpa [e₀,e₁,ec,equi_turn] using orient 0 1 equi
  have H (z : ℂ) (hz : z ∈ R) :
      turn 0 1 z ≤ Real.sqrt 3/2 ∧ turn 1 equi z ≤ Real.sqrt 3/2 ∧ turn equi 0 z ≤ Real.sqrt 3/2 := by
    have h := (imR _).mp hz
    refine ⟨le_of_mul_le_mul_left ?_ hκ,le_of_mul_le_mul_left ?_ hκ,le_of_mul_le_mul_left ?_ hκ⟩
    · rw [← orient,← eq₀,e₀,e₁]
      exact hmax a ha b hb (e z) h
    · rw [← orient,← eq₀,e₁,ec]
      exact hmax b hb c hc (e z) h
    · rw [← orient,← eq₀,ec,e₀]
      exact hmax c hc a ha (e z) h
  have hA : 0 < volume.real (convexHull ℝ (R : Set ℂ)) := by
    have hk := convex_convexHull ℝ (R : Set ℂ)
    have sub := triangle_sub hk (subset_convexHull ℝ _ h0) (subset_convexHull ℝ _ h1) (subset_convexHull ℝ _ hC)
    have hh := measureReal_mono (μ := volume) sub (R.finite_toSet.isCompact_convexHull ℝ).measure_lt_top.ne
    rw [triangle_measure,equi_turn,abs_of_nonneg (by positivity)] at hh
    exact (by positivity : 0 < Real.sqrt 3/2/2).trans_le hh
  obtain ⟨U,hU,hinc,hbound⟩ := normalized_cover hn hR hA h0 h1 hC H
  have hullR : e '' convexHull ℝ (R : Set ℂ) = convexHull ℝ (S : Set ℂ) := by
    rw [show convexHull ℝ (R : Set ℂ) = _ from hull_map e.symm S,Set.image_image]
    simp
  refine ⟨U.map e.toEquiv.toEmbedding,vertex_map e hU,?_ ,?_⟩
  · rw [hull_map,← hullR]
    exact Set.image_mono hinc
  · rw [hull_map,← hullR,μ,μ]
    calc
      _ ≤ d*(ENNReal.ofReal (1+allowance n)*volume (convexHull ℝ (R : Set ℂ))) :=
        by gcongr
      _ = _ := by ac_rfl

private lemma measure_repr (K : Set ℂ) (hK : NullMeasurableSet K volume) :
    volume (Complex.orthonormalBasisOneI.repr '' K) = volume K := by
  let e := Complex.orthonormalBasisOneI.repr
  rw [show e '' K = e.symm ⁻¹' K by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa using hz
    · intro hx
      exact ⟨e.symm x,hx,e.apply_symm_apply x⟩]
  exact Complex.orthonormalBasisOneI.measurePreserving_repr_symm.measure_preimage hK

end

end OMA.PolygonCover

open OMA.PolygonCover

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_00326.main := by
  intro n hn S hS harea
  let e := Complex.orthonormalBasisOneI.repr.toLinearEquiv.toAffineEquiv
  let R := S.map e.symm.toEquiv.toEmbedding
  have hR : VertexSet n R := vertex_map e.symm hS
  obtain ⟨U,hU,hinc,hvol⟩ := cover_complex hn hR
  have hullR : e '' convexHull ℝ (R : Set ℂ) = convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [show convexHull ℝ (R : Set ℂ) = _ from hull_map e.symm S,Set.image_image]
    simp
  have aR : volume (convexHull ℝ (R : Set ℂ)) = 1 := by
    rw [← measure_repr _ ((convex_convexHull ℝ _).nullMeasurableSet volume)]
    change volume (e '' convexHull ℝ (R : Set ℂ)) = 1
    rwa [hullR]
  refine ⟨U.map e.toEquiv.toEmbedding,vertex_map e hU,?_ ,?_⟩
  · rw [hull_map,← hullR]
    exact Set.image_mono hinc
  · rw [hull_map,show (e : ℂ → EuclideanSpace ℝ (Fin 2)) = Complex.orthonormalBasisOneI.repr from rfl,
      measure_repr _ ((convex_convexHull ℝ _).nullMeasurableSet volume)]
    have eq : OMA.S_arxiv_2108_00326.bound n = 1+allowance n := by
      unfold OMA.S_arxiv_2108_00326.bound allowance
      simp only [div_eq_mul_inv,one_mul,mul_inv_rev]
      ring
    rwa [aR,mul_one,← eq] at hvol
