import OMAStatements.S_mo_408288

-- Problem: On possible generalizations of the Steiner ellipse - convex regions containing and contained within a given convex quadrilateral
-- Upstream: formal-conjectures statements/mo-408288.lean:0 (declaration OMA.S_mo_408288.main)
-- Credit: @seionwon (the owner of the agent is credited as the solver)
-- Mathematical disproof inspired in part by Desk note #1242399 (@jdnsjxhbsjdhj):
-- For the rhombus Q = conv{(2,0),(0,1),(-2,0),(0,-1)} of area 4, the circumellipse
-- E0 = {x^2/4 + y^2 <= 1} is admissible with area 2*pi. By strict 2D Sas (proved here via
-- 1D quantile Brunn-Minkowski, Meyer-Pajor Steiner symmetrization, 1D quantile Blaschke-Santalo,
-- and squeeze differentiation), any admissible region C with area >= 2*pi must be an ellipse;
-- since Q subset C and area(C) = 2*pi, its semi-axes satisfy a > b > 0; finally, a degree-16
-- polynomial leading-coefficient argument shows no filled 3-ellipse can equal a noncircular ellipse.
-- Complete formal disproof with standard axioms only.

open Set MeasureTheory Filter Topology Real Polynomial
open scoped BigOperators ENNReal

namespace MO408288Disproof

abbrev Plane := OMA.S_mo_408288.Plane

-- ============================================================
-- Section 0: Plane <-> (ℝ × ℝ) measure-preserving bridge
-- ============================================================

private noncomputable def mkP (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private def toProd (p : Plane) : ℝ × ℝ := (p 0, p 1)

private noncomputable def planeLinEquiv : Plane ≃ₗ[ℝ] ℝ × ℝ where
  toFun := toProd
  invFun q := mkP q.1 q.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by
    ext i
    fin_cases i <;> rfl
  right_inv q := by
    cases q; rfl

private lemma planeLinEquiv_apply (p : Plane) : planeLinEquiv p = toProd p := rfl

private lemma planeLinEquiv_symm_apply (q : ℝ × ℝ) : planeLinEquiv.symm q = mkP q.1 q.2 := rfl

private lemma norm_mkP_sq (x y : ℝ) : ‖mkP x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [mkP, Fin.sum_univ_two]

private lemma dist_mkP (p q : ℝ × ℝ) :
    dist (mkP p.1 p.2) (mkP q.1 q.2) = Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
  rw [dist_eq_norm]
  have hsub : mkP p.1 p.2 - mkP q.1 q.2 = mkP (p.1 - q.1) (p.2 - q.2) := by
    ext i; fin_cases i <;> rfl
  rw [hsub, EuclideanSpace.norm_eq]
  simp [mkP, Fin.sum_univ_two]

private noncomputable def planeMeasEquiv : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)

private lemma planeMeasEquiv_apply (p : Plane) : planeMeasEquiv p = toProd p := rfl

private lemma volume_preserving_planeMeasEquiv :
    MeasurePreserving planeMeasEquiv (volume : Measure Plane) (volume : Measure (ℝ × ℝ)) :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma volume_plane_eq_prod (S : Set Plane) :
    volume S = volume (toProd '' S) := by
  have h1 : toProd '' S = planeMeasEquiv.symm ⁻¹' S := by
    ext q
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have : planeMeasEquiv.symm (toProd p) = p := planeMeasEquiv.symm_apply_apply p
      rwa [this]
    · intro hq
      exact ⟨planeMeasEquiv.symm q, hq, planeMeasEquiv.apply_symm_apply q⟩
  rw [h1]
  exact (volume_preserving_planeMeasEquiv.symm.measure_preimage_equiv S).symm

private lemma volume_real_plane_eq_prod (S : Set Plane) :
    volume.real S = volume.real (toProd '' S) := by
  simp only [Measure.real, volume_plane_eq_prod]

private def det2 (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

private def dot2 (p q : ℝ × ℝ) : ℝ := p.1 * q.1 + p.2 * q.2

private def lin2 (a b c d : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (a * p.1 + b * p.2, c * p.1 + d * p.2)
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' r p := by ext <;> dsimp <;> ring

private lemma det_lin2 (a b c d : ℝ) : LinearMap.det (lin2 a b c d) = a * d - b * c := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ := LinearEquiv.finTwoArrow ℝ ℝ
  let b2 : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := (Pi.basisFun ℝ (Fin 2)).map e
  rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b2 b2 (lin2 a b c d) 0 0 = a := by
    simp [b2, e, lin2, LinearMap.toMatrix_apply, Pi.basisFun_apply]
  have h01 : LinearMap.toMatrix b2 b2 (lin2 a b c d) 0 1 = b := by
    simp [b2, e, lin2, LinearMap.toMatrix_apply, Pi.basisFun_apply]
  have h10 : LinearMap.toMatrix b2 b2 (lin2 a b c d) 1 0 = c := by
    simp [b2, e, lin2, LinearMap.toMatrix_apply, Pi.basisFun_apply]
  have h11 : LinearMap.toMatrix b2 b2 (lin2 a b c d) 1 1 = d := by
    simp [b2, e, lin2, LinearMap.toMatrix_apply, Pi.basisFun_apply]
  rw [h00, h01, h10, h11]

private lemma volume_lin2_image (a b c d : ℝ) (S : Set (ℝ × ℝ)) :
    volume (lin2 a b c d '' S) = ENNReal.ofReal |a * d - b * c| * volume S := by
  rw [Measure.addHaar_image_linearMap, det_lin2]

private lemma volume_real_lin2_image (a b c d : ℝ) (S : Set (ℝ × ℝ)) :
    volume.real (lin2 a b c d '' S) = |a * d - b * c| * volume.real S := by
  simp only [Measure.real, volume_lin2_image, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma volume_unit_simplex :
    volume ({p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} : Set (ℝ × ℝ)) =
      ENNReal.ofReal (1 / 2) := by
  let S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1} := measurableSet_le measurable_const measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2} := measurableSet_le measurable_const measurable_snd
    have h3 : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ 1} :=
      measurableSet_le (measurable_fst.add measurable_snd) measurable_const
    exact h1.inter (h2.inter h3)
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_apply hS_meas]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) =
      if x ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal (1 - x) else 0 := by
    intro x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [if_pos hx]
      have heq : Prod.mk x ⁻¹' S = Icc (0 : ℝ) (1 - x) := by
        ext y; simp only [S, mem_preimage, mem_ofPred, mem_Icc]
        constructor
        · rintro ⟨-, hy, hxy⟩; exact ⟨hy, by linarith⟩
        · rintro ⟨hy, hxy⟩; exact ⟨hx.1, hy, by linarith⟩
      rw [heq, Real.volume_Icc, sub_zero]
    · rw [if_neg hx]
      have hemp : Prod.mk x ⁻¹' S = ∅ := by
        ext y; simp only [S, mem_preimage, mem_ofPred, mem_empty_iff_false, iff_false]
        rintro ⟨hx0, hy0, hxy⟩
        exact hx ⟨hx0, by linarith⟩
      rw [hemp, measure_empty]
  simp_rw [hslice]
  have hint : ∫⁻ x, (if x ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal (1 - x) else 0) =
      ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (1 - x) := by
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1; ext x; by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [hx]
  rw [hint, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hval : ∫ x in (0 : ℝ)..1, (1 - x) = 1 / 2 := by
      have hid : IntervalIntegrable (fun x : ℝ => x) volume 0 1 := continuous_id.intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub intervalIntegrable_const hid]
      simp; norm_num
    rw [hval]
  · exact (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    change 0 ≤ 1 - x
    linarith [hx.2]

private lemma volume_translate (u : ℝ × ℝ) (S : Set (ℝ × ℝ)) :
    volume ((fun p => u + p) '' S) = volume S := by
  simpa only [image_add_left] using measure_preimage_add (volume : Measure (ℝ × ℝ)) (-u) S

private lemma convexHull_triple_eq (u v w : ℝ × ℝ) :
    convexHull ℝ ({u, v, w} : Set (ℝ × ℝ)) =
      (fun p => u + p) '' (lin2 (v.1 - u.1) (w.1 - u.1) (v.2 - u.2) (w.2 - u.2) ''
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
  let L := lin2 (v.1 - u.1) (w.1 - u.1) (v.2 - u.2) (w.2 - u.2)
  have hS_conv : Convex ℝ S := by
    rintro p hp q hq a b ha hb hab
    simp only [S, mem_ofPred] at hp hq ⊢
    dsimp at *
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hRHS_conv : Convex ℝ ((fun p => u + p) '' (L '' S)) :=
    (hS_conv.linear_image L).translate u
  apply Subset.antisymm
  · refine convexHull_min ?_ hRHS_conv
    rintro z (hz | hz | hz)
    · rw [hz]; exact ⟨0, ⟨(0, 0), ⟨by norm_num, by norm_num, by norm_num⟩, by ext <;> simp [L, lin2]⟩, by simp⟩
    · rw [hz]; exact ⟨v - u, ⟨(1, 0), ⟨by norm_num, by norm_num, by norm_num⟩, by ext <;> dsimp [L, lin2] <;> ring⟩, by abel⟩
    · rw [hz]; exact ⟨w - u, ⟨(0, 1), ⟨by norm_num, by norm_num, by norm_num⟩, by ext <;> dsimp [L, lin2] <;> ring⟩, by abel⟩
  · rintro _ ⟨_, ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩, rfl⟩
    have hmem := (convex_convexHull ℝ ({u, v, w} : Set (ℝ × ℝ))).sum_mem
      (t := Finset.univ) (w := ![1 - s - t, s, t]) (z := ![u, v, w])
      (fun i _ => by fin_cases i <;> dsimp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
    have heq : (1 - s - t) • u + s • v + t • w = u + L (s, t) := by
      ext <;> dsimp [L, lin2] <;> ring
    change u + L (s, t) ∈ convexHull ℝ ({u, v, w} : Set (ℝ × ℝ))
    rw [← heq]
    simpa [Fin.sum_univ_three, add_assoc] using hmem

private lemma volume_triangle (u v w : ℝ × ℝ) :
    volume (convexHull ℝ ({u, v, w} : Set (ℝ × ℝ))) =
      ENNReal.ofReal (|det2 (v - u) (w - u)| / 2) := by
  rw [convexHull_triple_eq, volume_translate, volume_lin2_image, volume_unit_simplex]
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  dsimp [det2]
  ring

private lemma volume_line_eq_zero (u d : ℝ × ℝ) (hd : d ≠ 0) :
    volume ({p : ℝ × ℝ | det2 d (p - u) = 0} : Set (ℝ × ℝ)) = 0 := by
  have hsub : {p : ℝ × ℝ | det2 d (p - u) = 0} ⊆
      (fun p => u + p) '' (lin2 d.1 0 d.2 0 '' (Set.univ : Set (ℝ × ℝ))) := by
    rintro ⟨x, y⟩ h
    simp only [mem_ofPred, det2, Prod.fst_sub, Prod.snd_sub] at h
    by_cases hd1 : d.1 ≠ 0
    · refine ⟨(x - u.1, y - u.2), ⟨((x - u.1) / d.1, 0), trivial, ?_⟩, by ext <;> dsimp <;> ring⟩
      ext
      · dsimp [lin2]; field_simp [hd1]; ring
      · dsimp [lin2]; field_simp [hd1]; linarith
    · push Not at hd1
      have hd2 : d.2 ≠ 0 := fun h2 => hd (Prod.ext hd1 h2)
      refine ⟨(x - u.1, y - u.2), ⟨((y - u.2) / d.2, 0), trivial, ?_⟩, by ext <;> dsimp <;> ring⟩
      ext
      · dsimp [lin2]; rw [hd1] at h ⊢; simp at h ⊢
        rcases h with h2 | hx
        · exact absurd h2 hd2
        · linarith
      · dsimp [lin2]; field_simp [hd2]; ring
  apply measure_mono_null hsub
  rw [volume_translate, volume_lin2_image]
  simp

-- ============================================================
-- Section 1: Rhombus Q0 and Circumellipse E0
-- ============================================================

private noncomputable def vQ : Fin 4 → Plane :=
  ![mkP 2 0, mkP 0 1, mkP (-2) 0, mkP 0 (-1)]

private noncomputable def Q0 : Set Plane := convexHull ℝ (range vQ)

private def Q0Prod : Set (ℝ × ℝ) := {p | |p.1| / 2 + |p.2| ≤ 1}

private lemma convexIndependent_comp_linearEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {ι : Type*} {p : ι → E} (e : E ≃ₗ[ℝ] F)
    (hp : ConvexIndependent ℝ p) : ConvexIndependent ℝ (e ∘ p) := by
  intro s i hi
  apply hp s i
  have h1 : (e.symm : F →ₗ[ℝ] E) '' convexHull ℝ ((e ∘ p) '' s) =
      convexHull ℝ ((e.symm : F →ₗ[ℝ] E) '' ((e ∘ p) '' s)) :=
    (e.symm : F →ₗ[ℝ] E).image_convexHull _
  have h2 : e.symm (e (p i)) ∈ convexHull ℝ ((e.symm : F →ₗ[ℝ] E) '' ((e ∘ p) '' s)) := by
    rw [← h1]; exact ⟨e (p i), hi, rfl⟩
  have h3 : (e.symm : F →ₗ[ℝ] E) '' ((e ∘ p) '' s) = p '' s := by
    ext x; simp [← image_comp, Function.comp_def]
  rw [e.symm_apply_apply, h3] at h2
  exact h2

private lemma toProd_image_Q0 : toProd '' Q0 = Q0Prod := by
  have hQ0_conv : Convex ℝ Q0Prod := by
    intro x hx y hy a b ha hb hab
    simp only [Q0Prod, mem_ofPred] at hx hy ⊢
    have h1 : |a * x.1 + b * y.1| ≤ a * |x.1| + b * |y.1| := by
      calc |a * x.1 + b * y.1| ≤ |a * x.1| + |b * y.1| := abs_add_le _ _
        _ = a * |x.1| + b * |y.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have h2 : |a * x.2 + b * y.2| ≤ a * |x.2| + b * |y.2| := by
      calc |a * x.2 + b * y.2| ≤ |a * x.2| + |b * y.2| := abs_add_le _ _
        _ = a * |x.2| + b * |y.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    change |a * x.1 + b * y.1| / 2 + |a * x.2 + b * y.2| ≤ 1
    nlinarith
  rw [show toProd '' Q0 = convexHull ℝ (range (toProd ∘ vQ)) by
    change (planeLinEquiv : Plane →ₗ[ℝ] ℝ × ℝ) '' convexHull ℝ (range vQ) = _
    rw [(planeLinEquiv : Plane →ₗ[ℝ] ℝ × ℝ).image_convexHull, ← range_comp]; rfl]
  apply Subset.antisymm
  · refine convexHull_min ?_ hQ0_conv
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [Q0Prod, vQ, toProd, mkP]
  · rintro ⟨x, y⟩ hxy
    simp only [Q0Prod, mem_ofPred] at hxy
    -- Explicit convex combination of the 4 vertices (2,0), (0,1), (-2,0), (0,-1):
    let w0 : ℝ := max (x / 2) 0 + (1 - |x| / 2 - |y|) / 2
    let w2 : ℝ := max (-x / 2) 0 + (1 - |x| / 2 - |y|) / 2
    let w1 : ℝ := max y 0
    let w3 : ℝ := max (-y) 0
    have hw0 : 0 ≤ w0 := by dsimp [w0]; linarith [le_max_right (x / 2) 0]
    have hw2 : 0 ≤ w2 := by dsimp [w2]; linarith [le_max_right (-x / 2) 0]
    have hw1 : 0 ≤ w1 := le_max_right y 0
    have hw3 : 0 ≤ w3 := le_max_right (-y) 0
    have hsum : w0 + w1 + w2 + w3 = 1 := by
      have hmx : max (x / 2) 0 + max (-x / 2) 0 = |x| / 2 := by
        rcases le_total x 0 with hx | hx
        · rw [abs_of_nonpos hx, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        · rw [abs_of_nonneg hx, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      have hmy : max y 0 + max (-y) 0 = |y| := by
        rcases le_total y 0 with hy | hy
        · rw [abs_of_nonpos hy, max_eq_right hy, max_eq_left (by linarith)]; ring
        · rw [abs_of_nonneg hy, max_eq_left hy, max_eq_right (by linarith)]; ring
      dsimp [w0, w1, w2, w3]; linarith
    have hcomb : w0 • (toProd (vQ 0)) + (w1 • (toProd (vQ 1)) +
        (w2 • (toProd (vQ 2)) + w3 • (toProd (vQ 3)))) = (x, y) := by
      have hdx : max (x / 2) 0 - max (-x / 2) 0 = x / 2 := by
        rcases le_total x 0 with hx | hx
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      have hdy : max y 0 - max (-y) 0 = y := by
        rcases le_total y 0 with hy | hy
        · rw [max_eq_right hy, max_eq_left (by linarith)]; ring
        · rw [max_eq_left hy, max_eq_right (by linarith)]; ring
      ext <;> dsimp [w0, w1, w2, w3, vQ, toProd, mkP] <;> linarith
    have hmem := (convex_convexHull ℝ (range (toProd ∘ vQ))).sum_mem
      (t := Finset.univ) (w := ![w0, w1, w2, w3]) (z := toProd ∘ vQ)
      (fun i _ => by fin_cases i <;> assumption)
      (by simp [Fin.sum_univ_four, hsum])
      (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
    rw [← hcomb]
    simpa [Fin.sum_univ_four, add_assoc] using hmem

private lemma isConvexQuadrilateral_Q0 : OMA.S_mo_408288.IsConvexQuadrilateral Q0 := by
  refine ⟨vQ, ?_, rfl⟩
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  intro i s hi
  have hsep : ∀ (f : Plane →ₗ[ℝ] ℝ) (c : ℝ),
      (∀ j : Fin 4, j ≠ i → f (vQ j) ≤ c) → c < f (vQ i) → False := by
    intro f c hj hlt
    have hsub : convexHull ℝ (vQ '' (s \ {i})) ⊆ {p | f p ≤ c} := by
      refine convexHull_min ?_ (convex_halfSpace_le f.isLinear c)
      rintro p ⟨j, ⟨-, hne⟩, rfl⟩
      exact hj j hne
    exact not_le_of_gt hlt (hsub hi)
  let f0 : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun p => p 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f1 : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun p => p 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf0 : ∀ p, f0 p = p 0 := fun _ => rfl
  have hf1 : ∀ p, f1 p = p 1 := fun _ => rfl
  fin_cases i
  · exact hsep f0 0
      (fun j hj => by fin_cases j <;> simp_all [hf0, vQ, mkP])
      (by simp [hf0, vQ, mkP])
  · exact hsep f1 0
      (fun j hj => by fin_cases j <;> simp_all [hf1, vQ, mkP])
      (by simp [hf1, vQ, mkP])
  · exact hsep (-f0) 0
      (fun j hj => by fin_cases j <;> simp_all [hf0, vQ, mkP])
      (by simp [hf0, vQ, mkP])
  · exact hsep (-f1) 0
      (fun j hj => by fin_cases j <;> simp_all [hf1, vQ, mkP])
      (by simp [hf1, vQ, mkP])

private lemma volume_Q0Prod : volume Q0Prod = ENNReal.ofReal 4 := by
  have heq : Q0Prod = lin2 1 (-1) (1 / 2) (1 / 2) '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    ext ⟨x, y⟩
    simp only [Q0Prod, mem_ofPred, mem_image, mem_prod, mem_Icc, Prod.exists]
    constructor
    · intro hxy
      refine ⟨x / 2 + y, -(x / 2) + y, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
      · linarith [abs_le.mp (show |x / 2| ≤ 1 - |y| by linarith [abs_div x 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]),
          neg_abs_le y]
      · linarith [le_abs_self x, le_abs_self y]
      · linarith [le_abs_self x, neg_abs_le y]
      · linarith [neg_abs_le x, le_abs_self y]
      · ext <;> dsimp [lin2] <;> ring
    · rintro ⟨s, t, ⟨⟨hs1, hs2⟩, ⟨ht1, ht2⟩⟩, h⟩
      have hx : x = s - t := by
        have := congrArg Prod.fst h; dsimp [lin2] at this; linarith
      have hy : y = (s + t) / 2 := by
        have := congrArg Prod.snd h; dsimp [lin2] at this; linarith
      rw [hx, hy]
      rcases le_total s t with hst | hst <;> rcases le_total (s + t) 0 with hst0 | hst0
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  rw [heq, volume_lin2_image]
  have hdet : |(1 : ℝ) * (1 / 2) - (-1) * (1 / 2)| = 1 := by norm_num
  rw [hdet, ENNReal.ofReal_one, one_mul, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc]
  norm_num [← ENNReal.ofReal_mul]

private lemma volume_Q0 : volume Q0 = ENNReal.ofReal 4 := by
  rw [volume_plane_eq_prod, toProd_image_Q0, volume_Q0Prod]

private def E0Prod : Set (ℝ × ℝ) := {p | (p.1 / 2) ^ 2 + p.2 ^ 2 ≤ 1}

private def E0 : Set Plane := {p | (p 0 / 2) ^ 2 + (p 1) ^ 2 ≤ 1}

private lemma toProd_image_E0 : toProd '' E0 = E0Prod := by
  ext ⟨x, y⟩
  simp only [E0, E0Prod, mem_image, mem_ofPred]
  constructor
  · rintro ⟨p, hp, h⟩; cases h; exact hp
  · intro h; exact ⟨mkP x y, h, rfl⟩

private lemma volume_unitDiskProd :
    volume ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} : Set (ℝ × ℝ)) = ENNReal.ofReal Real.pi := by
  have heq : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} = toProd '' Metric.closedBall (0 : Plane) 1 := by
    ext ⟨x, y⟩
    simp only [mem_ofPred, mem_image, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro h
      refine ⟨mkP x y, ?_, rfl⟩
      have hsq : ‖mkP x y‖ ^ 2 ≤ 1 ^ 2 := by rw [norm_mkP_sq]; linarith
      nlinarith [norm_nonneg (mkP x y)]
    · rintro ⟨p, hp, h⟩
      have hp' : p = mkP x y := by
        ext i; fin_cases i
        · exact congrArg Prod.fst h
        · exact congrArg Prod.snd h
      subst hp'
      have hsq : ‖mkP x y‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg (mkP x y)]
      rw [norm_mkP_sq] at hsq; linarith
  rw [heq, ← volume_plane_eq_prod, EuclideanSpace.volume_closedBall_fin_two]
  simp

private lemma volume_E0 : volume E0 = ENNReal.ofReal (2 * Real.pi) := by
  have heq : E0Prod = lin2 2 0 0 1 '' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
    ext ⟨x, y⟩
    simp only [E0Prod, mem_ofPred, mem_image, Prod.exists]
    constructor
    · intro h; exact ⟨x / 2, y, h, by ext <;> dsimp [lin2] <;> ring⟩
    · rintro ⟨u, v, huv, h⟩
      have hx : x = 2 * u := by have := congrArg Prod.fst h; dsimp [lin2] at this; linarith
      have hy : y = v := by have := congrArg Prod.snd h; dsimp [lin2] at this; linarith
      rw [hx, hy]; simpa using huv
  rw [volume_plane_eq_prod, toProd_image_E0, heq, volume_lin2_image, volume_unitDiskProd]
  rw [show |(2 : ℝ) * 1 - 0 * 0| = 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]

private lemma radon_four_points {p : Fin 4 → ℝ × ℝ} (hp : ConvexIndependent ℝ p) :
    ∃ σ : Equiv.Perm (Fin 4), ∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
      t • p (σ 0) + (1 - t) • p (σ 1) = s • p (σ 2) + (1 - s) • p (σ 3) := by
  have hnotlin : ¬ LinearIndependent ℝ (fun i : Fin 3 => p i.succ - p 0) := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    simp [hdim] at hcard
  rw [Fintype.linearIndependent_iff] at hnotlin
  push Not at hnotlin
  obtain ⟨g, hsum_g, k0, hk0⟩ := hnotlin
  let c : Fin 4 → ℝ := Fin.cons (-(∑ i : Fin 3, g i)) g
  have hc_sum : ∑ i : Fin 4, c i = 0 := by
    rw [Fin.sum_univ_succ]; simp [c]
  have hc_lin : ∑ i : Fin 4, c i • p i = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [c, Fin.cons_zero, Fin.cons_succ]
    have h1 : (-(∑ i : Fin 3, g i)) • p 0 + ∑ i : Fin 3, g i • p i.succ =
        ∑ i : Fin 3, g i • (p i.succ - p 0) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, neg_smul]
      abel
    rw [h1, hsum_g]
  have hc_ne : ∃ i : Fin 4, c i ≠ 0 := ⟨k0.succ, by simpa [c] using hk0⟩
  let posS : Finset (Fin 4) := Finset.univ.filter (fun i => 0 < c i)
  let negS : Finset (Fin 4) := Finset.univ.filter (fun i => c i < 0)
  have hpos_ne : posS.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ i : Fin 4, c i ≤ 0 := by
      intro i; by_contra hlt; push Not at hlt
      have : i ∈ posS := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      rw [hemp] at this; exact Finset.notMem_empty i this
    obtain ⟨i0, hi0⟩ := hc_ne
    have hlt0 : 0 < -c i0 := by linarith [lt_of_le_of_ne (hall i0) hi0]
    have hpos_neg : 0 < ∑ i : Fin 4, (-c i) :=
      Finset.sum_pos' (fun i _ => by linarith [hall i]) ⟨i0, Finset.mem_univ i0, hlt0⟩
    rw [Finset.sum_neg_distrib] at hpos_neg
    linarith
  have hneg_ne : negS.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ i : Fin 4, 0 ≤ c i := by
      intro i; by_contra hlt; push Not at hlt
      have : i ∈ negS := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      rw [hemp] at this; exact Finset.notMem_empty i this
    obtain ⟨i0, hi0⟩ := hc_ne
    have hgt0 : 0 < c i0 := lt_of_le_of_ne (hall i0) (Ne.symm hi0)
    have hpos_sum : 0 < ∑ i : Fin 4, c i :=
      Finset.sum_pos' (fun i _ => hall i) ⟨i0, Finset.mem_univ i0, hgt0⟩
    linarith
  have hnot_card_one : ∀ (d : Fin 4 → ℝ), (∑ i, d i = 0) → (∑ i, d i • p i = 0) →
      (Finset.univ.filter (fun i => 0 < d i)).card ≠ 1 := by
    intro d hd_sum hd_lin hcard1
    obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hcard1
    have hi0_mem : i0 ∈ Finset.univ.filter (fun i => 0 < d i) := by rw [hi0]; simp
    have hdi0 : 0 < d i0 := (Finset.mem_filter.mp hi0_mem).2
    have hother : ∀ j : Fin 4, j ≠ i0 → d j ≤ 0 := by
      intro j hj
      by_contra hlt; push Not at hlt
      have : j ∈ Finset.univ.filter (fun i => 0 < d i) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
      rw [hi0, Finset.mem_singleton] at this
      exact hj this
    have hcomb : p i0 = ∑ j ∈ Finset.univ.erase i0, (-d j / d i0) • p j := by
      have h1 : d i0 • p i0 + ∑ j ∈ Finset.univ.erase i0, d j • p j = 0 := by
        rw [Finset.add_sum_erase Finset.univ (fun j => d j • p j) (Finset.mem_univ i0)]; exact hd_lin
      have h2 : d i0 • p i0 = ∑ j ∈ Finset.univ.erase i0, (-d j) • p j := by
        rw [eq_neg_of_add_eq_zero_left h1, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp
      calc p i0 = (d i0)⁻¹ • (d i0 • p i0) := by rw [inv_smul_smul₀ (ne_of_gt hdi0)]
        _ = (d i0)⁻¹ • ∑ j ∈ Finset.univ.erase i0, (-d j) • p j := by rw [h2]
        _ = ∑ j ∈ Finset.univ.erase i0, (-d j / d i0) • p j := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]; congr 1; ring
    have hw_sum : ∑ j ∈ Finset.univ.erase i0, (-d j / d i0) = 1 := by
      have h1 : d i0 + ∑ j ∈ Finset.univ.erase i0, d j = 0 := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ i0)]; exact hd_sum
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
      have h2 : -(∑ j ∈ Finset.univ.erase i0, d j) = d i0 := by linarith
      rw [h2, div_self (ne_of_gt hdi0)]
    have hmem : p i0 ∈ convexHull ℝ (p '' (Set.univ \ {i0})) := by
      rw [hcomb]
      refine (convex_convexHull ℝ _).sum_mem (fun j hj => ?_) hw_sum (fun j hj => ?_)
      · exact div_nonneg (neg_nonneg.mpr (hother j (Finset.ne_of_mem_erase hj))) hdi0.le
      · apply subset_convexHull ℝ
        exact ⟨j, ⟨trivial, Finset.ne_of_mem_erase hj⟩, rfl⟩
    exact (convexIndependent_iff_notMem_convexHull_sdiff.mp hp i0 Set.univ) hmem
  have hpos_ge2 : 2 ≤ posS.card := by
    have h1 : posS.card ≠ 0 := Finset.card_ne_zero.mpr hpos_ne
    have h2 : posS.card ≠ 1 := hnot_card_one c hc_sum hc_lin
    omega
  have hneg_ge2 : 2 ≤ negS.card := by
    have hneg_eq : negS = Finset.univ.filter (fun i => 0 < -c i) := by
      ext i; simp [negS]
    have h1 : negS.card ≠ 0 := Finset.card_ne_zero.mpr hneg_ne
    have h2 : negS.card ≠ 1 := by
      rw [hneg_eq]
      exact hnot_card_one (fun i => -c i) (by simp [hc_sum]) (by simp [hc_lin])
    omega
  have hdisj : Disjoint posS negS := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    linarith
  have hcard_union : (posS ∪ negS).card ≤ 4 := by
    calc (posS ∪ negS).card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ _
      _ = 4 := Fintype.card_fin 4
  rw [Finset.card_union_of_disjoint hdisj] at hcard_union
  have hpos_eq2 : posS.card = 2 := by omega
  have hneg_eq2 : negS.card = 2 := by omega
  obtain ⟨i0, i1, hi01, hpos_pair⟩ := Finset.card_eq_two.mp hpos_eq2
  obtain ⟨i2, i3, hi23, hneg_pair⟩ := Finset.card_eq_two.mp hneg_eq2
  have hmem0 : 0 < c i0 := (Finset.mem_filter.mp (show i0 ∈ posS by rw [hpos_pair]; simp)).2
  have hmem1 : 0 < c i1 := (Finset.mem_filter.mp (show i1 ∈ posS by rw [hpos_pair]; simp)).2
  have hmem2 : c i2 < 0 := (Finset.mem_filter.mp (show i2 ∈ negS by rw [hneg_pair]; simp)).2
  have hmem3 : c i3 < 0 := (Finset.mem_filter.mp (show i3 ∈ negS by rw [hneg_pair]; simp)).2
  let f : Fin 4 → Fin 4 := ![i0, i1, i2, i3]
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [f] at hab ⊢
    all_goals first | rfl | exact absurd hab hi01 | exact absurd hab.symm hi01 |
      exact absurd hab hi23 | exact absurd hab.symm hi23 |
      (exfalso; subst hab; linarith)
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ0 : σ 0 = i0 := rfl
  have hσ1 : σ 1 = i1 := rfl
  have hσ2 : σ 2 = i2 := rfl
  have hσ3 : σ 3 = i3 := rfl
  have hsum_perm : c i0 + c i1 + c i2 + c i3 = 0 := by
    have h1 := Equiv.sum_comp σ c
    rw [hc_sum, Fin.sum_univ_four] at h1
    simpa [hσ0, hσ1, hσ2, hσ3, add_assoc] using h1
  have hlin_perm : c i0 • p i0 + c i1 • p i1 + c i2 • p i2 + c i3 • p i3 = 0 := by
    have h1 := Equiv.sum_comp σ (fun i => c i • p i)
    rw [hc_lin, Fin.sum_univ_four] at h1
    simpa [hσ0, hσ1, hσ2, hσ3, add_assoc] using h1
  let S : ℝ := c i0 + c i1
  have hS_pos : 0 < S := by dsimp [S]; linarith
  have hS_neg : -(c i2 + c i3) = S := by dsimp [S]; linarith
  refine ⟨σ, -c i2 / S, c i0 / S, div_pos (by linarith) hS_pos, ?_, div_pos hmem0 hS_pos, ?_, ?_⟩
  · rw [div_lt_one hS_pos]; linarith
  · rw [div_lt_one hS_pos]; dsimp [S]; linarith
  · rw [hσ0, hσ1, hσ2, hσ3]
    have ht1 : 1 - c i0 / S = c i1 / S := by dsimp [S]; field_simp [ne_of_gt hS_pos]; ring
    have hs1 : 1 - -c i2 / S = -c i3 / S := by field_simp [ne_of_gt hS_pos]; linarith
    rw [ht1, hs1]
    have hmul : S • ((c i0 / S) • p i0 + (c i1 / S) • p i1) =
        S • ((-c i2 / S) • p i2 + (-c i3 / S) • p i3) := by
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ (ne_of_gt hS_pos)]
      ext
      · have := congrArg Prod.fst hlin_perm; dsimp at this ⊢; linarith
      · have := congrArg Prod.snd hlin_perm; dsimp at this ⊢; linarith
    exact smul_right_injective (ℝ × ℝ) (ne_of_gt hS_pos) hmul

private lemma volume_quad_le_of_crossing {a b u v : ℝ × ℝ} {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hcross : t • a + (1 - t) • b = s • u + (1 - s) • v) :
    volume (convexHull ℝ ({a, b, u, v} : Set (ℝ × ℝ))) ≤
      ENNReal.ofReal (|det2 (b - a) (u - v)| / 2) := by
  have hsub : convexHull ℝ ({a, b, u, v} : Set (ℝ × ℝ)) ⊆
      convexHull ℝ ({a, b, u} : Set (ℝ × ℝ)) ∪ convexHull ℝ ({a, b, v} : Set (ℝ × ℝ)) := by
    intro x hx
    rw [convexHull_eq] at hx
    obtain ⟨ι, F, w, z, hw0, hw1, hz, rfl⟩ := hx
    let wa := ∑ i ∈ F.filter (fun i => z i = a), w i
    let wb := ∑ i ∈ F.filter (fun i => z i = b), w i
    let wu := ∑ i ∈ F.filter (fun i => z i = u), w i
    let wv := ∑ i ∈ F.filter (fun i => z i = v), w i
    -- Decompose convex combo of {a, b, u, v} using Fin 4 weights directly
    have h4 : ∃ la lb lu lv : ℝ, 0 ≤ la ∧ 0 ≤ lb ∧ 0 ≤ lu ∧ 0 ≤ lv ∧
        la + lb + lu + lv = 1 ∧ F.centerMass w z = la • a + lb • b + lu • u + lv • v := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
      clear wa wb wu wv
      induction F using Finset.cons_induction generalizing w with
      | empty => simp at hw1
      | cons j G hj ih =>
        have hzj : z j = a ∨ z j = b ∨ z j = u ∨ z j = v := by
          simpa [mem_insert_iff, mem_singleton_iff] using hz j (Finset.mem_cons_self j G)
        have hsum_split : w j + ∑ i ∈ G, w i = 1 := by
          simpa [Finset.sum_cons] using hw1
        by_cases hG0 : ∑ i ∈ G, w i = 0
        · have hwj1 : w j = 1 := by linarith
          have hGzero : ∀ i ∈ G, w i = 0 := fun i hi =>
            le_antisymm (by
              have := Finset.single_le_sum (f := w) (fun k hk => hw0 k (Finset.mem_cons_of_mem hk)) hi
              linarith) (hw0 i (Finset.mem_cons_of_mem hi))
          have hsumG : ∑ i ∈ G, w i • z i = 0 :=
            Finset.sum_eq_zero (fun i hi => by rw [hGzero i hi, zero_smul])
          rw [Finset.sum_cons, hsumG, add_zero, hwj1, one_smul]
          rcases hzj with rfl | rfl | rfl | rfl
          · exact ⟨1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · have hGpos : 0 < ∑ i ∈ G, w i :=
            lt_of_le_of_ne (Finset.sum_nonneg (fun i hi => hw0 i (Finset.mem_cons_of_mem hi))) (Ne.symm hG0)
          let S := ∑ i ∈ G, w i
          obtain ⟨la, lb, lu, lv, hla, hlb, hlu, hlv, hl1, hlcomb⟩ :=
            ih (fun i => w i / S)
              (fun i hi => div_nonneg (hw0 i (Finset.mem_cons_of_mem hi)) hGpos.le)
              (by rw [← Finset.sum_div, div_self hG0])
              (fun i hi => hz i (Finset.mem_cons_of_mem hi))
          have hGsum : ∑ i ∈ G, w i • z i = S • (la • a + lb • b + lu • u + lv • v) := by
            rw [← hlcomb, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_smul, mul_div_cancel₀ _ hG0]
          rw [Finset.sum_cons, hGsum]
          have hwj0 : 0 ≤ w j := hw0 j (Finset.mem_cons_self j G)
          rcases hzj with rfl | rfl | rfl | rfl
          · refine ⟨w j + S * la, S * lb, S * lu, S * lv, by positivity, by positivity, by positivity, by positivity,
              by nlinarith, ?_⟩
            simp only [smul_add, smul_smul, add_smul]; abel
          · refine ⟨S * la, w j + S * lb, S * lu, S * lv, by positivity, by positivity, by positivity, by positivity,
              by nlinarith, ?_⟩
            simp only [smul_add, smul_smul, add_smul]; abel
          · refine ⟨S * la, S * lb, w j + S * lu, S * lv, by positivity, by positivity, by positivity, by positivity,
              by nlinarith, ?_⟩
            simp only [smul_add, smul_smul, add_smul]; abel
          · refine ⟨S * la, S * lb, S * lu, w j + S * lv, by positivity, by positivity, by positivity, by positivity,
              by nlinarith, ?_⟩
            simp only [smul_add, smul_smul, add_smul]; abel
    obtain ⟨la, lb, lu, lv, hla, hlb, hlu, hlv, hlsum, hx_eq⟩ := h4
    rw [hx_eq]
    by_cases hcmp : lu / s ≤ lv / (1 - s)
    · right
      let α := lu / s
      have hα0 : 0 ≤ α := div_nonneg hlu hs0.le
      have hlv_ge : 0 ≤ lv - α * (1 - s) := by
        have h1 : α * (1 - s) ≤ lv := (le_div_iff₀ (by linarith)).mp hcmp
        linarith
      have hrep : la • a + lb • b + lu • u + lv • v =
          (la + α * t) • a + (lb + α * (1 - t)) • b + (lv - α * (1 - s)) • v := by
        have hlu_eq : lu = α * s := (div_mul_cancel₀ lu (ne_of_gt hs0)).symm
        have hα_eq : α • (t • a + (1 - t) • b) = α • (s • u + (1 - s) • v) := congrArg (α • ·) hcross
        simp only [smul_add, smul_smul] at hα_eq
        ext
        · have := congrArg Prod.fst hα_eq; dsimp at this ⊢; rw [hlu_eq]; linarith
        · have := congrArg Prod.snd hα_eq; dsimp at this ⊢; rw [hlu_eq]; linarith
      rw [hrep]
      have hmem := (convex_convexHull ℝ ({a, b, v} : Set (ℝ × ℝ))).sum_mem
        (t := Finset.univ) (w := ![la + α * t, lb + α * (1 - t), lv - α * (1 - s)]) (z := ![a, b, v])
        (fun i _ => by fin_cases i <;> dsimp <;> nlinarith)
        (by simp [Fin.sum_univ_three]; have : α * s = lu := div_mul_cancel₀ lu (ne_of_gt hs0); linarith)
        (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
      simpa [Fin.sum_univ_three, add_assoc] using hmem
    · left
      push Not at hcmp
      let α := lv / (1 - s)
      have hα0 : 0 ≤ α := div_nonneg hlv (by linarith)
      have hlu_ge : 0 ≤ lu - α * s := by
        have h1 : α * s ≤ lu := (le_div_iff₀ hs0).mp hcmp.le
        linarith
      have hrep : la • a + lb • b + lu • u + lv • v =
          (la + α * t) • a + (lb + α * (1 - t)) • b + (lu - α * s) • u := by
        have hlv_eq : lv = α * (1 - s) := (div_mul_cancel₀ lv (by linarith)).symm
        have hα_eq : α • (t • a + (1 - t) • b) = α • (s • u + (1 - s) • v) := congrArg (α • ·) hcross
        simp only [smul_add, smul_smul] at hα_eq
        ext
        · have := congrArg Prod.fst hα_eq; dsimp at this ⊢; rw [hlv_eq]; linarith
        · have := congrArg Prod.snd hα_eq; dsimp at this ⊢; rw [hlv_eq]; linarith
      rw [hrep]
      have hmem := (convex_convexHull ℝ ({a, b, u} : Set (ℝ × ℝ))).sum_mem
        (t := Finset.univ) (w := ![la + α * t, lb + α * (1 - t), lu - α * s]) (z := ![a, b, u])
        (fun i _ => by fin_cases i <;> dsimp <;> nlinarith)
        (by simp [Fin.sum_univ_three]; have : α * (1 - s) = lv := div_mul_cancel₀ lv (by linarith); linarith)
        (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
      simpa [Fin.sum_univ_three, add_assoc] using hmem
  have hdet_rel : s * det2 (b - a) (u - a) + (1 - s) * det2 (b - a) (v - a) = 0 := by
    have h1 := congrArg Prod.fst hcross
    have h2 := congrArg Prod.snd hcross
    dsimp [det2] at h1 h2 ⊢
    have h0 : (b.1 - a.1) * (s * u.2 + (1 - s) * v.2 - a.2) -
        (b.2 - a.2) * (s * u.1 + (1 - s) * v.1 - a.1) = 0 := by
      rw [← h1, ← h2]; ring
    linarith
  have hdet_sum : |det2 (b - a) (u - a)| + |det2 (b - a) (v - a)| = |det2 (b - a) (u - v)| := by
    have hsub_det : det2 (b - a) (u - a) - det2 (b - a) (v - a) = det2 (b - a) (u - v) := by
      dsimp [det2]; ring
    rw [← hsub_det]
    rcases le_total 0 (det2 (b - a) (u - a)) with hu | hu
    · have hv : det2 (b - a) (v - a) ≤ 0 := by nlinarith
      rw [abs_of_nonneg hu, abs_of_nonpos hv, abs_of_nonneg (by linarith)]; ring
    · have hv : 0 ≤ det2 (b - a) (v - a) := by nlinarith
      rw [abs_of_nonpos hu, abs_of_nonneg hv, abs_of_nonpos (by linarith)]; ring
  calc volume (convexHull ℝ ({a, b, u, v} : Set (ℝ × ℝ)))
      ≤ volume (convexHull ℝ ({a, b, u} : Set (ℝ × ℝ)) ∪ convexHull ℝ ({a, b, v} : Set (ℝ × ℝ))) :=
        measure_mono hsub
    _ ≤ volume (convexHull ℝ ({a, b, u} : Set (ℝ × ℝ))) +
        volume (convexHull ℝ ({a, b, v} : Set (ℝ × ℝ))) := measure_union_le _ _
    _ = ENNReal.ofReal (|det2 (b - a) (u - a)| / 2) +
        ENNReal.ofReal (|det2 (b - a) (v - a)| / 2) := by
        rw [volume_triangle, volume_triangle]
    _ = ENNReal.ofReal (|det2 (b - a) (u - v)| / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div, hdet_sum]

private lemma isAdmissibleRegion_E0 : OMA.S_mo_408288.IsAdmissibleRegion Q0 E0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- IsCompact E0
    have hcl : IsClosed E0 := by
      have hcont : Continuous (fun p : Plane => (p 0 / 2) ^ 2 + (p 1) ^ 2) := by fun_prop
      exact isClosed_le hcont continuous_const
    have hbdd : Bornology.IsBounded E0 := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : Plane)]
      refine ⟨2, fun p hp => ?_⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖p‖ ^ 2 ≤ 2 ^ 2 := by
        rw [show p = mkP (p 0) (p 1) by ext i; fin_cases i <;> rfl, norm_mkP_sq]
        dsimp [E0] at hp; nlinarith
      nlinarith [norm_nonneg p]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbdd
  · -- Convex E0
    intro x hx y hy a b ha hb hab
    simp only [E0, mem_ofPred, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    have hcs1 : ((a * x 0 + b * y 0) / 2) ^ 2 ≤ a * (x 0 / 2) ^ 2 + b * (y 0 / 2) ^ 2 := by
      have : a * (x 0 / 2) ^ 2 + b * (y 0 / 2) ^ 2 - ((a * x 0 + b * y 0) / 2) ^ 2 =
          a * b * ((x 0 - y 0) / 2) ^ 2 := by
        rw [show a = 1 - b by linarith]; ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((x 0 - y 0) / 2))]
    have hcs2 : (a * x 1 + b * y 1) ^ 2 ≤ a * x 1 ^ 2 + b * y 1 ^ 2 := by
      have : a * x 1 ^ 2 + b * y 1 ^ 2 - (a * x 1 + b * y 1) ^ 2 = a * b * (x 1 - y 1) ^ 2 := by
        rw [show a = 1 - b by linarith]; ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 1 - y 1))]
    nlinarith
  · -- Q0 ⊆ E0
    intro p hp
    have hq : toProd p ∈ Q0Prod := by rw [← toProd_image_Q0]; exact ⟨p, hp, rfl⟩
    simp only [Q0Prod, toProd, mem_ofPred] at hq
    simp only [E0, mem_ofPred]
    have h1 : (p 0 / 2) ^ 2 + (p 1) ^ 2 ≤ (|p 0| / 2 + |p 1|) ^ 2 := by
      have hsq1 : (p 0 / 2) ^ 2 = (|p 0| / 2) ^ 2 := by rw [div_pow, div_pow, sq_abs]
      rw [hsq1, ← sq_abs (p 1)]
      nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]
    nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]
  · -- ∀ Q' ⊆ E0, volume Q' ≤ volume Q0
    rintro Q' ⟨verts, hci, rfl⟩ hsub
    rw [volume_Q0, volume_plane_eq_prod]
    let p : Fin 4 → ℝ × ℝ := fun i => ((verts i) 0 / 2, (verts i) 1)
    have hp_ci : ConvexIndependent ℝ p := by
      let T : Plane ≃ₗ[ℝ] ℝ × ℝ :=
        planeLinEquiv.trans
          { toFun := fun q => (q.1 / 2, q.2)
            invFun := fun q => (2 * q.1, q.2)
            map_add' := fun _ _ => by ext <;> dsimp <;> ring
            map_smul' := fun _ _ => by ext <;> dsimp <;> ring
            left_inv := fun _ => by ext <;> dsimp <;> ring
            right_inv := fun _ => by ext <;> dsimp <;> ring }
      have hp_eq : p = T ∘ verts := by ext i <;> rfl
      rw [hp_eq]
      exact convexIndependent_comp_linearEquiv T hci
    have hp_disk : ∀ i : Fin 4, (p i).1 ^ 2 + (p i).2 ^ 2 ≤ 1 := by
      intro i
      have hvi : verts i ∈ E0 := hsub (subset_convexHull ℝ _ ⟨i, rfl⟩)
      exact hvi
    obtain ⟨σ, s, t, hs0, hs1, ht0, ht1, hcross⟩ := radon_four_points hp_ci
    have hrange_eq : range p = {p (σ 0), p (σ 1), p (σ 2), p (σ 3)} := by
      ext q
      simp only [mem_range, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        have h : σ.symm i = 0 ∨ σ.symm i = 1 ∨ σ.symm i = 2 ∨ σ.symm i = 3 := by
          have hall : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
            intro k; fin_cases k <;> simp
          exact hall (σ.symm i)
        rcases h with h | h | h | h <;> [left; (right; left); (right; right; left); (right; right; right)]
        all_goals rw [← h, σ.apply_symm_apply]
      · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
    have hvol_p : volume (convexHull ℝ (range p)) ≤ ENNReal.ofReal 2 := by
      rw [hrange_eq]
      refine (volume_quad_le_of_crossing hs0 hs1 ht0 ht1 hcross).trans ?_
      apply ENNReal.ofReal_le_ofReal
      set a := p (σ 0); set b := p (σ 1); set u := p (σ 2); set v := p (σ 3)
      have ha : a.1 ^ 2 + a.2 ^ 2 ≤ 1 := hp_disk (σ 0)
      have hb : b.1 ^ 2 + b.2 ^ 2 ≤ 1 := hp_disk (σ 1)
      have hu : u.1 ^ 2 + u.2 ^ 2 ≤ 1 := hp_disk (σ 2)
      have hv : v.1 ^ 2 + v.2 ^ 2 ≤ 1 := hp_disk (σ 3)
      have hba : (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 ≤ 4 := by
        nlinarith [sq_nonneg (a.1 + b.1), sq_nonneg (a.2 + b.2)]
      have huv : (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 ≤ 4 := by
        nlinarith [sq_nonneg (u.1 + v.1), sq_nonneg (u.2 + v.2)]
      have hdet_sq : (det2 (b - a) (u - v)) ^ 2 ≤
          ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) * ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) := by
        dsimp [det2]
        nlinarith [sq_nonneg ((b.1 - a.1) * (u.1 - v.1) + (b.2 - a.2) * (u.2 - v.2))]
      have hdet_le : |det2 (b - a) (u - v)| ≤ 4 := by
        have h16 : (det2 (b - a) (u - v)) ^ 2 ≤ 4 ^ 2 := by nlinarith
        rw [← sq_abs] at h16
        nlinarith [abs_nonneg (det2 (b - a) (u - v))]
      linarith
    have himg : toProd '' convexHull ℝ (range verts) =
        lin2 2 0 0 1 '' convexHull ℝ (range p) := by
      change (planeLinEquiv : Plane →ₗ[ℝ] ℝ × ℝ) '' convexHull ℝ (range verts) = _
      rw [(planeLinEquiv : Plane →ₗ[ℝ] ℝ × ℝ).image_convexHull, (lin2 2 0 0 1).image_convexHull]
      congr 1
      ext q
      simp only [mem_image, mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        refine ⟨p i, ⟨i, rfl⟩, ?_⟩
        change lin2 2 0 0 1 (p i) = toProd (verts i)
        ext <;> dsimp [lin2, p, toProd] <;> ring
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        refine ⟨verts i, ⟨i, rfl⟩, ?_⟩
        change toProd (verts i) = lin2 2 0 0 1 (p i)
        ext <;> dsimp [lin2, p, toProd] <;> ring
    rw [himg, volume_lin2_image, show |(2 : ℝ) * 1 - 0 * 0| = 2 by norm_num]
    calc ENNReal.ofReal 2 * volume (convexHull ℝ (range p))
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal 2 := by gcongr
      _ = ENNReal.ofReal 4 := by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num

-- ============================================================
-- Section 2: Central Symmetrization & Polar Inclusion
-- ============================================================

private def symmBody (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {z | ∃ x ∈ K, ∃ y ∈ K, z = (1 / 2 : ℝ) • (x - y)}

private def polarBody (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {y | ∀ x ∈ K, dot2 x y ≤ 1}

private lemma symmBody_compact {K : Set (ℝ × ℝ)} (hK : IsCompact K) : IsCompact (symmBody K) := by
  have heq : symmBody K = (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (1 / 2 : ℝ) • (p.1 - p.2)) '' (K ×ˢ K) := by
    ext z; simp only [symmBody, mem_ofPred, mem_image, mem_prod]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩
  rw [heq]
  exact (hK.prod hK).image (by fun_prop)

private lemma symmBody_convex {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) : Convex ℝ (symmBody K) := by
  rintro _ ⟨x1, hx1, y1, hy1, rfl⟩ _ ⟨x2, hx2, y2, hy2, rfl⟩ a b ha hb hab
  refine ⟨a • x1 + b • x2, hK hx1 hx2 ha hb hab, a • y1 + b • y2, hK hy1 hy2 ha hb hab, ?_⟩
  ext <;> dsimp <;> ring

private lemma symmBody_neg {K : Set (ℝ × ℝ)} {z : ℝ × ℝ} (hz : z ∈ symmBody K) :
    -z ∈ symmBody K := by
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  refine ⟨y, hy, x, hx, ?_⟩
  ext <;> dsimp <;> ring

private lemma Q0Prod_subset_symmBody {K : Set (ℝ × ℝ)} (hQ : Q0Prod ⊆ K) :
    Q0Prod ⊆ symmBody K := by
  intro z hz
  have hneg : -z ∈ Q0Prod := by
    simp only [Q0Prod, mem_ofPred, Prod.fst_neg, Prod.snd_neg, abs_neg]
    exact hz
  exact ⟨z, hQ hz, -z, hQ hneg, by ext <;> dsimp <;> ring⟩

private lemma ball_subset_Q0Prod : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (1 / 2) ^ 2} ⊆ Q0Prod := by
  intro p hp
  simp only [mem_ofPred] at hp
  simp only [Q0Prod, mem_ofPred]
  have h1 : |p.1| ≤ 1 / 2 := by nlinarith [sq_abs p.1, abs_nonneg p.1]
  have h2 : |p.2| ≤ 1 / 2 := by nlinarith [sq_abs p.2, abs_nonneg p.2]
  linarith

private lemma convexIndependent_crossing {w1 w2 z1 z2 : ℝ × ℝ} {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hcross : s • w1 + (1 - s) • w2 = t • z1 + (1 - t) • z2)
    (hdet : det2 (w2 - w1) (z1 - z2) ≠ 0) :
    ConvexIndependent ℝ ![w1, w2, z1, z2] := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  intro i idx hi
  let pts : Fin 4 → ℝ × ℝ := ![w1, w2, z1, z2]
  have hsep : ∀ (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
      (∀ j : Fin 4, j ≠ i → f (pts j) ≤ c) → c < f (pts i) → False := by
    intro f c hj hlt
    have hsub : convexHull ℝ (pts '' (idx \ {i})) ⊆ {p | f p ≤ c} := by
      refine convexHull_min ?_ (convex_halfSpace_le f.isLinear c)
      rintro p ⟨j, ⟨-, hne⟩, rfl⟩
      exact hj j hne
    exact not_le_of_gt hlt (hsub hi)
  let hfw : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) →ₗ[ℝ] ℝ := fun u _ =>
    { toFun := fun p => det2 u p
      map_add' := fun _ _ => by dsimp [det2]; ring
      map_smul' := fun _ _ => by dsimp [det2]; ring }
  have hcross1 := congrArg Prod.fst hcross
  have hcross2 := congrArg Prod.snd hcross
  dsimp at hcross1 hcross2
  -- Separating linear functional for z1 vs {w1, w2, z2}: det2 (w2 - w1) (p - w1)
  have hdz : t * det2 (w2 - w1) (z1 - w1) + (1 - t) * det2 (w2 - w1) (z2 - w1) = 0 := by
    dsimp [det2]
    have h0 : (w2.1 - w1.1) * (t * z1.2 + (1 - t) * z2.2 - w1.2) -
        (w2.2 - w1.2) * (t * z1.1 + (1 - t) * z2.1 - w1.1) = 0 := by
      rw [← hcross1, ← hcross2]; ring
    linarith
  have hdz_diff : det2 (w2 - w1) (z1 - w1) - det2 (w2 - w1) (z2 - w1) = det2 (w2 - w1) (z1 - z2) := by
    dsimp [det2]; ring
  have hdw : s * det2 (z1 - z2) (w1 - z2) + (1 - s) * det2 (z1 - z2) (w2 - z2) = 0 := by
    dsimp [det2]
    have h0 : (z1.1 - z2.1) * (s * w1.2 + (1 - s) * w2.2 - z2.2) -
        (z1.2 - z2.2) * (s * w1.1 + (1 - s) * w2.1 - z2.1) = 0 := by
      rw [hcross1, hcross2]; ring
    linarith
  have hdw_diff : det2 (z1 - z2) (w2 - z2) - det2 (z1 - z2) (w1 - z2) = -det2 (w2 - w1) (z1 - z2) := by
    dsimp [det2]; ring
  rcases lt_or_gt_of_ne hdet with hlt | hgt
  · have hz1_neg : det2 (w2 - w1) (z1 - w1) < 0 := by nlinarith
    have hz2_pos : 0 < det2 (w2 - w1) (z2 - w1) := by nlinarith
    have hw2_pos : 0 < det2 (z1 - z2) (w2 - z2) := by nlinarith
    have hw1_neg : det2 (z1 - z2) (w1 - z2) < 0 := by nlinarith
    fin_cases i
    · exact hsep (-hfw (z1 - z2) 0) (-det2 (z1 - z2) z2)
        (fun j hj => by
          fin_cases j <;> simp only [pts, hfw, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hj ⊢
          · exact absurd rfl hj
          · dsimp [det2] at hw2_pos ⊢; linarith
          · dsimp [det2]; linarith
          · dsimp [det2]; linarith)
        (by
          simp only [pts, hfw, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero]
          dsimp [det2] at hw1_neg ⊢; linarith)
    · exact hsep (hfw (z1 - z2) 0) (det2 (z1 - z2) z2)
        (fun j hj => by
          fin_cases j <;> simp only [pts, hfw, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hj ⊢
          · dsimp [det2] at hw1_neg ⊢; linarith
          · exact absurd rfl hj
          · dsimp [det2]; linarith
          · dsimp [det2]; linarith)
        (by
          simp only [pts, hfw, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one]
          dsimp [det2] at hw2_pos ⊢; linarith)
    · exact hsep (-hfw (w2 - w1) 0) (-det2 (w2 - w1) w1)
        (fun j hj => by
          fin_cases j <;> simp only [pts, hfw, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hj ⊢
          · dsimp [det2]; linarith
          · dsimp [det2]; linarith
          · exact absurd rfl hj
          · dsimp [det2] at hz2_pos ⊢; linarith)
        (by
          simp only [pts, hfw, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_two]
          dsimp [det2] at hz1_neg ⊢; linarith)
    · exact hsep (hfw (w2 - w1) 0) (det2 (w2 - w1) w1)
        (fun j hj => by
          fin_cases j <;> simp only [pts, hfw, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hj ⊢
          · dsimp [det2]; linarith
          · dsimp [det2]; linarith
          · dsimp [det2] at hz1_neg ⊢; linarith
          · exact absurd rfl hj)
        (by
          simp only [pts, hfw, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_three]
          dsimp [det2] at hz2_pos ⊢; linarith)
  · have hz1_pos : 0 < det2 (w2 - w1) (z1 - w1) := by nlinarith
    have hz2_neg : det2 (w2 - w1) (z2 - w1) < 0 := by nlinarith
    have hw2_neg : det2 (z1 - z2) (w2 - z2) < 0 := by nlinarith
    have hw1_pos : 0 < det2 (z1 - z2) (w1 - z2) := by nlinarith
    fin_cases i
    · exact hsep (hfw (z1 - z2) 0) (det2 (z1 - z2) z2)
        (fun j hj => by
          fin_cases j <;> simp only [pts, hfw, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hj ⊢
          · exact absurd rfl hj
          · dsimp [det2] at hw2_neg ⊢; linarith
          · dsimp [det2]; linarith
          · dsimp [det2]; linarith)
        (by
          simp only [pts, hfw, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero]
          dsimp [det2] at hw1_pos ⊢; linarith)
    · exact hsep (-hfw (z1 - z2) 0) (-det2 (z1 - z2) z2)
        (fun j hj => by
          fin_cases j <;> simp only [pts, hfw, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hj ⊢
          · dsimp [det2] at hw1_pos ⊢; linarith
          · exact absurd rfl hj
          · dsimp [det2]; linarith
          · dsimp [det2]; linarith)
        (by
          simp only [pts, hfw, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one]
          dsimp [det2] at hw2_neg ⊢; linarith)
    · exact hsep (hfw (w2 - w1) 0) (det2 (w2 - w1) w1)
        (fun j hj => by
          fin_cases j <;> simp only [pts, hfw, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hj ⊢
          · dsimp [det2]; linarith
          · dsimp [det2]; linarith
          · exact absurd rfl hj
          · dsimp [det2] at hz2_neg ⊢; linarith)
        (by
          simp only [pts, hfw, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_two]
          dsimp [det2] at hz1_pos ⊢; linarith)
    · exact hsep (-hfw (w2 - w1) 0) (-det2 (w2 - w1) w1)
        (fun j hj => by
          fin_cases j <;> simp only [pts, hfw, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hj ⊢
          · dsimp [det2]; linarith
          · dsimp [det2]; linarith
          · dsimp [det2] at hz1_pos ⊢; linarith
          · exact absurd rfl hj)
        (by
          simp only [pts, hfw, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_three]
          dsimp [det2] at hz2_neg ⊢; linarith)

private lemma volume_quad_eq_of_crossing {w1 w2 z1 z2 : ℝ × ℝ} {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hcross : s • w1 + (1 - s) • w2 = t • z1 + (1 - t) • z2)
    (hdet : det2 (w2 - w1) (z1 - z2) ≠ 0) :
    ENNReal.ofReal (|det2 (w2 - w1) (z1 - z2)| / 2) ≤
      volume (convexHull ℝ ({w1, w2, z1, z2} : Set (ℝ × ℝ))) := by
  have hd_ne : w2 - w1 ≠ 0 := by
    intro h0; apply hdet; rw [h0]; simp [det2]
  let T1 := convexHull ℝ ({w1, w2, z1} : Set (ℝ × ℝ))
  let T2 := convexHull ℝ ({w1, w2, z2} : Set (ℝ × ℝ))
  have hsub : T1 ∪ T2 ⊆ convexHull ℝ ({w1, w2, z1, z2} : Set (ℝ × ℝ)) := by
    apply union_subset
    · exact convexHull_mono (by intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto)
    · exact convexHull_mono (by intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto)
  have hdet_rel : t * det2 (w2 - w1) (z1 - w1) + (1 - t) * det2 (w2 - w1) (z2 - w1) = 0 := by
    have h1 := congrArg Prod.fst hcross
    have h2 := congrArg Prod.snd hcross
    dsimp [det2] at h1 h2 ⊢
    have h0 : (w2.1 - w1.1) * (t * z1.2 + (1 - t) * z2.2 - w1.2) -
        (w2.2 - w1.2) * (t * z1.1 + (1 - t) * z2.1 - w1.1) = 0 := by
      rw [← h1, ← h2]; ring
    linarith
  have hdet_diff : det2 (w2 - w1) (z1 - w1) - det2 (w2 - w1) (z2 - w1) = det2 (w2 - w1) (z1 - z2) := by
    dsimp [det2]; ring
  -- T1 ∩ T2 lies on the line {p | det2 (w2 - w1) (p - w1) = 0}, which has measure 0
  have hinter : T1 ∩ T2 ⊆ {p : ℝ × ℝ | det2 (w2 - w1) (p - w1) = 0} := by
    intro p ⟨hp1, hp2⟩
    let L : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun q => det2 (w2 - w1) q
        map_add' := fun _ _ => by dsimp [det2]; ring
        map_smul' := fun _ _ => by dsimp [det2]; ring }
    have hL : ∀ q : ℝ × ℝ, L q = det2 (w2 - w1) q := fun _ => rfl
    rcases lt_or_gt_of_ne hdet with hlt | hgt
    · have hz1 : det2 (w2 - w1) (z1 - w1) < 0 := by nlinarith
      have hz2 : 0 < det2 (w2 - w1) (z2 - w1) := by nlinarith
      have hle : L p ≤ L w1 := by
        have h1 : T1 ⊆ {q | L q ≤ L w1} := by
          refine convexHull_min ?_ (convex_halfSpace_le L.isLinear _)
          rintro q (rfl | rfl | rfl) <;> simp only [mem_ofPred, hL] <;> dsimp [det2] at hz1 ⊢ <;> linarith
        exact h1 hp1
      have hge : L w1 ≤ L p := by
        have h2 : T2 ⊆ {q | L w1 ≤ L q} := by
          refine convexHull_min ?_ (convex_halfSpace_ge L.isLinear _)
          rintro q (rfl | rfl | rfl) <;> simp only [mem_ofPred, hL] <;> dsimp [det2] at hz2 ⊢ <;> linarith
        exact h2 hp2
      have heq : L p = L w1 := le_antisymm hle hge
      rw [hL, hL] at heq; dsimp [det2] at heq ⊢; linarith
    · have hz1 : 0 < det2 (w2 - w1) (z1 - w1) := by nlinarith
      have hz2 : det2 (w2 - w1) (z2 - w1) < 0 := by nlinarith
      have hge : L w1 ≤ L p := by
        have h1 : T1 ⊆ {q | L w1 ≤ L q} := by
          refine convexHull_min ?_ (convex_halfSpace_ge L.isLinear _)
          rintro q (rfl | rfl | rfl) <;> simp only [mem_ofPred, hL] <;> dsimp [det2] at hz1 ⊢ <;> linarith
        exact h1 hp1
      have hle : L p ≤ L w1 := by
        have h2 : T2 ⊆ {q | L q ≤ L w1} := by
          refine convexHull_min ?_ (convex_halfSpace_le L.isLinear _)
          rintro q (rfl | rfl | rfl) <;> simp only [mem_ofPred, hL] <;> dsimp [det2] at hz2 ⊢ <;> linarith
        exact h2 hp2
      have heq : L p = L w1 := le_antisymm hle hge
      rw [hL, hL] at heq; dsimp [det2] at heq ⊢; linarith
  have hnull : volume (T1 ∩ T2) = 0 :=
    measure_mono_null hinter (volume_line_eq_zero w1 (w2 - w1) hd_ne)
  have hT2_meas : MeasurableSet T2 := by
    have hfin : ({w1, w2, z2} : Set (ℝ × ℝ)).Finite :=
      (finite_singleton w1).union ((finite_singleton w2).union (finite_singleton z2))
    exact (hfin.isCompact_convexHull ℝ).isClosed.measurableSet
  have hunion : volume (T1 ∪ T2) = volume T1 + volume T2 := by
    have := measure_union_add_inter (μ := volume) T1 hT2_meas
    rw [hnull, add_zero] at this
    exact this
  have hdet_sum : |det2 (w2 - w1) (z1 - w1)| + |det2 (w2 - w1) (z2 - w1)| = |det2 (w2 - w1) (z1 - z2)| := by
    rw [← hdet_diff]
    rcases le_total 0 (det2 (w2 - w1) (z1 - w1)) with h1 | h1
    · have h2 : det2 (w2 - w1) (z2 - w1) ≤ 0 := by nlinarith
      rw [abs_of_nonneg h1, abs_of_nonpos h2, abs_of_nonneg (by linarith)]; ring
    · have h2 : 0 ≤ det2 (w2 - w1) (z2 - w1) := by nlinarith
      rw [abs_of_nonpos h1, abs_of_nonneg h2, abs_of_nonpos (by linarith)]; ring
  calc ENNReal.ofReal (|det2 (w2 - w1) (z1 - z2)| / 2)
      = ENNReal.ofReal (|det2 (w2 - w1) (z1 - w1)| / 2) +
        ENNReal.ofReal (|det2 (w2 - w1) (z2 - w1)| / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div, hdet_sum]
    _ = volume T1 + volume T2 := by rw [volume_triangle, volume_triangle]
    _ = volume (T1 ∪ T2) := hunion.symm
    _ ≤ volume (convexHull ℝ ({w1, w2, z1, z2} : Set (ℝ × ℝ))) := measure_mono hsub

private lemma det2_le_two_of_admissible {C : Set Plane}
    (hAdm : OMA.S_mo_408288.IsAdmissibleRegion Q0 C) :
    ∀ p ∈ symmBody (toProd '' C), ∀ q ∈ symmBody (toProd '' C), |det2 p q| ≤ 2 := by
  let K : Set (ℝ × ℝ) := toProd '' C
  have hK_comp : IsCompact K := hAdm.1.image (planeLinEquiv.toContinuousLinearEquiv.continuous)
  have hK_conv : Convex ℝ K := hAdm.2.1.linear_image planeLinEquiv.toLinearMap
  have hQ_sub : Q0Prod ⊆ K := by
    rw [← toProd_image_Q0]; exact image_mono hAdm.2.2.1
  have h0_mem : (0 : ℝ × ℝ) ∈ K := hQ_sub (by simp [Q0Prod])
  have hquad_le : ∀ pts : Fin 4 → ℝ × ℝ, ConvexIndependent ℝ pts →
      (∀ i, pts i ∈ K) → volume (convexHull ℝ (range pts)) ≤ ENNReal.ofReal 4 := by
    intro pts hci hmem
    let v : Fin 4 → Plane := fun i => planeLinEquiv.symm (pts i)
    have hv_ci : ConvexIndependent ℝ v := convexIndependent_comp_linearEquiv planeLinEquiv.symm hci
    have hv_sub : convexHull ℝ (range v) ⊆ C := by
      refine convexHull_min ?_ hAdm.2.1
      rintro _ ⟨i, rfl⟩
      obtain ⟨c, hc, hce⟩ := hmem i
      have hEq : planeLinEquiv.symm (pts i) = c := by rw [← hce]; exact planeLinEquiv.symm_apply_apply c
      change planeLinEquiv.symm (pts i) ∈ C
      rwa [hEq]
    have hvol := hAdm.2.2.2 (convexHull ℝ (range v)) ⟨v, hv_ci, rfl⟩ hv_sub
    rw [volume_Q0, volume_plane_eq_prod] at hvol
    have himg : toProd '' convexHull ℝ (range v) = convexHull ℝ (range pts) := by
      change (planeLinEquiv : Plane →ₗ[ℝ] ℝ × ℝ) '' convexHull ℝ (range v) = _
      rw [(planeLinEquiv : Plane →ₗ[ℝ] ℝ × ℝ).image_convexHull]
      congr 1; ext q
      simp only [mem_image, mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, planeLinEquiv.apply_symm_apply (pts i)⟩
      · rintro ⟨i, rfl⟩
        exact ⟨v i, ⟨i, rfl⟩, planeLinEquiv.apply_symm_apply (pts i)⟩
    rwa [himg] at hvol
  rintro p ⟨x1, hx1, y1, hy1, rfl⟩ q ⟨x2, hx2, y2, hy2, rfl⟩
  by_contra hgt
  push Not at hgt
  set Dval := |det2 ((1 / 2 : ℝ) • (x1 - y1)) ((1 / 2 : ℝ) • (x2 - y2))|
  have hD_gt2 : 2 < Dval := hgt
  have hD_pos : 0 < Dval := by linarith
  -- Choose ε ∈ (0, 1/2) so that (1 - ε)^2 * Dval > 2
  let ε : ℝ := min (1 / 4) ((Dval - 2) / (4 * Dval))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hε_lt : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_sq : 2 < (1 - ε) ^ 2 * Dval := by
    have hε_le : ε ≤ (Dval - 2) / (4 * Dval) := min_le_right _ _
    have h1 : (1 - ε) ^ 2 ≥ 1 - 2 * ε := by nlinarith [sq_nonneg ε]
    have h2 : 2 * ε * Dval ≤ (Dval - 2) / 2 := by
      have := mul_le_mul_of_nonneg_right hε_le hD_pos.le
      have hsimp : (Dval - 2) / (4 * Dval) * Dval = (Dval - 2) / 4 := by
        field_simp [ne_of_gt hD_pos]
      linarith
    nlinarith
  -- Shrink x1, y1 into interior of K
  let x1' := (1 - ε) • x1
  let y1' := (1 - ε) • y1
  have hx1' : x1' ∈ K := by
    have := hK_conv hx1 h0_mem (show 0 ≤ 1 - ε by linarith) hε_pos.le (by ring)
    simpa [x1'] using this
  have hy1' : y1' ∈ K := by
    have := hK_conv hy1 h0_mem (show 0 ≤ 1 - ε by linarith) hε_pos.le (by ring)
    simpa [y1'] using this
  let d := y1' - x1'
  have hdet_d : |det2 d (x2 - y2)| = (1 - ε) * 4 * Dval := by
    have : det2 d (x2 - y2) = -((1 - ε) * 4 * det2 ((1 / 2 : ℝ) • (x1 - y1)) ((1 / 2 : ℝ) • (x2 - y2))) := by
      dsimp [d, x1', y1', det2]; ring
    rw [this, abs_neg, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 - ε), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hd_ne : d ≠ 0 := by
    intro h0; rw [h0] at hdet_d; simp [det2] at hdet_d
    rcases hdet_d with h | h <;> linarith
  have hd_norm_pos : 0 < Real.sqrt (d.1 ^ 2 + d.2 ^ 2) :=
    Real.sqrt_pos.mpr (by
      have hne : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
        by_contra h; push Not at h; exact hd_ne (Prod.ext h.1 h.2)
      rcases hne with h | h
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg d.2]
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg d.1])
  -- Normal vector n = (-d.2, d.1): det2 d (z - x1') = dot2 n (z - x1')
  have hK_ne : K.Nonempty := ⟨0, h0_mem⟩
  let fn : ℝ × ℝ → ℝ := fun z => det2 d (z - x1')
  have hfn_cont : Continuous fn := by
    dsimp [fn, det2]; fun_prop
  obtain ⟨zp, hzp_mem, hzp_max⟩ := hK_comp.exists_isMaxOn hK_ne hfn_cont.continuousOn
  obtain ⟨zm, hzm_mem, hzm_min⟩ := hK_comp.exists_isMinOn hK_ne hfn_cont.continuousOn
  have hdiff_ge : (1 - ε) * 4 * Dval ≤ fn zp - fn zm := by
    have h1 : fn x2 ≤ fn zp := hzp_max hx2
    have h2 : fn zm ≤ fn y2 := hzm_min hy2
    have h3 : fn y2 ≤ fn zp := hzp_max hy2
    have h4 : fn zm ≤ fn x2 := hzm_min hx2
    have hsub1 : fn x2 - fn y2 = det2 d (x2 - y2) := by dsimp [fn, det2]; ring
    have hsub2 : fn y2 - fn x2 = -det2 d (x2 - y2) := by dsimp [fn, det2]; ring
    rw [← hdet_d]
    rcases le_total 0 (det2 d (x2 - y2)) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  -- Show fn zp > 0 and fn zm < 0 using the ball of radius ε/2 around x1' inside K
  have hball_x1' : ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 ≤ (1 / 2) ^ 2 → x1' + ε • u ∈ K := by
    intro u hu
    have huK : u ∈ K := hQ_sub (ball_subset_Q0Prod hu)
    simpa [x1'] using hK_conv hx1 huK (by linarith) hε_pos.le (by ring)
  let r0 : ℝ := 1 / (2 * Real.sqrt (d.1 ^ 2 + d.2 ^ 2))
  let up : ℝ × ℝ := (-r0 * d.2, r0 * d.1)
  have hup_ball : up.1 ^ 2 + up.2 ^ 2 ≤ (1 / 2) ^ 2 := by
    dsimp [up, r0]
    have hsq : Real.sqrt (d.1 ^ 2 + d.2 ^ 2) ^ 2 = d.1 ^ 2 + d.2 ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hne : Real.sqrt (d.1 ^ 2 + d.2 ^ 2) ≠ 0 := ne_of_gt hd_norm_pos
    field_simp [hne]
    nlinarith [hsq]
  have hum_ball : (-up).1 ^ 2 + (-up).2 ^ 2 ≤ (1 / 2) ^ 2 := by simpa using hup_ball
  have hzp_pos : 0 < fn zp := by
    have h1 : fn (x1' + ε • up) ≤ fn zp := hzp_max (hball_x1' up hup_ball)
    have h2 : fn (x1' + ε • up) = ε * r0 * (d.1 ^ 2 + d.2 ^ 2) := by
      dsimp [fn, det2, up]; ring
    have h3 : 0 < ε * r0 * (d.1 ^ 2 + d.2 ^ 2) := by
      have hd2 : 0 < d.1 ^ 2 + d.2 ^ 2 := by
        have := Real.sq_sqrt (show 0 ≤ d.1 ^ 2 + d.2 ^ 2 by positivity)
        nlinarith [hd_norm_pos]
      have hr0 : 0 < r0 := div_pos one_pos (by positivity)
      positivity
    linarith
  have hzm_neg : fn zm < 0 := by
    have h1 : fn zm ≤ fn (x1' + ε • (-up)) := hzm_min (hball_x1' (-up) hum_ball)
    have h2 : fn (x1' + ε • (-up)) = -(ε * r0 * (d.1 ^ 2 + d.2 ^ 2)) := by
      dsimp [fn, det2, up]; ring
    have h3 : 0 < ε * r0 * (d.1 ^ 2 + d.2 ^ 2) := by
      have hd2 : 0 < d.1 ^ 2 + d.2 ^ 2 := by
        have := Real.sq_sqrt (show 0 ≤ d.1 ^ 2 + d.2 ^ 2 by positivity)
        nlinarith [hd_norm_pos]
      have hr0 : 0 < r0 := div_pos one_pos (by positivity)
      positivity
    linarith
  -- Endpoints of the chord x1' + t • d in K
  let chord : Set ℝ := {t : ℝ | x1' + t • d ∈ K}
  have h0_chord : (0 : ℝ) ∈ chord := by simpa [chord] using hx1'
  have h1_chord : (1 : ℝ) ∈ chord := by
    have h1eq : x1' + (1 : ℝ) • d = y1' := by rw [one_smul]; dsimp [d]; abel
    change x1' + (1 : ℝ) • d ∈ K
    rwa [h1eq]
  have hchord_comp : IsCompact chord := by
    have hcl : IsClosed chord := hK_comp.isClosed.preimage (by fun_prop)
    obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ × ℝ)
    have hbdd : Bornology.IsBounded chord := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
      refine ⟨(|x1'.1| + |x1'.2| + 2 * max R 0) / max |d.1| |d.2| + 1, fun t ht => ?_⟩
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      have hmem := hR ht
      simp only [Metric.mem_closedBall, dist_zero_right] at hmem
      have h1 : |x1'.1 + t * d.1| ≤ max R 0 := by
        calc |x1'.1 + t * d.1| = ‖(x1' + t • d).1‖ := rfl
          _ ≤ ‖x1' + t • d‖ := norm_fst_le _
          _ ≤ R := hmem
          _ ≤ max R 0 := le_max_left _ _
      have h2 : |x1'.2 + t * d.2| ≤ max R 0 := by
        calc |x1'.2 + t * d.2| = ‖(x1' + t • d).2‖ := rfl
          _ ≤ ‖x1' + t • d‖ := norm_snd_le _
          _ ≤ R := hmem
          _ ≤ max R 0 := le_max_left _ _
      have htd1 : |t| * |d.1| ≤ |x1'.1| + max R 0 := by
        rw [← abs_mul]
        have : |t * d.1| ≤ |x1'.1 + t * d.1| + |x1'.1| := by
          have := abs_add_le (x1'.1 + t * d.1) (-x1'.1)
          simpa using this
        linarith
      have htd2 : |t| * |d.2| ≤ |x1'.2| + max R 0 := by
        rw [← abs_mul]
        have : |t * d.2| ≤ |x1'.2 + t * d.2| + |x1'.2| := by
          have := abs_add_le (x1'.2 + t * d.2) (-x1'.2)
          simpa using this
        linarith
      have hmax_pos : 0 < max |d.1| |d.2| := by
        by_contra hle; push Not at hle
        have h1' : d.1 = 0 := abs_nonpos_iff.mp (le_trans (le_max_left _ _) hle)
        have h2' : d.2 = 0 := abs_nonpos_iff.mp (le_trans (le_max_right _ _) hle)
        exact hd_ne (Prod.ext h1' h2')
      have htd : |t| * max |d.1| |d.2| ≤ |x1'.1| + |x1'.2| + 2 * max R 0 := by
        rcases le_total |d.1| |d.2| with h | h
        · rw [max_eq_right h]; linarith [abs_nonneg x1'.1, le_max_right R 0]
        · rw [max_eq_left h]; linarith [abs_nonneg x1'.2, le_max_right R 0]
      have hdiv := (le_div_iff₀ hmax_pos).mpr htd
      linarith
    exact Metric.isCompact_of_isClosed_isBounded hcl hbdd
  let tmin := sInf chord
  let tmax := sSup chord
  have htmin_mem : tmin ∈ chord := hchord_comp.sInf_mem ⟨0, h0_chord⟩
  have htmax_mem : tmax ∈ chord := hchord_comp.sSup_mem ⟨0, h0_chord⟩
  have htmin_le0 : tmin ≤ 0 := csInf_le hchord_comp.bddBelow h0_chord
  have h1_le_tmax : 1 ≤ tmax := le_csSup hchord_comp.bddAbove h1_chord
  let w1 := x1' + tmin • d
  let w2 := x1' + tmax • d
  let mid := (1 / 2 : ℝ) • (w1 + w2)
  have hmid_mem : mid ∈ K := by
    have hmeq : mid = (1 / 2 : ℝ) • w1 + (1 / 2 : ℝ) • w2 := smul_add (1 / 2 : ℝ) w1 w2
    rw [hmeq]
    exact hK_conv htmin_mem htmax_mem (by norm_num) (by norm_num) (by norm_num)
  let z1 := (1 - ε) • zp + ε • mid
  let z2 := (1 - ε) • zm + ε • mid
  have hz1_mem : z1 ∈ K := hK_conv hzp_mem hmid_mem (by linarith) hε_pos.le (by ring)
  have hz2_mem : z2 ∈ K := hK_conv hzm_mem hmid_mem (by linarith) hε_pos.le (by ring)
  -- Intersection point of [zp, zm] with the line x1' + ℝ • d
  let α : ℝ := -fn zm / (fn zp - fn zm)
  have hα0 : 0 < α := div_pos (by linarith) (by linarith)
  have hα1 : α < 1 := by rw [div_lt_one (by linarith)]; linarith
  let p0 := α • zp + (1 - α) • zm
  have hp0_mem : p0 ∈ K := hK_conv hzp_mem hzm_mem hα0.le (by linarith) (by ring)
  have hp0_fn : fn p0 = 0 := by
    have : fn p0 = α * fn zp + (1 - α) * fn zm := by dsimp [p0, fn, det2]; ring
    rw [this]; dsimp [α]; field_simp [show fn zp - fn zm ≠ 0 by linarith]; ring
  -- Since det2 d (p0 - x1') = 0 and d ≠ 0, p0 = x1' + t0 • d for some t0 ∈ chord
  have hp0_line : ∃ t0 : ℝ, p0 = x1' + t0 • d := by
    by_cases hd1 : d.1 ≠ 0
    · refine ⟨(p0.1 - x1'.1) / d.1, ?_⟩
      ext
      · dsimp; field_simp [hd1]; ring
      · dsimp; dsimp [fn, det2] at hp0_fn; field_simp [hd1]; linarith
    · push Not at hd1
      have hd2 : d.2 ≠ 0 := fun h2 => hd_ne (Prod.ext hd1 h2)
      refine ⟨(p0.2 - x1'.2) / d.2, ?_⟩
      ext
      · dsimp; dsimp [fn, det2] at hp0_fn; rw [hd1] at hp0_fn ⊢; simp at hp0_fn ⊢
        rcases hp0_fn with h2 | hx
        · exact absurd h2 hd2
        · linarith
      · dsimp; field_simp [hd2]; ring
  obtain ⟨t0, ht0_eq⟩ := hp0_line
  have ht0_chord : t0 ∈ chord := by simpa [chord, ← ht0_eq] using hp0_mem
  have ht0_ge : tmin ≤ t0 := csInf_le hchord_comp.bddBelow ht0_chord
  have ht0_le : t0 ≤ tmax := le_csSup hchord_comp.bddAbove ht0_chord
  -- Perturbed crossing point u0 = α • z1 + (1 - α) • z2 = (1 - ε) • p0 + ε • mid
  let t0' := (1 - ε) * t0 + ε * ((tmin + tmax) / 2)
  have ht0'_gt : tmin < t0' := by dsimp [t0']; nlinarith
  have ht0'_lt : t0' < tmax := by dsimp [t0']; nlinarith
  let s_cr := (tmax - t0') / (tmax - tmin)
  have hs0 : 0 < s_cr := div_pos (by linarith) (by linarith)
  have hs1 : s_cr < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hcross : s_cr • w1 + (1 - s_cr) • w2 = α • z1 + (1 - α) • z2 := by
    have h1 : α • z1 + (1 - α) • z2 = (1 - ε) • p0 + ε • mid := by
      ext <;> dsimp [z1, z2, p0] <;> ring
    rw [h1, ht0_eq]
    have hs_sub : 1 - s_cr = (t0' - tmin) / (tmax - tmin) := by
      dsimp [s_cr]; field_simp [show tmax - tmin ≠ 0 by linarith]; ring
    rw [hs_sub]
    ext <;> dsimp [w1, w2, mid, s_cr, t0'] <;> field_simp [show tmax - tmin ≠ 0 by linarith] <;> ring
  have hdet_q : det2 (w2 - w1) (z1 - z2) = (tmax - tmin) * (1 - ε) * (fn zp - fn zm) := by
    have hw : w2 - w1 = (tmax - tmin) • d := by ext <;> dsimp [w1, w2] <;> ring
    have hz : z1 - z2 = (1 - ε) • (zp - zm) := by ext <;> dsimp [z1, z2] <;> ring
    rw [hw, hz]; dsimp [fn, det2]; ring
  have hdet_pos : 0 < det2 (w2 - w1) (z1 - z2) := by
    rw [hdet_q]; have : 0 < tmax - tmin := by linarith
    have : 0 < 1 - ε := by linarith
    have : 0 < fn zp - fn zm := by linarith
    positivity
  have hci := convexIndependent_crossing hs0 hs1 hα0 hα1 hcross (ne_of_gt hdet_pos)
  have hvol_le := hquad_le ![w1, w2, z1, z2] hci
    (fun i => by fin_cases i <;> assumption)
  have hrange : range (![w1, w2, z1, z2] : Fin 4 → ℝ × ℝ) = {w1, w2, z1, z2} := by
    ext r; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  rw [hrange] at hvol_le
  have hvol_ge := volume_quad_eq_of_crossing hs0 hs1 hα0 hα1 hcross (ne_of_gt hdet_pos)
  have hle4 : |det2 (w2 - w1) (z1 - z2)| / 2 ≤ 4 := by
    have hcomb := hvol_ge.trans hvol_le
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hcomb
  rw [abs_of_pos hdet_pos, hdet_q] at hle4
  have hge_area : 2 * (1 - ε) ^ 2 * Dval ≤ (tmax - tmin) * (1 - ε) * (fn zp - fn zm) / 2 := by
    have htm : 1 ≤ tmax - tmin := by linarith
    have h1ε : 0 ≤ 1 - ε := by linarith
    have hstep1 : 4 * (1 - ε) ^ 2 * Dval ≤ (1 - ε) * (fn zp - fn zm) := by
      calc 4 * (1 - ε) ^ 2 * Dval = (1 - ε) * ((1 - ε) * 4 * Dval) := by ring
        _ ≤ (1 - ε) * (fn zp - fn zm) := mul_le_mul_of_nonneg_left hdiff_ge h1ε
    have hstep2 : (1 - ε) * (fn zp - fn zm) ≤ (tmax - tmin) * ((1 - ε) * (fn zp - fn zm)) :=
      le_mul_of_one_le_left (mul_nonneg h1ε (by linarith)) htm
    linarith
  linarith

private lemma polarBody_closed (K : Set (ℝ × ℝ)) : IsClosed (polarBody K) := by
  have heq : polarBody K = ⋂ x ∈ K, {y : ℝ × ℝ | dot2 x y ≤ 1} := by
    ext y; simp [polarBody]
  rw [heq]
  exact isClosed_biInter fun x _ => isClosed_le (by unfold dot2; fun_prop) continuous_const

private lemma polarBody_convex (K : Set (ℝ × ℝ)) : Convex ℝ (polarBody K) := by
  intro y1 hy1 y2 hy2 a b ha hb hab x hx
  have h1 : dot2 x y1 ≤ 1 := hy1 x hx
  have h2 : dot2 x y2 ≤ 1 := hy2 x hx
  have hlin : dot2 x (a • y1 + b • y2) = a * dot2 x y1 + b * dot2 x y2 := by
    dsimp [dot2]; ring
  rw [hlin]; nlinarith

private lemma polarBody_neg {K : Set (ℝ × ℝ)} (hsym : ∀ z ∈ K, -z ∈ K)
    {y : ℝ × ℝ} (hy : y ∈ polarBody K) : -y ∈ polarBody K := by
  intro x hx
  have h := hy (-x) (hsym x hx)
  have heq : dot2 x (-y) = dot2 (-x) y := by dsimp [dot2]; ring
  rw [heq]; exact h

private lemma polarBody_compact {K : Set (ℝ × ℝ)} {r : ℝ} (hr : 0 < r)
    (hbox : Icc (-r) r ×ˢ Icc (-r) r ⊆ K) : IsCompact (polarBody K) := by
  have hsub : polarBody K ⊆ Icc (-(1 / r)) (1 / r) ×ˢ Icc (-(1 / r)) (1 / r) := by
    intro y hy
    have h1 := hy (r, 0) (hbox ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    have h2 := hy (-r, 0) (hbox ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    have h3 := hy (0, r) (hbox ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    have h4 := hy (0, -r) (hbox ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    dsimp [dot2] at h1 h2 h3 h4
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [neg_le, le_div_iff₀ hr]; linarith
    · rw [le_div_iff₀ hr]; linarith
    · rw [neg_le, le_div_iff₀ hr]; linarith
    · rw [le_div_iff₀ hr]; linarith
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (polarBody_closed K) hsub

private lemma square_subset_Q0Prod :
    Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Icc (-(1 / 4 : ℝ)) (1 / 4) ⊆ Q0Prod := by
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  simp only [Q0Prod, mem_ofPred]
  have hax : |x| ≤ 1 / 4 := abs_le.mpr ⟨hx1, hx2⟩
  have hay : |y| ≤ 1 / 4 := abs_le.mpr ⟨hy1, hy2⟩
  linarith

private lemma volume_real_le_four_mul_polar {K : Set (ℝ × ℝ)}
    (hQ : Q0Prod ⊆ K) (hdet : ∀ p ∈ K, ∀ q ∈ K, |det2 p q| ≤ 2) :
    volume.real K ≤ 4 * volume.real (polarBody K) := by
  have hsub : lin2 0 (-1 / 2) (1 / 2) 0 '' K ⊆ polarBody K := by
    rintro _ ⟨p, hp, rfl⟩ q hq
    have h1 : dot2 q (lin2 0 (-1 / 2) (1 / 2) 0 p) = (1 / 2) * det2 p q := by
      dsimp [dot2, det2, lin2]; ring
    rw [h1]
    have h2 : det2 p q ≤ 2 := le_trans (le_abs_self _) (hdet p hp q hq)
    linarith
  have hpol_comp : IsCompact (polarBody K) :=
    polarBody_compact (by norm_num : (0 : ℝ) < 1 / 4) (square_subset_Q0Prod.trans hQ)
  have hpol_fin : volume (polarBody K) ≠ ⊤ := hpol_comp.measure_lt_top.ne
  have hmono : volume.real (lin2 0 (-1 / 2) (1 / 2) 0 '' K) ≤ volume.real (polarBody K) :=
    measureReal_mono hsub hpol_fin
  rw [volume_real_lin2_image] at hmono
  have hdet_val : |(0 : ℝ) * 0 - (-1 / 2) * (1 / 2)| = 1 / 4 := by norm_num
  rw [hdet_val] at hmono
  linarith

-- ============================================================
-- Section 3: Slice representation for GoodBody
-- ============================================================

private def GoodBody (K : Set (ℝ × ℝ)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ ∃ r > 0, Icc (-r) r ×ˢ Icc (-r) r ⊆ K

private lemma goodBody_of_Q0 {K : Set (ℝ × ℝ)} (hc : IsCompact K) (hv : Convex ℝ K)
    (hQ : Q0Prod ⊆ K) : GoodBody K :=
  ⟨hc, hv, 1 / 4, by norm_num, square_subset_Q0Prod.trans hQ⟩

private lemma goodBody_polar {K : Set (ℝ × ℝ)} (hK : GoodBody K) : GoodBody (polarBody K) := by
  obtain ⟨hc, _, r, hr, hbox⟩ := hK
  refine ⟨polarBody_compact hr hbox, polarBody_convex K, ?_⟩
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let M : ℝ := max R 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  refine ⟨1 / (2 * M), by positivity, ?_⟩
  rintro ⟨y1, y2⟩ ⟨⟨hy1a, hy1b⟩, ⟨hy2a, hy2b⟩⟩ ⟨x1, x2⟩ hx
  have hnx : ‖(x1, x2)‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  have hx1 : |x1| ≤ M := le_trans (le_trans (norm_fst_le (x1, x2)) hnx) (le_max_left R 1)
  have hx2 : |x2| ≤ M := le_trans (le_trans (norm_snd_le (x1, x2)) hnx) (le_max_left R 1)
  have hay1 : |y1| ≤ 1 / (2 * M) := abs_le.mpr ⟨hy1a, hy1b⟩
  have hay2 : |y2| ≤ 1 / (2 * M) := abs_le.mpr ⟨hy2a, hy2b⟩
  have h1 : x1 * y1 ≤ 1 / 2 := by
    calc x1 * y1 ≤ |x1 * y1| := le_abs_self _
      _ = |x1| * |y1| := abs_mul x1 y1
      _ ≤ M * (1 / (2 * M)) := mul_le_mul hx1 hay1 (abs_nonneg _) hM.le
      _ = 1 / 2 := by field_simp [hM.ne']
  have h2 : x2 * y2 ≤ 1 / 2 := by
    calc x2 * y2 ≤ |x2 * y2| := le_abs_self _
      _ = |x2| * |y2| := abs_mul x2 y2
      _ ≤ M * (1 / (2 * M)) := mul_le_mul hx2 hay2 (abs_nonneg _) hM.le
      _ = 1 / 2 := by field_simp [hM.ne']
  dsimp [dot2]; linarith

private def swapSet (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := lin2 0 1 1 0 '' K

private lemma mem_swapSet {K : Set (ℝ × ℝ)} {x y : ℝ} : (x, y) ∈ swapSet K ↔ (y, x) ∈ K := by
  simp only [swapSet, mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hab, h⟩
    have h1 : b = x := by have := congrArg Prod.fst h; dsimp [lin2] at this; linarith
    have h2 : a = y := by have := congrArg Prod.snd h; dsimp [lin2] at this; linarith
    rwa [h1, h2] at hab
  · intro h
    exact ⟨(y, x), h, by ext <;> dsimp [lin2] <;> ring⟩

private lemma goodBody_swap {K : Set (ℝ × ℝ)} (hK : GoodBody K) : GoodBody (swapSet K) := by
  obtain ⟨hc, hv, r, hr, hbox⟩ := hK
  refine ⟨hc.image (lin2 0 1 1 0).continuous_of_finiteDimensional, hv.linear_image (lin2 0 1 1 0), r, hr, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [mem_swapSet]
  exact hbox ⟨hy, hx⟩

private lemma volume_real_swapSet (K : Set (ℝ × ℝ)) : volume.real (swapSet K) = volume.real K := by
  rw [swapSet, volume_real_lin2_image]
  norm_num

private noncomputable def projX (K : Set (ℝ × ℝ)) : Set ℝ := Prod.fst '' K
private noncomputable def xMin (K : Set (ℝ × ℝ)) : ℝ := sInf (projX K)
private noncomputable def xMax (K : Set (ℝ × ℝ)) : ℝ := sSup (projX K)
private def sliceY (K : Set (ℝ × ℝ)) (x : ℝ) : Set ℝ := {y : ℝ | (x, y) ∈ K}
private noncomputable def topK (K : Set (ℝ × ℝ)) (x : ℝ) : ℝ := sSup (sliceY K x)
private noncomputable def botK (K : Set (ℝ × ℝ)) (x : ℝ) : ℝ := sInf (sliceY K x)
private noncomputable def lenK (K : Set (ℝ × ℝ)) (x : ℝ) : ℝ := topK K x - botK K x
private noncomputable def midK (K : Set (ℝ × ℝ)) (x : ℝ) : ℝ := (topK K x + botK K x) / 2

private lemma projX_compact {K : Set (ℝ × ℝ)} (hK : GoodBody K) : IsCompact (projX K) :=
  hK.1.image continuous_fst

private lemma projX_nonempty {K : Set (ℝ × ℝ)} (hK : GoodBody K) : (projX K).Nonempty := by
  obtain ⟨_, _, r, hr, hbox⟩ := hK
  exact ⟨0, (0, 0), hbox ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩

private lemma xMin_neg_lt_zero {K : Set (ℝ × ℝ)} (hK : GoodBody K) : xMin K < 0 := by
  obtain ⟨r, hr, hbox⟩ := hK.2.2
  have hmr : -r ∈ projX K := ⟨(-r, 0), hbox ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩
  have hle : xMin K ≤ -r := csInf_le (projX_compact hK).bddBelow hmr
  linarith

private lemma zero_lt_xMax {K : Set (ℝ × ℝ)} (hK : GoodBody K) : 0 < xMax K := by
  obtain ⟨r, hr, hbox⟩ := hK.2.2
  have hpr : r ∈ projX K := ⟨(r, 0), hbox ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩
  have hge : r ≤ xMax K := le_csSup (projX_compact hK).bddAbove hpr
  linarith

private lemma projX_eq_Icc {K : Set (ℝ × ℝ)} (hK : GoodBody K) :
    projX K = Icc (xMin K) (xMax K) := by
  have hcomp := projX_compact hK
  have hne := projX_nonempty hK
  have hconv : Convex ℝ (projX K) := hK.2.1.linear_image (LinearMap.fst ℝ ℝ ℝ)
  apply Subset.antisymm
  · intro x hx
    exact ⟨csInf_le hcomp.bddBelow hx, le_csSup hcomp.bddAbove hx⟩
  · intro x ⟨hx1, hx2⟩
    have hmin_mem : xMin K ∈ projX K := hcomp.sInf_mem hne
    have hmax_mem : xMax K ∈ projX K := hcomp.sSup_mem hne
    exact hconv.ordConnected.out hmin_mem hmax_mem ⟨hx1, hx2⟩

private lemma sliceY_compact {K : Set (ℝ × ℝ)} (hK : GoodBody K) (x : ℝ) :
    IsCompact (sliceY K x) := by
  have hcl : IsClosed (sliceY K x) := hK.1.isClosed.preimage (continuous_const.prodMk continuous_id)
  have hsub : sliceY K x ⊆ Prod.snd '' K := fun y hy => ⟨(x, y), hy, rfl⟩
  exact (hK.1.image continuous_snd).of_isClosed_subset hcl hsub

private lemma sliceY_nonempty {K : Set (ℝ × ℝ)} (hK : GoodBody K) {x : ℝ}
    (hx : x ∈ Icc (xMin K) (xMax K)) : (sliceY K x).Nonempty := by
  rw [← projX_eq_Icc hK] at hx
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx
  exact ⟨b, hab⟩

private lemma sliceY_eq_Icc {K : Set (ℝ × ℝ)} (hK : GoodBody K) {x : ℝ}
    (hx : x ∈ Icc (xMin K) (xMax K)) : sliceY K x = Icc (botK K x) (topK K x) := by
  have hcomp := sliceY_compact hK x
  have hne := sliceY_nonempty hK hx
  have hconv : Convex ℝ (sliceY K x) := by
    intro y1 hy1 y2 hy2 a b ha hb hab
    have := hK.2.1 hy1 hy2 ha hb hab
    change (x, a * y1 + b * y2) ∈ K
    have hx_eq : a * x + b * x = x := by rw [← add_mul, hab, one_mul]
    simpa [hx_eq] using this
  apply Subset.antisymm
  · intro y hy
    exact ⟨csInf_le hcomp.bddBelow hy, le_csSup hcomp.bddAbove hy⟩
  · intro y ⟨hy1, hy2⟩
    exact hconv.ordConnected.out (hcomp.sInf_mem hne) (hcomp.sSup_mem hne) ⟨hy1, hy2⟩

private lemma mem_sliceY_topK {K : Set (ℝ × ℝ)} (hK : GoodBody K) {x : ℝ}
    (hx : x ∈ Icc (xMin K) (xMax K)) : (x, topK K x) ∈ K :=
  (sliceY_compact hK x).sSup_mem (sliceY_nonempty hK hx)

private lemma mem_sliceY_botK {K : Set (ℝ × ℝ)} (hK : GoodBody K) {x : ℝ}
    (hx : x ∈ Icc (xMin K) (xMax K)) : (x, botK K x) ∈ K :=
  (sliceY_compact hK x).sInf_mem (sliceY_nonempty hK hx)

private lemma le_topK {K : Set (ℝ × ℝ)} (hK : GoodBody K) {x y : ℝ} (hxy : (x, y) ∈ K) :
    y ≤ topK K x :=
  le_csSup (sliceY_compact hK x).bddAbove hxy

private lemma botK_le {K : Set (ℝ × ℝ)} (hK : GoodBody K) {x y : ℝ} (hxy : (x, y) ∈ K) :
    botK K x ≤ y :=
  csInf_le (sliceY_compact hK x).bddBelow hxy

private lemma concaveOn_topK {K : Set (ℝ × ℝ)} (hK : GoodBody K) :
    ConcaveOn ℝ (Icc (xMin K) (xMax K)) (topK K) := by
  refine ⟨convex_Icc _ _, fun x1 hx1 x2 hx2 a b ha hb hab => ?_⟩
  have hmem := hK.2.1 (mem_sliceY_topK hK hx1) (mem_sliceY_topK hK hx2) ha hb hab
  exact le_topK hK hmem

private lemma convexOn_botK {K : Set (ℝ × ℝ)} (hK : GoodBody K) :
    ConvexOn ℝ (Icc (xMin K) (xMax K)) (botK K) := by
  refine ⟨convex_Icc _ _, fun x1 hx1 x2 hx2 a b ha hb hab => ?_⟩
  have hmem := hK.2.1 (mem_sliceY_botK hK hx1) (mem_sliceY_botK hK hx2) ha hb hab
  exact botK_le hK hmem

private lemma concaveOn_lenK {K : Set (ℝ × ℝ)} (hK : GoodBody K) :
    ConcaveOn ℝ (Icc (xMin K) (xMax K)) (lenK K) := by
  refine ⟨convex_Icc _ _, fun x1 hx1 x2 hx2 a b ha hb hab => ?_⟩
  have h1 := (concaveOn_topK hK).2 hx1 hx2 ha hb hab
  have h2 := (convexOn_botK hK).2 hx1 hx2 ha hb hab
  simp only [smul_eq_mul, lenK] at h1 h2 ⊢
  linarith

private lemma continuousOn_topK {K : Set (ℝ × ℝ)} (hK : GoodBody K) :
    ContinuousOn (topK K) (Ioo (xMin K) (xMax K)) := by
  simpa [interior_Icc] using (concaveOn_topK hK).continuousOn_interior

private lemma continuousOn_botK {K : Set (ℝ × ℝ)} (hK : GoodBody K) :
    ContinuousOn (botK K) (Ioo (xMin K) (xMax K)) := by
  simpa [interior_Icc] using (convexOn_botK hK).continuousOn_interior

private lemma continuousOn_lenK {K : Set (ℝ × ℝ)} (hK : GoodBody K) :
    ContinuousOn (lenK K) (Ioo (xMin K) (xMax K)) := by
  simpa [interior_Icc] using (concaveOn_lenK hK).continuousOn_interior

private lemma lenK_nonneg {K : Set (ℝ × ℝ)} (hK : GoodBody K) {x : ℝ}
    (hx : x ∈ Icc (xMin K) (xMax K)) : 0 ≤ lenK K x := by
  have hbot : botK K x ≤ topK K x := le_topK hK (mem_sliceY_botK hK hx)
  dsimp [lenK]; linarith

private lemma lenK_pos_on_Ioo {K : Set (ℝ × ℝ)} (hK : GoodBody K) {x : ℝ}
    (hx : x ∈ Ioo (xMin K) (xMax K)) : 0 < lenK K x := by
  obtain ⟨r, hr, hbox⟩ := hK.2.2
  have h0_mem : (0 : ℝ) ∈ Icc (xMin K) (xMax K) :=
    ⟨(xMin_neg_lt_zero hK).le, (zero_lt_xMax hK).le⟩
  have hlen0 : 2 * r ≤ lenK K 0 := by
    have htop : r ≤ topK K 0 := le_topK hK (hbox ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    have hbot : botK K 0 ≤ -r := botK_le hK (hbox ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    dsimp [lenK]; linarith
  have hconc := concaveOn_lenK hK
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hxm : xMin K < 0 := xMin_neg_lt_zero hK
    let t := x / xMin K
    have ht0 : 0 < t := div_pos_of_neg_of_neg hlt hxm
    have ht1 : t < 1 := by
      dsimp [t]; rw [div_lt_one_of_neg hxm]; exact hx.1
    have hxcomb : (1 - t) * 0 + t * xMin K = x := by
      dsimp [t]; field_simp [hxm.ne]; ring
    have hge := hconc.2 h0_mem ⟨le_rfl, by linarith [zero_lt_xMax hK]⟩
      (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
    simp only [smul_eq_mul, hxcomb] at hge
    have hmin_nn : 0 ≤ lenK K (xMin K) := lenK_nonneg hK ⟨le_rfl, by linarith [zero_lt_xMax hK]⟩
    nlinarith
  · linarith
  · have hxp : 0 < xMax K := zero_lt_xMax hK
    let t := x / xMax K
    have ht0 : 0 < t := div_pos hgt hxp
    have ht1 : t < 1 := (div_lt_one hxp).mpr hx.2
    have hxcomb : (1 - t) * 0 + t * xMax K = x := by
      dsimp [t]; field_simp [hxp.ne']; ring
    have hge := hconc.2 h0_mem ⟨by linarith [xMin_neg_lt_zero hK], le_rfl⟩
      (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
    simp only [smul_eq_mul, hxcomb] at hge
    have hmax_nn : 0 ≤ lenK K (xMax K) := lenK_nonneg hK ⟨by linarith [xMin_neg_lt_zero hK], le_rfl⟩
    nlinarith

private lemma lenK_intervalIntegrable {K : Set (ℝ × ℝ)} (hK : GoodBody K) :
    IntervalIntegrable (lenK K) volume (xMin K) (xMax K) := by
  have hle : xMin K ≤ xMax K := le_trans (xMin_neg_lt_zero hK).le (zero_lt_xMax hK).le
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
  obtain ⟨R, hR⟩ := hK.1.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hbound : ∀ x ∈ Ioo (xMin K) (xMax K), ‖lenK K x‖ ≤ 2 * max R 0 := by
    intro x hx
    have hxIcc : x ∈ Icc (xMin K) (xMax K) := Ioo_subset_Icc_self hx
    have htop : |topK K x| ≤ max R 0 := by
      have hm := hR (mem_sliceY_topK hK hxIcc)
      simp only [Metric.mem_closedBall, dist_zero_right] at hm
      exact le_trans (norm_snd_le (x, topK K x)) (le_trans hm (le_max_left R 0))
    have hbot : |botK K x| ≤ max R 0 := by
      have hm := hR (mem_sliceY_botK hK hxIcc)
      simp only [Metric.mem_closedBall, dist_zero_right] at hm
      exact le_trans (norm_snd_le (x, botK K x)) (le_trans hm (le_max_left R 0))
    rw [Real.norm_eq_abs, abs_of_nonneg (lenK_nonneg hK hxIcc)]
    have h1 := (abs_le.mp htop).2
    have h2 := (abs_le.mp hbot).1
    dsimp [lenK]; linarith
  exact ⟨(continuousOn_lenK hK).aestronglyMeasurable measurableSet_Ioo,
    .restrict_of_bounded (C := 2 * max R 0) measure_Ioo_lt_top
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; exact hbound x hx)⟩

private lemma volume_real_eq_integral_lenK {K : Set (ℝ × ℝ)} (hK : GoodBody K) :
    volume.real K = ∫ x in xMin K..xMax K, lenK K x := by
  have hle : xMin K ≤ xMax K := le_trans (xMin_neg_lt_zero hK).le (zero_lt_xMax hK).le
  have hmeas : MeasurableSet K := hK.1.isClosed.measurableSet
  have hvol : volume K = ENNReal.ofReal (∫ x in xMin K..xMax K, lenK K x) := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_apply hmeas]
    have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' K) =
        if x ∈ Icc (xMin K) (xMax K) then ENNReal.ofReal (lenK K x) else 0 := by
      intro x
      by_cases hx : x ∈ Icc (xMin K) (xMax K)
      · rw [if_pos hx]
        have heq : Prod.mk x ⁻¹' K = Icc (botK K x) (topK K x) := sliceY_eq_Icc hK hx
        rw [heq, Real.volume_Icc]; rfl
      · rw [if_neg hx]
        have hemp : Prod.mk x ⁻¹' K = ∅ := by
          ext y
          simp only [mem_preimage, mem_empty_iff_false, iff_false]
          intro hxy
          exact hx ((projX_eq_Icc hK) ▸ ⟨(x, y), hxy, rfl⟩)
        rw [hemp, measure_empty]
    simp_rw [hslice]
    have hint : ∫⁻ x, (if x ∈ Icc (xMin K) (xMax K) then ENNReal.ofReal (lenK K x) else 0) =
        ∫⁻ x in Icc (xMin K) (xMax K), ENNReal.ofReal (lenK K x) := by
      rw [← lintegral_indicator measurableSet_Icc]
      congr 1; ext x; by_cases hx : x ∈ Icc (xMin K) (xMax K) <;> simp [hx]
    rw [hint, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    · change IntegrableOn (lenK K) (Icc (xMin K) (xMax K)) volume
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (lenK_intervalIntegrable hK)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact lenK_nonneg hK hx
  have hint_nn : 0 ≤ ∫ x in xMin K..xMax K, lenK K x :=
    intervalIntegral.integral_nonneg hle (fun x hx => lenK_nonneg hK hx)
  simp only [Measure.real, hvol, ENNReal.toReal_ofReal hint_nn]

private lemma volume_real_pos {K : Set (ℝ × ℝ)} (hK : GoodBody K) : 0 < volume.real K := by
  obtain ⟨hc, _, r, hr, hbox⟩ := hK
  have hmono : volume.real (Icc (-r) r ×ˢ Icc (-r) r) ≤ volume.real K :=
    measureReal_mono hbox hc.measure_lt_top.ne
  have hsq : volume.real (Icc (-r) r ×ˢ Icc (-r) r) = (2 * r) ^ 2 := by
    simp only [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hsq] at hmono
  nlinarith

private lemma symm_topK_botK {K : Set (ℝ × ℝ)} (hK : GoodBody K)
    (hsym : ∀ p ∈ K, -p ∈ K) :
    xMin K = -xMax K ∧
    (∀ x, topK K (-x) = -botK K x) ∧
    (∀ x, botK K (-x) = -topK K x) ∧
    (∀ x, lenK K (-x) = lenK K x) ∧
    (∀ x, midK K (-x) = -midK K x) := by
  have hproj_neg : ∀ x, x ∈ projX K ↔ -x ∈ projX K := by
    intro x; constructor
    · rintro ⟨⟨a, b⟩, hab, rfl⟩; exact ⟨(-a, -b), hsym _ hab, rfl⟩
    · rintro ⟨⟨a, b⟩, hab, hax⟩; exact ⟨(-a, -b), hsym _ hab, by dsimp at hax ⊢; linarith⟩
  have hxmin : xMin K = -xMax K := by
    apply le_antisymm
    · have hmem : -xMax K ∈ projX K :=
        (hproj_neg _).mp ((projX_compact hK).sSup_mem (projX_nonempty hK))
      exact csInf_le (projX_compact hK).bddBelow hmem
    · have hmem : -xMin K ∈ projX K :=
        (hproj_neg _).mp ((projX_compact hK).sInf_mem (projX_nonempty hK))
      have hle : -xMin K ≤ xMax K := le_csSup (projX_compact hK).bddAbove hmem
      linarith
  have hslice_neg : ∀ x, sliceY K (-x) = Neg.neg '' sliceY K x := by
    intro x; ext y; simp only [sliceY, mem_ofPred, mem_image]
    constructor
    · intro h; refine ⟨-y, ?_, neg_neg y⟩
      have := hsym (-x, y) h; simpa using this
    · rintro ⟨z, hz, rfl⟩
      have := hsym (x, z) hz; simpa using this
  have htop : ∀ x, topK K (-x) = -botK K x := by
    intro x
    simp only [topK, botK, hslice_neg x]
    have hneg_eq : Neg.neg '' sliceY K x = -(sliceY K x) := by ext y; simp
    rw [hneg_eq, Real.sSup_neg]
  have hbot : ∀ x, botK K (-x) = -topK K x := by
    intro x
    have := htop (-x)
    rw [neg_neg] at this
    linarith
  refine ⟨hxmin, htop, hbot, fun x => ?_, fun x => ?_⟩
  · dsimp [lenK]; rw [htop x, hbot x]; ring
  · dsimp [midK]; rw [htop x, hbot x]; ring

-- ============================================================
-- Section 4: Sharp 1D-calculus inequalities & equality cases
-- ============================================================

private lemma integral_sqrt_one_sub_sq_zero_one :
    ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) = Real.pi / 4 := by
  have hcont : Continuous (fun x : ℝ => Real.sqrt (1 - x ^ 2)) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1) 0) (hcont.intervalIntegrable (μ := volume) 0 1)
  have heven : ∫ x in (-1 : ℝ)..0, Real.sqrt (1 - x ^ 2) =
      ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (f := fun x : ℝ => Real.sqrt (1 - x ^ 2))
    simpa [neg_sq] using h.symm
  have htot := integral_sqrt_one_sub_sq
  linarith

-- Key helper: a continuous nonnegative function on (0, 1) whose integral over [ε, 1 - ε]
-- is bounded by C * ε for all small ε > 0 must vanish identically on (0, 1).
private lemma eq_zero_of_integral_le_mul_eps {g : ℝ → ℝ} {C : ℝ}
    (hg_cont : ContinuousOn g (Ioo 0 1))
    (hg_nn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ g t)
    (hC : 0 ≤ C)
    (hbound : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∫ t in ε..(1 - ε), g t ≤ C * ε) :
    ∀ t ∈ Ioo (0 : ℝ) 1, g t = 0 := by
  intro t0 ht0
  by_contra hne
  have hpos : 0 < g t0 := lt_of_le_of_ne (hg_nn t0 ht0) (Ne.symm hne)
  have hcontAt : ContinuousAt g t0 := hg_cont.continuousAt (isOpen_Ioo.mem_nhds ht0)
  have hev : ∀ᶠ t in 𝓝 t0, g t0 / 2 ≤ g t :=
    hcontAt.eventually (Ici_mem_nhds (by linarith))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := hev
  let δ : ℝ := min (δ0 / 2) (min (t0 / 2) ((1 - t0) / 2))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith [ht0.1]) (by linarith [ht0.2]))
  have hδ_lt_δ0 : δ < δ0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht0_sub : 0 < t0 - δ := by
    have : δ ≤ t0 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith [ht0.1]
  have ht0_add : t0 + δ < 1 := by
    have : δ ≤ (1 - t0) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith [ht0.2]
  let ε : ℝ := min (min (t0 - δ) (1 - (t0 + δ))) (min (1 / 4) (δ * g t0 / (2 * (C + 1))))
  have hε_pos : 0 < ε := by
    refine lt_min (lt_min ht0_sub (by linarith)) (lt_min (by norm_num) (div_pos (by positivity) (by linarith)))
  have hε_half : ε < 1 / 2 :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)
  have hε_le_l : ε ≤ t0 - δ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_le_r : t0 + δ ≤ 1 - ε := by
    have : ε ≤ 1 - (t0 + δ) := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hint_sub : IntervalIntegrable g volume ε (1 - ε) := by
    refine (hg_cont.mono ?_).intervalIntegrable_of_Icc (by linarith)
    intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmono_int : ∫ t in (t0 - δ)..(t0 + δ), g t ≤ ∫ t in ε..(1 - ε), g t := by
    have h1 : IntervalIntegrable g volume ε (t0 - δ) := hint_sub.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le (by linarith)]; exact ⟨hε_le_l, by linarith⟩))
    have h2 : IntervalIntegrable g volume (t0 - δ) (t0 + δ) := hint_sub.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by linarith)]; exact ⟨hε_le_l, by linarith⟩) (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hε_le_r⟩))
    have h3 : IntervalIntegrable g volume (t0 + δ) (1 - ε) := hint_sub.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, hε_le_r⟩))
    have hnn1 : 0 ≤ ∫ t in ε..(t0 - δ), g t :=
      intervalIntegral.integral_nonneg hε_le_l fun t ht => hg_nn t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hnn3 : 0 ≤ ∫ t in (t0 + δ)..(1 - ε), g t :=
      intervalIntegral.integral_nonneg hε_le_r fun t ht => hg_nn t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
    linarith
  have hlow : δ * g t0 ≤ ∫ t in (t0 - δ)..(t0 + δ), g t := by
    have hconst : ∫ t in (t0 - δ)..(t0 + δ), (g t0 / 2) = δ * g t0 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ?_ ?_
    · exact (hg_cont.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩).intervalIntegrable_of_Icc (by linarith)
    · intro t ht
      apply hδ0
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
  have hup : ∫ t in ε..(1 - ε), g t ≤ C * ε := hbound ε hε_pos hε_half
  have hCε : C * ε ≤ δ * g t0 / 2 := by
    have hε_small : ε ≤ δ * g t0 / (2 * (C + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
    have h1 : (C + 1) * ε ≤ δ * g t0 / 2 := by
      have := mul_le_mul_of_nonneg_left hε_small (show 0 ≤ C + 1 by linarith)
      have hsimp : (C + 1) * (δ * g t0 / (2 * (C + 1))) = δ * g t0 / 2 := by
        field_simp [show C + 1 ≠ 0 by linarith]
      linarith
    nlinarith
  have hpos_dg : 0 < δ * g t0 := mul_pos hδ_pos hpos
  linarith

-- Lemma 4.1: Quantile inverse of a positive continuous integrable function on (a, b).
private lemma quantile_inv {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Ioo a b))
    (hf_pos : ∀ x ∈ Ioo a b, 0 < f x)
    (hf_int : IntervalIntegrable f volume a b) :
    let A := ∫ x in a..b, f x
    0 < A ∧
    ∃ x : ℝ → ℝ,
      (∀ t ∈ Ioo (0 : ℝ) 1, x t ∈ Ioo a b) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt x (A / f (x t)) t) ∧
      StrictMonoOn x (Ioo 0 1) ∧
      (∀ s ∈ Ioo a b, ∃ t ∈ Ioo (0 : ℝ) 1, x t = s) ∧
      Tendsto x (𝓝[>] 0) (𝓝 a) ∧
      Tendsto (fun ε => x (1 - ε)) (𝓝[>] 0) (𝓝 b) := by
  intro A
  have hint_sub : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b → IntervalIntegrable f volume c d := fun c d hac hcd hdb =>
    hf_int.mono_set (by
      rw [uIcc_of_le hcd, uIcc_of_le hab.le]
      intro u hu; exact ⟨le_trans hac hu.1, le_trans hu.2 hdb⟩)
  have hint_nn : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b → 0 ≤ ∫ u in c..d, f u := by
    intro c d hac hcd hdb
    rw [intervalIntegral.integral_of_le hcd, ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun u hu =>
      (hf_pos u ⟨lt_of_le_of_lt hac hu.1, lt_of_lt_of_le hu.2 hdb⟩).le
  have hA_pos : 0 < A := by
    let c := a + (b - a) / 4
    let d := b - (b - a) / 4
    have hcd : c < d := by dsimp [c, d]; linarith
    have hsubIcc : Icc c d ⊆ Ioo a b := fun u hu => ⟨by dsimp [c] at hu; linarith [hu.1], by dsimp [d] at hu; linarith [hu.2]⟩
    obtain ⟨m_pt, hm_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn ⟨c, left_mem_Icc.mpr hcd.le⟩ (hf_cont.mono hsubIcc)
    have hm_pos : 0 < f m_pt := hf_pos m_pt (hsubIcc hm_mem)
    have hmid_pos : f m_pt * (d - c) ≤ ∫ u in c..d, f u := by
      have hconst : ∫ _ in c..d, f m_pt = f m_pt * (d - c) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      exact intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const
        (hint_sub c d (by dsimp [c]; linarith) hcd.le (by dsimp [d]; linarith)) (fun u hu => hm_min hu)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub a c le_rfl (by dsimp [c]; linarith) (by dsimp [c]; linarith))
      (hint_sub c d (by dsimp [c]; linarith) hcd.le (by dsimp [d]; linarith))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub a d le_rfl (by dsimp [d]; linarith) (by dsimp [d]; linarith))
      (hint_sub d b (by dsimp [d]; linarith) (by dsimp [d]; linarith) le_rfl)
    have hnn1 := hint_nn a c le_rfl (by dsimp [c]; linarith) (by dsimp [c]; linarith)
    have hnn2 := hint_nn d b (by dsimp [d]; linarith) (by dsimp [d]; linarith) le_rfl
    have hmul_pos : 0 < f m_pt * (d - c) := mul_pos hm_pos (by linarith)
    dsimp [A]; linarith
  refine ⟨hA_pos, ?_⟩
  let F : ℝ → ℝ := fun u => (∫ s in a..u, f s) / A
  have hF_a : F a = 0 := by simp [F]
  have hF_b : F b = 1 := by dsimp [F, A]; exact div_self hA_pos.ne'
  have hF_cont : ContinuousOn F (Icc a b) := by
    have hf_ion : IntegrableOn f (uIcc a b) volume := by
      rw [uIcc_of_le hab.le, integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hf_int
    have hprim : ContinuousOn (fun u => ∫ s in a..u, f s) (Icc a b) := by
      have := intervalIntegral.continuousOn_primitive_interval (a := a) (b := b) hf_ion
      simpa [uIcc_of_le hab.le] using this
    exact hprim.div_const A
  have hF_deriv : ∀ u ∈ Ioo a b, HasDerivAt F (f u / A) u := by
    intro u hu
    have hcontAt : ContinuousAt f u := hf_cont.continuousAt (isOpen_Ioo.mem_nhds hu)
    have hint_au : IntervalIntegrable f volume a u := hint_sub a u le_rfl hu.1.le hu.2.le
    have h1 := intervalIntegral.integral_hasDerivAt_right hint_au
      (hf_cont.stronglyMeasurableAtFilter isOpen_Ioo u hu) hcontAt
    exact h1.div_const A
  have hF_mono : StrictMonoOn F (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hF_cont fun u hu => ?_
    rw [interior_Icc] at hu
    rw [(hF_deriv u hu).deriv]
    exact div_pos (hf_pos u hu) hA_pos
  have hF_surj : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ u ∈ Ioo a b, F u = t := by
    intro t ht
    have hmem : t ∈ Icc (F a) (F b) := by rw [hF_a, hF_b]; exact ⟨ht.1.le, ht.2.le⟩
    obtain ⟨u, huIcc, hFu⟩ := intermediate_value_Icc hab.le hF_cont hmem
    refine ⟨u, ⟨?_, ?_⟩, hFu⟩
    · refine lt_of_le_of_ne huIcc.1 ?_
      intro heq; rw [← heq, hF_a] at hFu; linarith [ht.1]
    · refine lt_of_le_of_ne huIcc.2 ?_
      intro heq; rw [heq, hF_b] at hFu; linarith [ht.2]
  classical
  let x : ℝ → ℝ := fun t => if h : t ∈ Ioo (0 : ℝ) 1 then (hF_surj t h).choose else a
  have hx_mem : ∀ t ∈ Ioo (0 : ℝ) 1, x t ∈ Ioo a b := fun t ht => by
    dsimp [x]; rw [dif_pos ht]; exact (hF_surj t ht).choose_spec.1
  have hFx : ∀ t ∈ Ioo (0 : ℝ) 1, F (x t) = t := fun t ht => by
    dsimp [x]; rw [dif_pos ht]; exact (hF_surj t ht).choose_spec.2
  have hx_mono : StrictMonoOn x (Ioo 0 1) := by
    intro t1 ht1 t2 ht2 h12
    by_contra hle; push Not at hle
    have hF_le : F (x t2) ≤ F (x t1) :=
      hF_mono.monotoneOn (Ioo_subset_Icc_self (hx_mem t2 ht2)) (Ioo_subset_Icc_self (hx_mem t1 ht1)) hle
    rw [hFx t1 ht1, hFx t2 ht2] at hF_le
    linarith
  have hx_contAt : ∀ t ∈ Ioo (0 : ℝ) 1, ContinuousAt x t := by
    intro t ht
    rw [Metric.continuousAt_iff]
    intro ε hε
    let u := x t
    have hu : u ∈ Ioo a b := hx_mem t ht
    let δ1 : ℝ := min (ε / 2) (min ((u - a) / 2) ((b - u) / 2))
    have hδ1_pos : 0 < δ1 := lt_min (by linarith) (lt_min (by linarith [hu.1]) (by linarith [hu.2]))
    have hδ1_le1 : δ1 ≤ (u - a) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ1_le2 : δ1 ≤ (b - u) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hu_l : u - δ1 ∈ Ioo a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hu_r : u + δ1 ∈ Ioo a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hFl : F (u - δ1) < t := by
      rw [← hFx t ht]; exact hF_mono (Ioo_subset_Icc_self hu_l) (Ioo_subset_Icc_self hu) (by linarith)
    have hFr : t < F (u + δ1) := by
      rw [← hFx t ht]; exact hF_mono (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hu_r) (by linarith)
    let η : ℝ := min (min (t - F (u - δ1)) (F (u + δ1) - t)) (min t (1 - t))
    have hη_pos : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (lt_min ht.1 (by linarith [ht.2]))
    refine ⟨η, hη_pos, fun s hs => ?_⟩
    rw [Real.dist_eq, abs_lt] at hs ⊢
    have hs_mem : s ∈ Ioo (0 : ℝ) 1 := by
      have h1 : η ≤ t := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 : η ≤ 1 - t := le_trans (min_le_right _ _) (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hFs_gt : F (u - δ1) < F (x s) := by
      rw [hFx s hs_mem]
      have : η ≤ t - F (u - δ1) := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    have hFs_lt : F (x s) < F (u + δ1) := by
      rw [hFx s hs_mem]
      have : η ≤ F (u + δ1) - t := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    have hxs_gt : u - δ1 < x s := by
      by_contra hle; push Not at hle
      have := hF_mono.monotoneOn (Ioo_subset_Icc_self (hx_mem s hs_mem)) (Ioo_subset_Icc_self hu_l) hle
      linarith
    have hxs_lt : x s < u + δ1 := by
      by_contra hle; push Not at hle
      have := hF_mono.monotoneOn (Ioo_subset_Icc_self hu_r) (Ioo_subset_Icc_self (hx_mem s hs_mem)) hle
      linarith
    have hδ1_le : δ1 ≤ ε / 2 := min_le_left _ _
    constructor <;> linarith
  have hx_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt x (A / f (x t)) t := by
    intro t ht
    have hinv : (f (x t) / A)⁻¹ = A / f (x t) := inv_div _ _
    rw [← hinv]
    refine HasDerivAt.of_local_left_inverse (hx_contAt t ht)
      (hF_deriv (x t) (hx_mem t ht))
      (div_pos (hf_pos (x t) (hx_mem t ht)) hA_pos).ne' ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hFx s hs
  have hx_surj : ∀ s ∈ Ioo a b, ∃ t ∈ Ioo (0 : ℝ) 1, x t = s := by
    intro s hs
    have hFt0 : 0 < F s := by
      rw [← hF_a]; exact hF_mono (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hs) hs.1
    have hFt1 : F s < 1 := by
      rw [← hF_b]; exact hF_mono (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr hab.le) hs.2
    refine ⟨F s, ⟨hFt0, hFt1⟩, ?_⟩
    exact hF_mono.injOn (Ioo_subset_Icc_self (hx_mem (F s) ⟨hFt0, hFt1⟩))
      (Ioo_subset_Icc_self hs) (hFx (F s) ⟨hFt0, hFt1⟩)
  have hx_tend_a : Tendsto x (𝓝[>] 0) (𝓝 a) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let c := min (a + ε / 2) ((a + b) / 2)
    have hc : c ∈ Ioo a b := ⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
    have hFc0 : 0 < F c := by
      rw [← hF_a]; exact hF_mono (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hc) hc.1
    have hFc1 : F c < 1 := by
      rw [← hF_b]; exact hF_mono (Ioo_subset_Icc_self hc) (right_mem_Icc.mpr hab.le) hc.2
    refine ⟨F c, hFc0, fun t ht hdist => ?_⟩
    rw [mem_Ioi] at ht
    rw [Real.dist_eq, sub_zero, abs_of_pos ht] at hdist
    have htIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht, lt_trans hdist hFc1⟩
    have hxt_lt : x t < c := by
      by_contra hle; push Not at hle
      have := hF_mono.monotoneOn (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self (hx_mem t htIoo)) hle
      rw [hFx t htIoo] at this; linarith
    have hxt_gt : a < x t := (hx_mem t htIoo).1
    have hc_le : c ≤ a + ε / 2 := min_le_left _ _
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hx_tend_b : Tendsto (fun ε => x (1 - ε)) (𝓝[>] 0) (𝓝 b) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let c := max (b - ε / 2) ((a + b) / 2)
    have hc : c ∈ Ioo a b := ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt (by linarith) (by linarith)⟩
    have hFc0 : 0 < F c := by
      rw [← hF_a]; exact hF_mono (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hc) hc.1
    have hFc1 : F c < 1 := by
      rw [← hF_b]; exact hF_mono (Ioo_subset_Icc_self hc) (right_mem_Icc.mpr hab.le) hc.2
    refine ⟨1 - F c, by linarith, fun t ht hdist => ?_⟩
    rw [mem_Ioi] at ht
    rw [Real.dist_eq, sub_zero, abs_of_pos ht] at hdist
    have htIoo : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hxt_gt : c < x (1 - t) := by
      by_contra hle; push Not at hle
      have := hF_mono.monotoneOn (Ioo_subset_Icc_self (hx_mem (1 - t) htIoo)) (Ioo_subset_Icc_self hc) hle
      rw [hFx (1 - t) htIoo] at this; linarith
    have hxt_lt : x (1 - t) < b := (hx_mem (1 - t) htIoo).2
    have hc_ge : b - ε / 2 ≤ c := le_max_left _ _
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact ⟨x, hx_mem, hx_deriv, hx_mono, hx_surj, hx_tend_a, hx_tend_b⟩

-- Lemma 4.2: 1D quantile Brunn-Minkowski for K and symmBody K, with equality characterization.
private lemma xMax_symmBody {K : Set (ℝ × ℝ)} (hK : GoodBody K) :
    xMax (symmBody K) = (xMax K - xMin K) / 2 := by
  have hK' : GoodBody (symmBody K) := by
    obtain ⟨hc, hv, r, hr, hbox⟩ := hK
    refine ⟨symmBody_compact hc, symmBody_convex hv, r, hr, ?_⟩
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hneg : (-x, -y) ∈ Icc (-r) r ×ˢ Icc (-r) r :=
      ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩
    exact ⟨(x, y), hbox ⟨hx, hy⟩, (-x, -y), hbox hneg, by ext <;> dsimp <;> ring⟩
  apply le_antisymm
  · refine csSup_le (projX_nonempty hK') ?_
    rintro _ ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩
    have hp_le : p.1 ≤ xMax K := le_csSup (projX_compact hK).bddAbove ⟨p, hp, rfl⟩
    have hq_ge : xMin K ≤ q.1 := csInf_le (projX_compact hK).bddBelow ⟨q, hq, rfl⟩
    dsimp; linarith
  · have hmax_mem : (xMax K, topK K (xMax K)) ∈ K :=
      mem_sliceY_topK hK ⟨le_trans (xMin_neg_lt_zero hK).le (zero_lt_xMax hK).le, le_rfl⟩
    have hmin_mem : (xMin K, botK K (xMin K)) ∈ K :=
      mem_sliceY_botK hK ⟨le_rfl, le_trans (xMin_neg_lt_zero hK).le (zero_lt_xMax hK).le⟩
    have hmem : ((xMax K - xMin K) / 2) ∈ projX (symmBody K) :=
      ⟨(1 / 2 : ℝ) • ((xMax K, topK K (xMax K)) - (xMin K, botK K (xMin K))),
        ⟨_, hmax_mem, _, hmin_mem, rfl⟩, by dsimp; ring⟩
    exact le_csSup (projX_compact hK').bddAbove hmem

private lemma goodBody_symmBody {K : Set (ℝ × ℝ)} (hK : GoodBody K) : GoodBody (symmBody K) := by
  obtain ⟨hc, hv, r, hr, hbox⟩ := hK
  refine ⟨symmBody_compact hc, symmBody_convex hv, r, hr, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hneg : (-x, -y) ∈ Icc (-r) r ×ˢ Icc (-r) r :=
    ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩
  exact ⟨(x, y), hbox ⟨hx, hy⟩, (-x, -y), hbox hneg, by ext <;> dsimp <;> ring⟩

private lemma brunn_minkowski_symm {K : Set (ℝ × ℝ)} (hK : GoodBody K) :
    let K' := symmBody K
    let cx := (xMin K + xMax K) / 2
    volume.real K ≤ volume.real K' ∧
    (volume.real K = volume.real K' →
      ∀ u ∈ Ioo (-xMax K') (xMax K'),
        cx + u ∈ Ioo (xMin K) (xMax K) ∧
        cx - u ∈ Ioo (xMin K) (xMax K) ∧
        lenK K (cx + u) = lenK K' u ∧
        topK K' u = (topK K (cx + u) - botK K (cx - u)) / 2) := by
  intro K' cx
  have hK' : GoodBody K' := goodBody_symmBody hK
  have ha' : xMax K' = (xMax K - xMin K) / 2 := xMax_symmBody hK
  have hmin' : xMin K' = -xMax K' := (symm_topK_botK hK' (fun _ hp => symmBody_neg hp)).1
  have hab : xMin K < xMax K := lt_trans (xMin_neg_lt_zero hK) (zero_lt_xMax hK)
  have hq := quantile_inv hab (continuousOn_lenK hK) (fun _ hx => lenK_pos_on_Ioo hK hx)
    (lenK_intervalIntegrable hK)
  have hA_eq : ∫ u in xMin K..xMax K, lenK K u = volume.real K := (volume_real_eq_integral_lenK hK).symm
  obtain ⟨hA_pos, x, hx_mem, hx_deriv, hx_mono, hx_surj, hx_a, hx_b⟩ := hq
  rw [hA_eq] at hA_pos hx_deriv
  set A := volume.real K
  let z : ℝ → ℝ := fun t => (x t - x (1 - t)) / 2
  have hz_mem : ∀ t ∈ Ioo (0 : ℝ) 1, z t ∈ Ioo (-xMax K') (xMax K') := by
    intro t ht
    have h1 := hx_mem t ht
    have h2 := hx_mem (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    dsimp [z]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, ha']
  have hz_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt z ((A / 2) * (1 / lenK K (x t) + 1 / lenK K (x (1 - t)))) t := by
    intro t ht
    have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 := hx_deriv t ht
    have h2 : HasDerivAt (fun s => x (1 - s)) (-(A / lenK K (x (1 - t)))) t := by
      have hc := (hx_deriv (1 - t) ht').comp t ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
      simpa [Function.comp_def] using hc
    have h3 : HasDerivAt (fun s => (x s - x (1 - s)) / 2)
        ((A / lenK K (x t) - -(A / lenK K (x (1 - t)))) / 2) t :=
      (h1.sub h2).div_const 2
    convert h3 using 1; ring
  have hz_deriv_pos : ∀ t ∈ Ioo (0 : ℝ) 1,
      0 < (A / 2) * (1 / lenK K (x t) + 1 / lenK K (x (1 - t))) := by
    intro t ht
    have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 : 0 < lenK K (x t) := lenK_pos_on_Ioo hK (hx_mem t ht)
    have h2 : 0 < lenK K (x (1 - t)) := lenK_pos_on_Ioo hK (hx_mem (1 - t) ht')
    positivity
  have htop_ge : ∀ t ∈ Ioo (0 : ℝ) 1,
      (topK K (x t) - botK K (x (1 - t))) / 2 ≤ topK K' (z t) := by
    intro t ht
    have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hp := mem_sliceY_topK hK (Ioo_subset_Icc_self (hx_mem t ht))
    have hq := mem_sliceY_botK hK (Ioo_subset_Icc_self (hx_mem (1 - t) ht'))
    have hmem : (z t, (topK K (x t) - botK K (x (1 - t))) / 2) ∈ K' :=
      ⟨_, hp, _, hq, by ext <;> dsimp [z] <;> ring⟩
    exact le_topK hK' hmem
  have hbot_le : ∀ t ∈ Ioo (0 : ℝ) 1,
      botK K' (z t) ≤ (botK K (x t) - topK K (x (1 - t))) / 2 := by
    intro t ht
    have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hp := mem_sliceY_botK hK (Ioo_subset_Icc_self (hx_mem t ht))
    have hq := mem_sliceY_topK hK (Ioo_subset_Icc_self (hx_mem (1 - t) ht'))
    have hmem : (z t, (botK K (x t) - topK K (x (1 - t))) / 2) ∈ K' :=
      ⟨_, hp, _, hq, by ext <;> dsimp [z] <;> ring⟩
    exact botK_le hK' hmem
  have hlen_ge : ∀ t ∈ Ioo (0 : ℝ) 1,
      (lenK K (x t) + lenK K (x (1 - t))) / 2 ≤ lenK K' (z t) := by
    intro t ht
    have h1 := htop_ge t ht
    have h2 := hbot_le t ht
    dsimp [lenK]; linarith
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
      A ≤ lenK K' (z t) * ((A / 2) * (1 / lenK K (x t) + 1 / lenK K (x (1 - t)))) := by
    intro t ht
    have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    set u := lenK K (x t)
    set v := lenK K (x (1 - t))
    have hu : 0 < u := lenK_pos_on_Ioo hK (hx_mem t ht)
    have hv : 0 < v := lenK_pos_on_Ioo hK (hx_mem (1 - t) ht')
    have h1 := hlen_ge t ht
    have h2 : A ≤ ((u + v) / 2) * ((A / 2) * (1 / u + 1 / v)) := by
      have hid : ((u + v) / 2) * ((A / 2) * (1 / u + 1 / v)) - A = A * (u - v) ^ 2 / (4 * u * v) := by
        field_simp [hu.ne', hv.ne']; ring
      have hnn : 0 ≤ A * (u - v) ^ 2 / (4 * u * v) := by positivity
      linarith
    exact le_trans h2 (mul_le_mul_of_nonneg_right h1 (hz_deriv_pos t ht).le)
  have hint_eps : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∫ t in ε..(1 - ε), lenK K' (z t) * ((A / 2) * (1 / lenK K (x t) + 1 / lenK K (x (1 - t)))) ≤
        volume.real K' := by
    intro ε hε0 hε1
    have hsubIcc : Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hz_cont : ContinuousOn z (uIcc ε (1 - ε)) := by
      rw [uIcc_of_le (by linarith)]
      exact fun t ht => (hz_deriv t (hsubIcc ht)).continuousAt.continuousWithinAt
    have hcov : ∫ t in ε..(1 - ε),
        lenK K' (z t) * ((A / 2) * (1 / lenK K (x t) + 1 / lenK K (x (1 - t)))) =
        ∫ u in z ε..z (1 - ε), lenK K' u := by
      change ∫ t in ε..(1 - ε),
        (lenK K' ∘ z) t * ((A / 2) * (1 / lenK K (x t) + 1 / lenK K (x (1 - t)))) = _
      refine intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hz_cont ?_ ?_
      · intro t ht; rw [min_eq_left (by linarith), max_eq_right (by linarith)] at ht
        exact hz_deriv t (hsubIcc (Ioo_subset_Icc_self ht))
      · intro t ht; rw [min_eq_left (by linarith), max_eq_right (by linarith)] at ht
        exact (hz_deriv_pos t (hsubIcc (Ioo_subset_Icc_self ht))).le
    rw [hcov, volume_real_eq_integral_lenK hK', hmin']
    have hzε_mem := hz_mem ε ⟨hε0, by linarith⟩
    have hz1ε_mem := hz_mem (1 - ε) ⟨by linarith, by linarith⟩
    have hzle : z ε ≤ z (1 - ε) := by
      have h1 : x ε ≤ x (1 - ε) := hx_mono.monotoneOn ⟨hε0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      dsimp [z]; rw [show 1 - (1 - ε) = ε by ring]; linarith
    have hint_all : IntervalIntegrable (lenK K') volume (-xMax K') (xMax K') := by
      simpa [hmin'] using lenK_intervalIntegrable hK'
    have h1 := hint_all.mono_set (by rw [uIcc_of_le hzε_mem.1.le, uIcc_of_le (by linarith [zero_lt_xMax hK'])]; intro u hu; exact ⟨hu.1, le_trans hu.2 hzε_mem.2.le⟩)
    have h2 := hint_all.mono_set (by rw [uIcc_of_le hzle, uIcc_of_le (by linarith [zero_lt_xMax hK'])]; intro u hu; exact ⟨le_trans hzε_mem.1.le hu.1, le_trans hu.2 hz1ε_mem.2.le⟩)
    have h3 := hint_all.mono_set (by rw [uIcc_of_le hz1ε_mem.2.le, uIcc_of_le (by linarith [zero_lt_xMax hK'])]; intro u hu; exact ⟨le_trans hz1ε_mem.1.le hu.1, hu.2⟩)
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3
    have hnn1 : 0 ≤ ∫ u in (-xMax K')..z ε, lenK K' u :=
      intervalIntegral.integral_nonneg hzε_mem.1.le fun u hu => lenK_nonneg hK' (by rw [hmin']; exact ⟨hu.1, le_trans hu.2 hzε_mem.2.le⟩)
    have hnn3 : 0 ≤ ∫ u in z (1 - ε)..xMax K', lenK K' u :=
      intervalIntegral.integral_nonneg hz1ε_mem.2.le fun u hu => lenK_nonneg hK' (by rw [hmin']; exact ⟨le_trans hz1ε_mem.1.le hu.1, hu.2⟩)
    linarith
  have hineq : A ≤ volume.real K' := by
    by_contra hlt; push Not at hlt
    let ε : ℝ := min (1 / 4) ((A - volume.real K') / (4 * A))
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hsubIcc : Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hcont_lhs : ContinuousOn (fun t => lenK K' (z t) * ((A / 2) * (1 / lenK K (x t) + 1 / lenK K (x (1 - t))))) (Ioo 0 1) := by
      have hx_c : ContinuousOn x (Ioo 0 1) := fun t ht => (hx_deriv t ht).continuousAt.continuousWithinAt
      have hz_c : ContinuousOn z (Ioo 0 1) := fun t ht => (hz_deriv t ht).continuousAt.continuousWithinAt
      have h1 : ContinuousOn (fun t => lenK K' (z t)) (Ioo 0 1) :=
        (continuousOn_lenK hK').comp hz_c (fun t ht => by rw [hmin']; exact hz_mem t ht)
      have h2 : ContinuousOn (fun t => lenK K (x t)) (Ioo 0 1) :=
        (continuousOn_lenK hK).comp hx_c (fun t ht => hx_mem t ht)
      have h3 : ContinuousOn (fun t => lenK K (x (1 - t))) (Ioo 0 1) :=
        (continuousOn_lenK hK).comp (hx_c.comp (continuous_const.sub continuous_id).continuousOn
          (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)) (fun t ht => hx_mem (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      exact h1.mul (continuousOn_const.mul ((continuousOn_const.div h2 fun t ht => (lenK_pos_on_Ioo hK (hx_mem t ht)).ne').add
        (continuousOn_const.div h3 fun t ht => (lenK_pos_on_Ioo hK (hx_mem (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)).ne')))
    have hlow : A * (1 - 2 * ε) ≤ ∫ t in ε..(1 - ε),
        lenK K' (z t) * ((A / 2) * (1 / lenK K (x t) + 1 / lenK K (x (1 - t)))) := by
      have hconst : ∫ _ in ε..(1 - ε), A = A * (1 - 2 * ε) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((hcont_lhs.mono hsubIcc).intervalIntegrable_of_Icc (by linarith))
        (fun t ht => hpt t (hsubIcc ht))
    have hup := hint_eps ε hε0 hε1
    have hεA : 2 * ε * A ≤ (A - volume.real K') / 2 := by
      have hle : ε ≤ (A - volume.real K') / (4 * A) := min_le_right _ _
      have := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * A by positivity)
      have hsimp : 2 * A * ((A - volume.real K') / (4 * A)) = (A - volume.real K') / 2 := by
        field_simp [hA_pos.ne']; ring
      linarith
    nlinarith
  refine ⟨hineq, ?_⟩
  intro heq_vol
  let g : ℝ → ℝ := fun t => lenK K' (z t) * ((A / 2) * (1 / lenK K (x t) + 1 / lenK K (x (1 - t)))) - A
  have hg_cont : ContinuousOn g (Ioo 0 1) := by
    have hx_c : ContinuousOn x (Ioo 0 1) := fun t ht => (hx_deriv t ht).continuousAt.continuousWithinAt
    have hz_c : ContinuousOn z (Ioo 0 1) := fun t ht => (hz_deriv t ht).continuousAt.continuousWithinAt
    have h1 : ContinuousOn (fun t => lenK K' (z t)) (Ioo 0 1) :=
      (continuousOn_lenK hK').comp hz_c (fun t ht => by rw [hmin']; exact hz_mem t ht)
    have h2 : ContinuousOn (fun t => lenK K (x t)) (Ioo 0 1) :=
      (continuousOn_lenK hK).comp hx_c (fun t ht => hx_mem t ht)
    have h3 : ContinuousOn (fun t => lenK K (x (1 - t))) (Ioo 0 1) :=
      (continuousOn_lenK hK).comp (hx_c.comp (continuous_const.sub continuous_id).continuousOn
        (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)) (fun t ht => hx_mem (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    exact (h1.mul (continuousOn_const.mul ((continuousOn_const.div h2 fun t ht => (lenK_pos_on_Ioo hK (hx_mem t ht)).ne').add
      (continuousOn_const.div h3 fun t ht => (lenK_pos_on_Ioo hK (hx_mem (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)).ne')))).sub continuousOn_const
  have hg_zero : ∀ t ∈ Ioo (0 : ℝ) 1, g t = 0 := by
    refine eq_zero_of_integral_le_mul_eps hg_cont (fun t ht => by dsimp [g]; linarith [hpt t ht])
      (by positivity : 0 ≤ 2 * A) fun ε hε0 hε1 => ?_
    have hsubIcc : Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1int : IntervalIntegrable (fun t => lenK K' (z t) * ((A / 2) * (1 / lenK K (x t) + 1 / lenK K (x (1 - t))))) volume ε (1 - ε) := by
      have : ContinuousOn (fun t => g t + A) (Ioo 0 1) := hg_cont.add continuousOn_const
      have hEq : (fun t => lenK K' (z t) * ((A / 2) * (1 / lenK K (x t) + 1 / lenK K (x (1 - t))))) = fun t => g t + A := by
        ext t; dsimp [g]; ring
      rw [hEq]; exact (this.mono hsubIcc).intervalIntegrable_of_Icc (by linarith)
    rw [show ∫ t in ε..(1 - ε), g t =
      (∫ t in ε..(1 - ε), lenK K' (z t) * ((A / 2) * (1 / lenK K (x t) + 1 / lenK K (x (1 - t))))) -
        ∫ _ in ε..(1 - ε), A from intervalIntegral.integral_sub h1int intervalIntegrable_const]
    have hconst : ∫ _ in ε..(1 - ε), A = A * (1 - 2 * ε) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst]
    have hup := hint_eps ε hε0 hε1
    linarith
  -- Extract pointwise equalities from g t = 0
  have hlen_sym : ∀ t ∈ Ioo (0 : ℝ) 1, lenK K (x t) = lenK K (x (1 - t)) := by
    intro t ht
    have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    set u := lenK K (x t)
    set v := lenK K (x (1 - t))
    have hu : 0 < u := lenK_pos_on_Ioo hK (hx_mem t ht)
    have hv : 0 < v := lenK_pos_on_Ioo hK (hx_mem (1 - t) ht')
    have hgt0 : lenK K' (z t) * ((A / 2) * (1 / u + 1 / v)) = A := by
      have := hg_zero t ht; dsimp [g] at this; linarith
    have h1 := hlen_ge t ht
    have h2 : ((u + v) / 2) * ((A / 2) * (1 / u + 1 / v)) ≤ A := by
      have := mul_le_mul_of_nonneg_right h1 (hz_deriv_pos t ht).le; linarith
    have hid : ((u + v) / 2) * ((A / 2) * (1 / u + 1 / v)) - A = A * (u - v) ^ 2 / (4 * u * v) := by
      field_simp [hu.ne', hv.ne']; ring
    have hsq0 : (u - v) ^ 2 ≤ 0 := by
      have hfrac : A * (u - v) ^ 2 / (4 * u * v) ≤ 0 := by linarith
      have hmul := (div_nonpos_iff.mp hfrac)
      rcases hmul with ⟨_, hden⟩ | ⟨hnum, _⟩
      · have : 0 < 4 * u * v := by positivity
        linarith
      · have : 0 < A := hA_pos; nlinarith
    nlinarith [sq_nonneg (u - v)]
  have hlen_eq_z : ∀ t ∈ Ioo (0 : ℝ) 1, lenK K' (z t) = lenK K (x t) := by
    intro t ht
    have hsym := hlen_sym t ht
    have hgt0 : lenK K' (z t) * ((A / 2) * (1 / lenK K (x t) + 1 / lenK K (x (1 - t)))) = A := by
      have := hg_zero t ht; change _ - A = 0 at this; linarith
    rw [← hsym] at hgt0
    have hu : 0 < lenK K (x t) := lenK_pos_on_Ioo hK (hx_mem t ht)
    have hcoeff : (A / 2) * (1 / lenK K (x t) + 1 / lenK K (x t)) = A / lenK K (x t) := by ring
    rw [hcoeff] at hgt0
    have hmul : lenK K' (z t) * A = lenK K (x t) * A := by
      have := congrArg (· * lenK K (x t)) hgt0
      rw [mul_assoc, div_mul_cancel₀ _ hu.ne'] at this
      linarith
    exact mul_right_cancel₀ hA_pos.ne' hmul
  -- Show x t + x (1 - t) is constant = 2 * cx
  have hsum_const : ∀ t ∈ Ioo (0 : ℝ) 1, x t + x (1 - t) = 2 * cx := by
    have hderiv0 : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => x s + x (1 - s)) 0 t := by
      intro t ht
      have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h1 := hx_deriv t ht
      have h2 : HasDerivAt (fun s => x (1 - s)) (-(A / lenK K (x (1 - t)))) t := by
        have hc := (hx_deriv (1 - t) ht').comp t ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
        simpa [Function.comp_def] using hc
      have h3 : HasDerivAt (fun s => x s + x (1 - s))
          (A / lenK K (x t) + -(A / lenK K (x (1 - t)))) t := h1.add h2
      convert h3 using 1
      rw [← hlen_sym t ht]; ring
    obtain ⟨c0, hc0⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hderiv0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hderiv0 t ht).deriv)
    have hc0_eq : c0 = 2 * cx := by
      have htend : Tendsto (fun ε => x ε + x (1 - ε)) (𝓝[>] 0) (𝓝 (xMin K + xMax K)) := hx_a.add hx_b
      have hconst_tend : Tendsto (fun ε => x ε + x (1 - ε)) (𝓝[>] 0) (𝓝 c0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
        exact (hc0 ε hε).symm
      have heq := tendsto_nhds_unique hconst_tend htend
      dsimp [cx]; linarith
    intro t ht; rw [hc0 t ht, hc0_eq]
  -- Now transfer to any u ∈ Ioo (-xMax K') (xMax K')
  intro u hu
  have hcu : cx + u ∈ Ioo (xMin K) (xMax K) := ⟨by dsimp [cx]; linarith [hu.1, ha'], by dsimp [cx]; linarith [hu.2, ha']⟩
  have hcm : cx - u ∈ Ioo (xMin K) (xMax K) := ⟨by dsimp [cx]; linarith [hu.2, ha'], by dsimp [cx]; linarith [hu.1, ha']⟩
  obtain ⟨t, ht, hxt⟩ := hx_surj (cx + u) hcu
  have hx1t : x (1 - t) = cx - u := by linarith [hsum_const t ht, hxt]
  have hzt : z t = u := by dsimp [z]; linarith
  have hlen_u : lenK K (cx + u) = lenK K' u := by
    have := hlen_eq_z t ht; rw [hxt, hzt] at this; exact this.symm
  have htop_u : topK K' u = (topK K (cx + u) - botK K (cx - u)) / 2 := by
    have h1 := htop_ge t ht
    have h2 := hbot_le t ht
    rw [hxt, hx1t, hzt] at h1 h2
    have hlen_sym_u : lenK K (cx + u) = lenK K (cx - u) := by
      have := hlen_sym t ht; rwa [hxt, hx1t] at this
    dsimp [lenK] at hlen_u hlen_sym_u
    linarith
  exact ⟨hcu, hcm, hlen_u, htop_u⟩

-- Equality rigidity for Brunn-Minkowski when topK K' is differentiable on Ioo (-a) a.
private lemma brunn_minkowski_eq_translate {K : Set (ℝ × ℝ)} (hK : GoodBody K)
    (heq_vol : volume.real K = volume.real (symmBody K))
    (hdiff : ∀ u ∈ Ioo (-xMax (symmBody K)) (xMax (symmBody K)),
      DifferentiableAt ℝ (topK (symmBody K)) u) :
    ∃ cx cy : ℝ, K = (fun p => p + (cx, cy)) '' symmBody K := by
  let K' := symmBody K
  let cx := (xMin K + xMax K) / 2
  have hK' : GoodBody K' := goodBody_symmBody hK
  have hsym' := symm_topK_botK hK' (fun _ hp => symmBody_neg hp)
  have hmin' : xMin K' = -xMax K' := hsym'.1
  have ha' : xMax K' = (xMax K - xMin K) / 2 := xMax_symmBody hK
  have hbm := (brunn_minkowski_symm hK).2 heq_vol
  let r : ℝ → ℝ := fun u => topK K (cx + u) - topK K' u
  have hbot_r : ∀ u ∈ Ioo (-xMax K') (xMax K'), botK K (cx + u) = botK K' u + r u := by
    intro u hu
    have hlen := (hbm u hu).2.2.1
    dsimp [lenK, r] at hlen ⊢; linarith
  have hr_even : ∀ u ∈ Ioo (-xMax K') (xMax K'), r (-u) = r u := by
    intro u hu
    have hmu : -u ∈ Ioo (-xMax K') (xMax K') := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have htop_eq := (hbm u hu).2.2.2
    have hbot_m := hbot_r (-u) hmu
    rw [show cx + -u = cx - u by ring, hsym'.2.2.1 u] at hbot_m
    dsimp [r] at hbot_m ⊢
    linarith
  have hr_lip : ∀ u ∈ Ioo (-xMax K') (xMax K'), ∀ s ∈ Ioo (-xMax K') (xMax K'),
      r u - r s ≤ 2 * topK K' ((u + s) / 2) - topK K' u - topK K' s := by
    intro u hu s hs
    have hms : -s ∈ Ioo (-xMax K') (xMax K') := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hcu := (hbm u hu).1
    have hcs := (hbm s hs).2.1
    have hp := mem_sliceY_topK hK (Ioo_subset_Icc_self hcu)
    have hq := mem_sliceY_botK hK (Ioo_subset_Icc_self hcs)
    have hmem : ((u + s) / 2, (topK K (cx + u) - botK K (cx - s)) / 2) ∈ K' :=
      ⟨_, hp, _, hq, by ext <;> dsimp <;> ring⟩
    have hle := le_topK hK' hmem
    have hbot_ms := hbot_r (-s) hms
    rw [show cx + -s = cx - s by ring, hsym'.2.2.1 s, hr_even s hs] at hbot_ms
    dsimp [r] at hbot_ms ⊢
    linarith
  have hr_deriv0 : ∀ u ∈ Ioo (-xMax K') (xMax K'), HasDerivAt r 0 u := by
    intro u hu
    have hdu := (hdiff u hu).hasDerivAt
    set d := deriv (topK K') u
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ᶠ δ in 𝓝[≠] (0 : ℝ),
        ‖δ⁻¹ * (r (u + δ) - r u)‖ ≤
          ‖(2 * topK K' (u + δ / 2) - topK K' u - topK K' (u + δ)) / δ‖ := by
      have hopen : Ioo (-xMax K') (xMax K') ∈ 𝓝 u := isOpen_Ioo.mem_nhds hu
      have hev1 : ∀ᶠ δ in 𝓝 (0 : ℝ), u + δ ∈ Ioo (-xMax K') (xMax K') :=
        (continuous_const.add continuous_id).continuousAt.tendsto (by simpa using hopen)
      filter_upwards [nhdsWithin_le_nhds hev1, self_mem_nhdsWithin] with δ hδ hδ0
      have h1 := hr_lip (u + δ) hδ u hu
      have h2 := hr_lip u hu (u + δ) hδ
      have hmid : (u + δ + u) / 2 = u + δ / 2 := by ring
      have hmid2 : (u + (u + δ)) / 2 = u + δ / 2 := by ring
      rw [hmid] at h1; rw [hmid2] at h2
      have habs : |r (u + δ) - r u| ≤ 2 * topK K' (u + δ / 2) - topK K' u - topK K' (u + δ) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv, abs_div, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg δ))
      exact le_trans habs (le_abs_self _)
    have htend0 : Tendsto (fun δ : ℝ => (2 * topK K' (u + δ / 2) - topK K' u - topK K' (u + δ)) / δ)
        (𝓝[≠] 0) (𝓝 0) := by
      have hslope1 : Tendsto (fun δ : ℝ => δ⁻¹ * (topK K' (u + δ) - topK K' u)) (𝓝[≠] 0) (𝓝 d) := by
        simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hdu
      have hhalf : Tendsto (fun δ : ℝ => δ / 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h0 : Tendsto (fun δ : ℝ => δ / 2) (𝓝 (0 : ℝ)) (𝓝 (0 / 2)) :=
            (continuous_id.div_const (2 : ℝ)).continuousAt.tendsto
          rw [zero_div] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with δ hδ; exact div_ne_zero hδ (by norm_num)
      have hslope2 : Tendsto (fun δ : ℝ => (δ / 2)⁻¹ * (topK K' (u + δ / 2) - topK K' u)) (𝓝[≠] 0) (𝓝 d) :=
        hslope1.comp hhalf
      have hsub := hslope2.sub hslope1
      rw [sub_self] at hsub
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      field_simp [hδ]; ring
    have htend0' : Tendsto (fun δ : ℝ => ‖(2 * topK K' (u + δ / 2) - topK K' u - topK K' (u + δ)) / δ‖)
        (𝓝[≠] 0) (𝓝 0) := by simpa using htend0.norm
    exact squeeze_zero_norm' (by simpa [smul_eq_mul] using hbound) htend0'
  obtain ⟨cy, hcy⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu => (hr_deriv0 u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hr_deriv0 u hu).deriv)
  have htop_cy : ∀ u ∈ Ioo (-xMax K') (xMax K'), topK K (cx + u) = topK K' u + cy := by
    intro u hu; have := hcy u hu; dsimp [r] at this; linarith
  have hbot_cy : ∀ u ∈ Ioo (-xMax K') (xMax K'), botK K (cx + u) = botK K' u + cy := by
    intro u hu; rw [hbot_r u hu, hcy u hu]
  have h0K' : (0 : ℝ × ℝ) ∈ K' := by
    obtain ⟨r0, hr0, hbox⟩ := hK'.2.2
    exact hbox ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
  have hc_mem : (cx, cy) ∈ K := by
    have h0 : (0 : ℝ) ∈ Ioo (-xMax K') (xMax K') := ⟨by linarith [zero_lt_xMax hK'], zero_lt_xMax hK'⟩
    have hb0 : botK K' 0 ≤ 0 := botK_le hK' h0K'
    have ht0 : 0 ≤ topK K' 0 := le_topK hK' h0K'
    have hcx_mem : cx ∈ Icc (xMin K) (xMax K) := Ioo_subset_Icc_self (by simpa using (hbm 0 h0).1)
    have hmem : cy ∈ sliceY K cx := by
      rw [sliceY_eq_Icc hK hcx_mem]
      have h1 := hbot_cy 0 h0; have h2 := htop_cy 0 h0
      simp only [add_zero] at h1 h2
      exact ⟨by linarith, by linarith⟩
    exact hmem
  refine ⟨cx, cy, Subset.antisymm ?_ ?_⟩
  · intro p hp
    have hp1 : p.1 ∈ Icc (xMin K) (xMax K) := (projX_eq_Icc hK) ▸ ⟨p, hp, rfl⟩
    let T : Set (ℝ × ℝ) := (fun q => q + (cx, cy)) '' K'
    have hT_closed : IsClosed T := (hK'.1.image (continuous_id.add continuous_const)).isClosed
    have hseq : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 2)) • p + (1 / ((n : ℝ) + 2)) • (cx, cy) ∈ T := by
      intro n
      let t : ℝ := 1 / ((n : ℝ) + 2)
      have ht0 : 0 < t := by positivity
      have ht1 : t < 1 := by dsimp [t]; rw [div_lt_one (by positivity)]; linarith
      let q := (1 - t) • p + t • (cx, cy)
      have hqK : q ∈ K := hK.2.1 hp hc_mem (by linarith) ht0.le (by ring)
      let u := q.1 - cx
      have hu : u ∈ Ioo (-xMax K') (xMax K') := by
        have hq1 : u = (1 - t) * (p.1 - cx) := by dsimp [u, q]; ring
        have hpcx1 : -xMax K' ≤ p.1 - cx := by dsimp [cx]; linarith [hp1.1, ha']
        have hpcx2 : p.1 - cx ≤ xMax K' := by dsimp [cx]; linarith [hp1.2, ha']
        rw [hq1]
        have hxpos := zero_lt_xMax hK'
        exact ⟨by nlinarith, by nlinarith⟩
      have hq2_bot : botK K' u ≤ q.2 - cy := by
        have h : botK K q.1 ≤ q.2 := botK_le hK hqK
        have h1 := hbot_cy u hu
        rw [show cx + u = q.1 by dsimp [u]; ring] at h1
        linarith
      have hq2_top : q.2 - cy ≤ topK K' u := by
        have h : q.2 ≤ topK K q.1 := le_topK hK hqK
        have h1 := htop_cy u hu
        rw [show cx + u = q.1 by dsimp [u]; ring] at h1
        linarith
      have hmemK' : (u, q.2 - cy) ∈ K' := by
        have hslice : q.2 - cy ∈ sliceY K' u := by
          rw [sliceY_eq_Icc hK' (by rw [hmin']; exact Ioo_subset_Icc_self hu)]
          exact ⟨hq2_bot, hq2_top⟩
        exact hslice
      exact ⟨(u, q.2 - cy), hmemK', by ext <;> dsimp [u, q, t] <;> ring⟩
    have htend : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • p + (1 / ((n : ℝ) + 2)) • (cx, cy))
        atTop (𝓝 p) := by
      have ht0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
          dsimp; push_cast; ring_nf
      have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • p + (1 / ((n : ℝ) + 2)) • (cx, cy))
          atTop (𝓝 ((1 - (0 : ℝ)) • p + (0 : ℝ) • (cx, cy))) :=
        ((tendsto_const_nhds.sub ht0).smul_const p).add (ht0.smul_const (cx, cy))
      simpa using h1
    exact hT_closed.mem_of_tendsto htend (Eventually.of_forall hseq)
  · rintro _ ⟨q, hq, rfl⟩
    have hq1 : q.1 ∈ Icc (-xMax K') (xMax K') := by
      rw [← hmin', ← projX_eq_Icc hK']; exact ⟨q, hq, rfl⟩
    have hseq : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 2)) • q + (cx, cy) ∈ K := by
      intro n
      let t : ℝ := 1 / ((n : ℝ) + 2)
      have ht0 : 0 < t := by positivity
      have ht1 : t < 1 := by dsimp [t]; rw [div_lt_one (by positivity)]; linarith
      let q' := (1 - t) • q
      have hq'K' : q' ∈ K' := by
        have := hK'.2.1 hq h0K' (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
        simpa [q'] using this
      have hu : q'.1 ∈ Ioo (-xMax K') (xMax K') := by
        have hxpos := zero_lt_xMax hK'
        dsimp [q']; exact ⟨by nlinarith [hq1.1], by nlinarith [hq1.2]⟩
      have hq'2 : q'.2 ∈ Icc (botK K' q'.1) (topK K' q'.1) :=
        ⟨botK_le hK' hq'K', le_topK hK' hq'K'⟩
      have hcx_mem : cx + q'.1 ∈ Icc (xMin K) (xMax K) := Ioo_subset_Icc_self (hbm q'.1 hu).1
      have hmem : (cx + q'.1, q'.2 + cy) ∈ K := by
        change q'.2 + cy ∈ sliceY K (cx + q'.1)
        rw [sliceY_eq_Icc hK hcx_mem, hbot_cy q'.1 hu, htop_cy q'.1 hu]
        exact ⟨by linarith [hq'2.1], by linarith [hq'2.2]⟩
      have heq : (cx + q'.1, q'.2 + cy) = q' + (cx, cy) := by ext <;> dsimp <;> ring
      rwa [heq] at hmem
    have htend : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • q + (cx, cy)) atTop (𝓝 (q + (cx, cy))) := by
      have ht0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
          dsimp; push_cast; ring_nf
      have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • q + (cx, cy))
          atTop (𝓝 ((1 - (0 : ℝ)) • q + (cx, cy))) :=
        ((tendsto_const_nhds.sub ht0).smul_const q).add tendsto_const_nhds
      simpa using h1
    exact hK.1.isClosed.mem_of_tendsto htend (Eventually.of_forall hseq)

-- Lemma 4.3: Steiner symmetrization and Meyer-Pajor inequality + equality case.
private def steiner (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | ∃ y1 y2 : ℝ, (p.1, y1) ∈ K ∧ (p.1, y2) ∈ K ∧ p.2 = (y1 - y2) / 2}

private lemma mem_steiner_iff {K : Set (ℝ × ℝ)} (hK : GoodBody K) {x y : ℝ} :
    (x, y) ∈ steiner K ↔ x ∈ Icc (xMin K) (xMax K) ∧ |y| ≤ lenK K x / 2 := by
  constructor
  · rintro ⟨y1, y2, h1, h2, hy⟩
    have hx : x ∈ Icc (xMin K) (xMax K) := (projX_eq_Icc hK) ▸ ⟨(x, y1), h1, rfl⟩
    have hb1 : botK K x ≤ y1 := botK_le hK h1
    have ht1 : y1 ≤ topK K x := le_topK hK h1
    have hb2 : botK K x ≤ y2 := botK_le hK h2
    have ht2 : y2 ≤ topK K x := le_topK hK h2
    refine ⟨hx, abs_le.mpr ⟨?_, ?_⟩⟩
    · dsimp [lenK]; linarith
    · dsimp [lenK]; linarith
  · rintro ⟨hx, hy⟩
    have hay := abs_le.mp hy
    let y1 := midK K x + y
    let y2 := midK K x - y
    have h1 : (x, y1) ∈ K := by
      have : y1 ∈ sliceY K x := by
        rw [sliceY_eq_Icc hK hx]; dsimp [y1, midK, lenK] at hay ⊢; exact ⟨by linarith, by linarith⟩
      exact this
    have h2 : (x, y2) ∈ K := by
      have : y2 ∈ sliceY K x := by
        rw [sliceY_eq_Icc hK hx]; dsimp [y2, midK, lenK] at hay ⊢; exact ⟨by linarith, by linarith⟩
      exact this
    exact ⟨y1, y2, h1, h2, by dsimp [y1, y2]; ring⟩

private lemma goodBody_steiner {K : Set (ℝ × ℝ)} (hK : GoodBody K) : GoodBody (steiner K) := by
  obtain ⟨hc, hv, r, hr, hbox⟩ := hK
  refine ⟨?_, ?_, r, hr, ?_⟩
  · let D : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {pq ∈ K ×ˢ K | pq.1.1 = pq.2.1}
    have hD_comp : IsCompact D :=
      (hc.prod hc).of_isClosed_subset
        ((hc.prod hc).isClosed.inter (isClosed_eq (continuous_fst.comp continuous_fst)
          (continuous_fst.comp continuous_snd)))
        (fun _ h => h.1)
    have himg : steiner K = (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => (pq.1.1, (pq.1.2 - pq.2.2) / 2)) '' D := by
      ext ⟨x, y⟩
      simp only [steiner, D, mem_ofPred, mem_image, mem_prod]
      constructor
      · rintro ⟨y1, y2, h1, h2, rfl⟩
        exact ⟨((x, y1), (x, y2)), ⟨⟨h1, h2⟩, rfl⟩, rfl⟩
      · rintro ⟨⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩, ⟨⟨h1, h2⟩, hxeq⟩, hpeq⟩
        dsimp at hxeq hpeq
        have hx1 : x1 = x := congrArg Prod.fst hpeq
        have hy : (y1 - y2) / 2 = y := congrArg Prod.snd hpeq
        subst hx1; rw [← hxeq] at h2
        exact ⟨y1, y2, h1, h2, hy.symm⟩
    rw [himg]
    exact hD_comp.image (by fun_prop)
  · rintro ⟨x1, y1⟩ ⟨a1, b1, ha1, hb1, rfl⟩ ⟨x2, y2⟩ ⟨a2, b2, ha2, hb2, rfl⟩ s t hs ht hst
    refine ⟨s * a1 + t * a2, s * b1 + t * b2, ?_, ?_, by dsimp; ring⟩
    · simpa using hv ha1 ha2 hs ht hst
    · simpa using hv hb1 hb2 hs ht hst
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨y, -y, hbox ⟨hx, hy⟩, hbox ⟨hx, ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩, by ring⟩

private lemma steiner_unconditional {K : Set (ℝ × ℝ)} (hK : GoodBody K)
    (hsym : ∀ p ∈ K, -p ∈ K) (x y : ℝ) :
    (x, y) ∈ steiner K ↔ (|x|, |y|) ∈ steiner K := by
  have hs := symm_topK_botK hK hsym
  rw [mem_steiner_iff hK, mem_steiner_iff hK, hs.1, abs_abs]
  have hlen_abs : lenK K |x| = lenK K x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, hs.2.2.2.1 x]
  rw [hlen_abs]
  have hx_iff : x ∈ Icc (-xMax K) (xMax K) ↔ |x| ∈ Icc (-xMax K) (xMax K) := by
    have hxp := zero_lt_xMax hK
    constructor
    · intro h; exact ⟨by linarith [abs_nonneg x], abs_le.mpr h⟩
    · intro h; exact abs_le.mp h.2
  rw [hx_iff]

private lemma xMax_steiner {K : Set (ℝ × ℝ)} (hK : GoodBody K) :
    xMax (steiner K) = xMax K ∧ xMin (steiner K) = xMin K := by
  have hS := goodBody_steiner hK
  have hproj : projX (steiner K) = Icc (xMin K) (xMax K) := by
    ext x; constructor
    · rintro ⟨⟨a, b⟩, hab, rfl⟩; exact ((mem_steiner_iff hK).mp hab).1
    · intro hx; refine ⟨(x, 0), (mem_steiner_iff hK).mpr ⟨hx, ?_⟩, rfl⟩
      rw [abs_zero]; exact div_nonneg (lenK_nonneg hK hx) (by norm_num)
  rw [projX_eq_Icc hS] at hproj
  have hle1 : xMin (steiner K) ≤ xMax (steiner K) := le_trans (xMin_neg_lt_zero hS).le (zero_lt_xMax hS).le
  have hle2 : xMin K ≤ xMax K := le_trans (xMin_neg_lt_zero hK).le (zero_lt_xMax hK).le
  have h1 : xMin (steiner K) = xMin K := by
    have ha : xMin (steiner K) ∈ Icc (xMin K) (xMax K) := hproj ▸ left_mem_Icc.mpr hle1
    have hb : xMin K ∈ Icc (xMin (steiner K)) (xMax (steiner K)) := hproj.symm ▸ left_mem_Icc.mpr hle2
    linarith [ha.1, hb.1]
  have h2 : xMax (steiner K) = xMax K := by
    have ha : xMax (steiner K) ∈ Icc (xMin K) (xMax K) := hproj ▸ right_mem_Icc.mpr hle1
    have hb : xMax K ∈ Icc (xMin (steiner K)) (xMax (steiner K)) := hproj.symm ▸ right_mem_Icc.mpr hle2
    linarith [ha.2, hb.2]
  exact ⟨h2, h1⟩

private lemma lenK_steiner {K : Set (ℝ × ℝ)} (hK : GoodBody K) {x : ℝ}
    (hx : x ∈ Icc (xMin K) (xMax K)) :
    topK (steiner K) x = lenK K x / 2 ∧
    botK (steiner K) x = -(lenK K x / 2) ∧
    lenK (steiner K) x = lenK K x := by
  have hS := goodBody_steiner hK
  have hnn : 0 ≤ lenK K x / 2 := div_nonneg (lenK_nonneg hK hx) (by norm_num)
  have hslice : sliceY (steiner K) x = Icc (-(lenK K x / 2)) (lenK K x / 2) := by
    ext y; simp only [sliceY, mem_ofPred, mem_steiner_iff hK, mem_Icc, abs_le]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  have htop : topK (steiner K) x = lenK K x / 2 := by
    dsimp [topK]; rw [hslice, csSup_Icc (by linarith)]
  have hbot : botK (steiner K) x = -(lenK K x / 2) := by
    dsimp [botK]; rw [hslice, csInf_Icc (by linarith)]
  exact ⟨htop, hbot, by change topK (steiner K) x - botK (steiner K) x = lenK K x; rw [htop, hbot]; ring⟩

private lemma volume_real_steiner {K : Set (ℝ × ℝ)} (hK : GoodBody K) :
    volume.real (steiner K) = volume.real K := by
  have hS := goodBody_steiner hK
  rw [volume_real_eq_integral_lenK hS, volume_real_eq_integral_lenK hK,
    (xMax_steiner hK).1, (xMax_steiner hK).2]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (le_trans (xMin_neg_lt_zero hK).le (zero_lt_xMax hK).le)] at hx
  exact (lenK_steiner hK hx).2.2

private lemma meyer_pajor_slice {K : Set (ℝ × ℝ)} (hK : GoodBody K) (hsym : ∀ p ∈ K, -p ∈ K)
    {u1 u2 t : ℝ} (h1 : (u1, t) ∈ polarBody K) (h2 : (u2, t) ∈ polarBody K) :
    ((u1 - u2) / 2, t) ∈ polarBody (steiner K) := by
  rintro ⟨x, y⟩ hxy
  obtain ⟨hx, hy⟩ := (mem_steiner_iff hK).mp hxy
  have h2neg : (-u2, -t) ∈ polarBody K := polarBody_neg hsym h2
  have ha1 := h1 (x, topK K x) (mem_sliceY_topK hK hx)
  have ha2 := h1 (x, botK K x) (mem_sliceY_botK hK hx)
  have hb1 := h2neg (x, botK K x) (mem_sliceY_botK hK hx)
  have hb2 := h2neg (x, topK K x) (mem_sliceY_topK hK hx)
  dsimp [dot2] at ha1 ha2 hb1 hb2 ⊢
  have hpos : ((u1 - u2) / 2) * x + t * (lenK K x / 2) ≤ 1 := by dsimp [lenK]; linarith
  have hneg : ((u1 - u2) / 2) * x + t * (-(lenK K x / 2)) ≤ 1 := by dsimp [lenK]; linarith
  have hay := abs_le.mp hy
  rcases le_total 0 t with ht | ht
  · nlinarith
  · nlinarith

private lemma meyer_pajor_ineq {K : Set (ℝ × ℝ)} (hK : GoodBody K) (hsym : ∀ p ∈ K, -p ∈ K) :
    volume.real (polarBody K) ≤ volume.real (polarBody (steiner K)) := by
  have hS := goodBody_steiner hK
  have hP := goodBody_swap (goodBody_polar hK)
  have hQ := goodBody_swap (goodBody_polar hS)
  rw [← volume_real_swapSet (polarBody K), ← volume_real_swapSet (polarBody (steiner K)),
    volume_real_eq_integral_lenK hP, volume_real_eq_integral_lenK hQ]
  have hproj_sub : projX (swapSet (polarBody K)) ⊆ projX (swapSet (polarBody (steiner K))) := by
    rintro t ⟨⟨t', u⟩, hmem, rfl⟩
    have hu : (u, t') ∈ polarBody K := mem_swapSet.mp hmem
    have h0 : (0, t') ∈ polarBody (steiner K) := by
      have := meyer_pajor_slice hK hsym hu hu; simpa using this
    exact ⟨(t', 0), mem_swapSet.mpr h0, rfl⟩
  rw [projX_eq_Icc hP, projX_eq_Icc hQ] at hproj_sub
  have hleP : xMin (swapSet (polarBody K)) ≤ xMax (swapSet (polarBody K)) :=
    le_trans (xMin_neg_lt_zero hP).le (zero_lt_xMax hP).le
  have hleQ : xMin (swapSet (polarBody (steiner K))) ≤ xMax (swapSet (polarBody (steiner K))) :=
    le_trans (xMin_neg_lt_zero hQ).le (zero_lt_xMax hQ).le
  have hmin_ge : xMin (swapSet (polarBody (steiner K))) ≤ xMin (swapSet (polarBody K)) :=
    (hproj_sub (left_mem_Icc.mpr hleP)).1
  have hmax_le : xMax (swapSet (polarBody K)) ≤ xMax (swapSet (polarBody (steiner K))) :=
    (hproj_sub (right_mem_Icc.mpr hleP)).2
  have hlen_le : ∀ t ∈ Icc (xMin (swapSet (polarBody K))) (xMax (swapSet (polarBody K))),
      lenK (swapSet (polarBody K)) t ≤ lenK (swapSet (polarBody (steiner K))) t := by
    intro t ht
    set u1 := topK (swapSet (polarBody K)) t
    set u2 := botK (swapSet (polarBody K)) t
    have hu1 : (u1, t) ∈ polarBody K := mem_swapSet.mp (mem_sliceY_topK hP ht)
    have hu2 : (u2, t) ∈ polarBody K := mem_swapSet.mp (mem_sliceY_botK hP ht)
    have hp1 : (t, (u1 - u2) / 2) ∈ swapSet (polarBody (steiner K)) :=
      mem_swapSet.mpr (meyer_pajor_slice hK hsym hu1 hu2)
    have hp2 : (t, (u2 - u1) / 2) ∈ swapSet (polarBody (steiner K)) :=
      mem_swapSet.mpr (meyer_pajor_slice hK hsym hu2 hu1)
    have htop := le_topK hQ hp1
    have hbot := botK_le hQ hp2
    dsimp [lenK]; linarith
  have hintQ := lenK_intervalIntegrable hQ
  have hQ1 := hintQ.mono_set (by rw [uIcc_of_le hmin_ge, uIcc_of_le hleQ]; intro u hu; exact ⟨hu.1, le_trans hu.2 (le_trans hleP hmax_le)⟩)
  have hQ2 := hintQ.mono_set (by rw [uIcc_of_le hleP, uIcc_of_le hleQ]; intro u hu; exact ⟨le_trans hmin_ge hu.1, le_trans hu.2 hmax_le⟩)
  have hQ3 := hintQ.mono_set (by rw [uIcc_of_le hmax_le, uIcc_of_le hleQ]; intro u hu; exact ⟨le_trans (le_trans hmin_ge hleP) hu.1, hu.2⟩)
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals hQ1 hQ2
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hQ1.trans hQ2) hQ3
  have hnn1 : 0 ≤ ∫ t in xMin (swapSet (polarBody (steiner K)))..xMin (swapSet (polarBody K)),
      lenK (swapSet (polarBody (steiner K))) t :=
    intervalIntegral.integral_nonneg hmin_ge fun t ht =>
      lenK_nonneg hQ ⟨ht.1, le_trans ht.2 (le_trans hleP hmax_le)⟩
  have hnn3 : 0 ≤ ∫ t in xMax (swapSet (polarBody K))..xMax (swapSet (polarBody (steiner K))),
      lenK (swapSet (polarBody (steiner K))) t :=
    intervalIntegral.integral_nonneg hmax_le fun t ht =>
      lenK_nonneg hQ ⟨le_trans (le_trans hmin_ge hleP) ht.1, ht.2⟩
  have hmid : ∫ t in xMin (swapSet (polarBody K))..xMax (swapSet (polarBody K)),
      lenK (swapSet (polarBody K)) t ≤
      ∫ t in xMin (swapSet (polarBody K))..xMax (swapSet (polarBody K)),
      lenK (swapSet (polarBody (steiner K))) t :=
    intervalIntegral.integral_mono_on hleP (lenK_intervalIntegrable hP) hQ2 hlen_le
  linarith

private lemma santalo_unconditional_finish {S : Set (ℝ × ℝ)} (hS : GoodBody S)
    (hunc : ∀ x y : ℝ, (x, y) ∈ S ↔ (|x|, |y|) ∈ S)
    {A B c : ℝ} {x u : ℝ → ℝ}
    (ha_pos : 0 < xMax S) (hA_pos : 0 < A) (hB_pos : 0 < B)
    (hminS : xMin S = -xMax S)
    (hx_surj : ∀ s ∈ Ioo 0 (xMax S), ∃ t ∈ Ioo (0 : ℝ) 1, x t = s)
    (hu_mem : ∀ t ∈ Ioo (0 : ℝ) 1, u t ∈ Ioo 0 (xMax (polarBody S)))
    (hφ_pos : ∀ s ∈ Ioo 0 (xMax S), 0 < topK S s)
    (hψ_pos : ∀ s ∈ Ioo 0 (xMax (polarBody S)), 0 < topK (polarBody S) s)
    (hamgm_eq : ∀ t ∈ Ioo (0 : ℝ) 1, (A / topK S (x t)) * u t = x t * (B / topK (polarBody S) (u t)))
    (hpol_eq : ∀ t ∈ Ioo (0 : ℝ) 1, topK S (x t) * topK (polarBody S) (u t) = 1 - x t * u t)
    (huc : ∀ t ∈ Ioo (0 : ℝ) 1, u t = c * x t)
    (hca2 : c * xMax S ^ 2 = 1) :
    ∃ b > 0, ∀ s ∈ Ioo (-xMax S) (xMax S), lenK S s = 2 * b * Real.sqrt (1 - (s / xMax S) ^ 2) := by
  set a := xMax S
  have htop_even : ∀ s : ℝ, topK S (-s) = topK S s ∧ lenK S s = 2 * topK S s := by
    intro s
    have hslice_neg : sliceY S (-s) = sliceY S s := by
      ext y; simp only [sliceY, mem_ofPred]; rw [hunc (-s) y, hunc s y, abs_neg]
    have htop_neg : topK S (-s) = topK S s := by dsimp [topK]; rw [hslice_neg]
    have hbot : botK S s = -topK S s := by
      have hsymS : ∀ p ∈ S, -p ∈ S := fun ⟨px, py⟩ hp => by
        have := (hunc px py).mp hp
        exact (hunc (-px) (-py)).mpr (by rwa [abs_neg, abs_neg])
      have h3 := (symm_topK_botK hS hsymS).2.1 s
      linarith
    exact ⟨htop_neg, by dsimp [lenK]; linarith⟩
  let b : ℝ := Real.sqrt (A / (B * a ^ 2))
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  refine ⟨b, hb_pos, ?_⟩
  have hpos_branch : ∀ s ∈ Ioo 0 a, topK S s = b * Real.sqrt (1 - (s / a) ^ 2) := by
    intro s hs
    obtain ⟨t, ht, hxt⟩ := hx_surj s hs
    have hφt := hφ_pos s hs
    have hψt := hψ_pos (u t) (hu_mem t ht)
    have h1 := hamgm_eq t ht
    have h2 := hpol_eq t ht
    rw [hxt, huc t ht, hxt] at h1 h2
    have hc_eq : c = 1 / a ^ 2 := by
      have := hca2; field_simp [ha_pos.ne'] at this ⊢; linarith
    rw [hc_eq] at h1 h2
    have hψ_expr : topK (polarBody S) (1 / a ^ 2 * s) = (B * a ^ 2 / A) * topK S s := by
      have hs0 : s ≠ 0 := hs.1.ne'
      have hu_eq : u t = 1 / a ^ 2 * s := by rw [huc t ht, hxt, hc_eq]
      set ψ := topK (polarBody S) (1 / a ^ 2 * s)
      have hψt' : 0 < ψ := by dsimp [ψ]; rwa [← hu_eq]
      have h1' : (A / topK S s) * (1 / a ^ 2) = B / ψ := by
        exact mul_right_cancel₀ hs0 (show (A / topK S s) * (1 / a ^ 2) * s = (B / ψ) * s by linarith)
      field_simp [hφt.ne', hψt'.ne', hA_pos.ne', ha_pos.ne'] at h1' ⊢
      linarith
    rw [hψ_expr] at h2
    have hφ_sq : topK S s ^ 2 = (A / (B * a ^ 2)) * (1 - (s / a) ^ 2) := by
      have h2' : (B * a ^ 2 / A) * topK S s ^ 2 = 1 - (s / a) ^ 2 := by
        have hring : s * (1 / a ^ 2 * s) = (s / a) ^ 2 := by ring
        rw [hring] at h2
        linarith
      field_simp [hA_pos.ne', hB_pos.ne', ha_pos.ne'] at h2' ⊢
      linarith
    have hrt := congrArg Real.sqrt hφ_sq
    rw [Real.sqrt_sq hφt.le, Real.sqrt_mul (by positivity)] at hrt
    exact hrt
  have h0_eq : topK S 0 = b := by
    have hcont0 : ContinuousAt (topK S) 0 :=
      (continuousOn_topK hS).continuousAt (isOpen_Ioo.mem_nhds (by rw [hminS]; exact ⟨by linarith, ha_pos⟩))
    have ht1 : Tendsto (topK S) (𝓝[>] 0) (𝓝 (topK S 0)) := hcont0.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun s => b * Real.sqrt (1 - (s / a) ^ 2)) (𝓝[>] 0) (𝓝 b) := by
      have hcont_rhs : Continuous (fun s : ℝ => b * Real.sqrt (1 - (s / a) ^ 2)) := by fun_prop
      have h0 := (hcont_rhs.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h0
    have ht1' : Tendsto (fun s => b * Real.sqrt (1 - (s / a) ^ 2)) (𝓝[>] 0) (𝓝 (topK S 0)) := by
      refine ht1.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ha_pos] with s hs
      exact hpos_branch s hs
    exact tendsto_nhds_unique ht1' ht2
  intro s hs
  rw [(htop_even s).2]
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · rw [← (htop_even s).1]
    have := hpos_branch (-s) ⟨neg_pos.mpr hneg, neg_lt.mpr hs.1⟩
    rw [this, neg_div, neg_sq]; ring
  · rw [h0_eq]; simp
  · rw [hpos_branch s ⟨hpos, hs.2⟩]; ring

private lemma santalo_amgm_pol_pointwise {A B xt ut φt ψt : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hxt : 0 < xt) (hut : 0 < ut) (hφt : 0 < φt) (hψt : 0 < ψt)
    (hpol : xt * ut + φt * ψt ≤ 1)
    (hgt0 : Real.sqrt (1 - Real.sqrt (xt * ut) ^ 2) *
      (((A / φt) * ut + xt * (B / ψt)) / (2 * Real.sqrt (xt * ut))) = Real.sqrt (A * B)) :
    (A / φt) * ut = xt * (B / ψt) ∧ φt * ψt = 1 - xt * ut := by
  have hXsq : Real.sqrt (xt * ut) ^ 2 = xt * ut := Real.sq_sqrt (mul_pos hxt hut).le
  have h1 : Real.sqrt (φt * ψt) ≤ Real.sqrt (1 - Real.sqrt (xt * ut) ^ 2) := by
    rw [hXsq]; exact Real.sqrt_le_sqrt (by linarith)
  set p1 := (A / φt) * ut
  set p2 := xt * (B / ψt)
  have hp1 : 0 < p1 := by positivity
  have hp2 : 0 < p2 := by positivity
  have hprod : p1 * p2 = A * B * (xt * ut) / (φt * ψt) := by
    dsimp [p1, p2]; field_simp [hφt.ne', hψt.ne']
  have hX'_pos : 0 < (p1 + p2) / (2 * Real.sqrt (xt * ut)) := by positivity
  have heq_mul : Real.sqrt (A * B / (φt * ψt)) * (2 * Real.sqrt (xt * ut)) = 2 * Real.sqrt (p1 * p2) := by
    rw [hprod]
    have hmul : A * B * (xt * ut) / (φt * ψt) = (A * B / (φt * ψt)) * (xt * ut) := by ring
    rw [hmul, Real.sqrt_mul (by positivity) (xt * ut)]; ring
  have hX'_ge : Real.sqrt (A * B / (φt * ψt)) ≤ (p1 + p2) / (2 * Real.sqrt (xt * ut)) := by
    rw [le_div_iff₀ (by positivity), heq_mul, Real.sqrt_mul hp1.le p2]
    have hsq : 0 ≤ (Real.sqrt p1 - Real.sqrt p2) ^ 2 := sq_nonneg _
    have hsum_sq : (Real.sqrt p1 - Real.sqrt p2) ^ 2 = p1 + p2 - 2 * (Real.sqrt p1 * Real.sqrt p2) := by
      rw [sub_sq, Real.sq_sqrt hp1.le, Real.sq_sqrt hp2.le]; ring
    linarith
  have hprod_eq : Real.sqrt (φt * ψt) * Real.sqrt (A * B / (φt * ψt)) = Real.sqrt (A * B) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hφt.ne', hψt.ne']
  have hX'_eq : (p1 + p2) / (2 * Real.sqrt (xt * ut)) = Real.sqrt (A * B / (φt * ψt)) := by
    apply le_antisymm _ hX'_ge
    have hpos1 : 0 < Real.sqrt (φt * ψt) := Real.sqrt_pos.mpr (mul_pos hφt hψt)
    have hmul_le : Real.sqrt (φt * ψt) * ((p1 + p2) / (2 * Real.sqrt (xt * ut))) ≤ Real.sqrt (A * B) :=
      le_trans (mul_le_mul_of_nonneg_right h1 hX'_pos.le) hgt0.le
    exact le_of_mul_le_mul_left (by rwa [hprod_eq]) hpos1
  have hamgm : p1 = p2 := by
    have hsum_eq : p1 + p2 = 2 * Real.sqrt (p1 * p2) := by
      have h2 := congrArg (· * (2 * Real.sqrt (xt * ut))) hX'_eq
      rw [div_mul_cancel₀ _ (by positivity), heq_mul] at h2
      exact h2
    have hsq0 : (Real.sqrt p1 - Real.sqrt p2) ^ 2 = 0 := by
      have hsum_sq : (Real.sqrt p1 - Real.sqrt p2) ^ 2 = p1 + p2 - 2 * Real.sqrt (p1 * p2) := by
        rw [sub_sq, Real.sq_sqrt hp1.le, Real.sq_sqrt hp2.le, Real.sqrt_mul hp1.le p2]; ring
      linarith
    have hrt : Real.sqrt p1 = Real.sqrt p2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have := congrArg (· ^ 2) hrt
    rwa [Real.sq_sqrt hp1.le, Real.sq_sqrt hp2.le] at this
  have hpol_eq : φt * ψt = 1 - xt * ut := by
    have hpos2 : 0 < Real.sqrt (A * B / (φt * ψt)) := Real.sqrt_pos.mpr (by positivity)
    have hrt_eq : Real.sqrt (1 - Real.sqrt (xt * ut) ^ 2) = Real.sqrt (φt * ψt) := by
      apply le_antisymm _ h1
      have hmul : Real.sqrt (1 - Real.sqrt (xt * ut) ^ 2) * Real.sqrt (A * B / (φt * ψt)) ≤ Real.sqrt (A * B) :=
        le_trans (mul_le_mul_of_nonneg_left hX'_ge (Real.sqrt_nonneg _)) hgt0.le
      exact le_of_mul_le_mul_right (by rwa [hprod_eq]) hpos2
    have hsq := congrArg (· ^ 2) hrt_eq
    have h1mX : 0 ≤ 1 - Real.sqrt (xt * ut) ^ 2 := by rw [hXsq]; have := mul_pos hφt hψt; linarith
    rw [Real.sq_sqrt h1mX, hXsq] at hsq
    rw [Real.sq_sqrt (mul_pos hφt hψt).le] at hsq
    exact hsq.symm
  exact ⟨hamgm, hpol_eq⟩

private lemma santalo_unconditional_eq_ca2 {a c : ℝ} {x u Xf Xf' : ℝ → ℝ}
    (ha_pos : 0 < a) (hc_pos : 0 < c)
    (hx_mem : ∀ t ∈ Ioo (0 : ℝ) 1, x t ∈ Ioo 0 a)
    (huc : ∀ t ∈ Ioo (0 : ℝ) 1, u t = c * x t)
    (hX_def : ∀ t : ℝ, Xf t = Real.sqrt (x t * u t))
    (hX_mem : ∀ t ∈ Ioo (0 : ℝ) 1, Xf t ∈ Ioo (0 : ℝ) 1)
    (hx_a : Tendsto (fun ε => x (1 - ε)) (𝓝[>] 0) (𝓝 a))
    (hint_eps : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∫ t in ε..(1 - ε), Real.sqrt (1 - Xf t ^ 2) * Xf' t =
        ∫ s in Xf ε..Xf (1 - ε), Real.sqrt (1 - s ^ 2))
    (hg_zero : ∀ t ∈ Ioo (0 : ℝ) 1, Real.sqrt (1 - Xf t ^ 2) * Xf' t = Real.pi / 4) :
    c * a ^ 2 = 1 := by
  have hX_le_ca : ∀ t ∈ Ioo (0 : ℝ) 1, Xf t ≤ Real.sqrt c * a := by
    intro t ht
    have h1 : x t * u t = c * x t ^ 2 := by rw [huc t ht]; ring
    rw [hX_def, h1, Real.sqrt_mul hc_pos.le, Real.sqrt_sq (hx_mem t ht).1.le]
    exact mul_le_mul_of_nonneg_left (hx_mem t ht).2.le (Real.sqrt_nonneg c)
  have hca_le1 : Real.sqrt c * a ≤ 1 := by
    have htend : Tendsto (fun ε => Xf (1 - ε)) (𝓝[>] 0) (𝓝 (Real.sqrt c * a)) := by
      have h1 : Tendsto (fun ε => Real.sqrt c * x (1 - ε)) (𝓝[>] 0) (𝓝 (Real.sqrt c * a)) :=
        tendsto_const_nhds.mul hx_a
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
      have h1ε : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
      rw [hX_def, huc (1 - ε) h1ε, show x (1 - ε) * (c * x (1 - ε)) = c * x (1 - ε) ^ 2 by ring,
        Real.sqrt_mul hc_pos.le, Real.sqrt_sq (hx_mem (1 - ε) h1ε).1.le]
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    exact (hX_mem (1 - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩).2.le
  have hca_ge1 : 1 ≤ Real.sqrt c * a := by
    by_contra hlt; push Not at hlt
    set L := Real.sqrt c * a
    have hL_pos : 0 < L := mul_pos (Real.sqrt_pos.mpr hc_pos) ha_pos
    have hcont : Continuous (fun s : ℝ => Real.sqrt (1 - s ^ 2)) := by fun_prop
    have htail_pos : 0 < ∫ s in L..1, Real.sqrt (1 - s ^ 2) := by
      let m := (L + 1) / 2
      have h1 : 0 < Real.sqrt (1 - m ^ 2) * (m - L) :=
        mul_pos (Real.sqrt_pos.mpr (by dsimp [m]; nlinarith)) (by dsimp [m]; linarith)
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) L m) (hcont.intervalIntegrable (μ := volume) m 1)
      have hnn2 : 0 ≤ ∫ s in m..1, Real.sqrt (1 - s ^ 2) :=
        intervalIntegral.integral_nonneg (by dsimp [m]; linarith) fun _ _ => Real.sqrt_nonneg _
      have hlow : Real.sqrt (1 - m ^ 2) * (m - L) ≤ ∫ s in L..m, Real.sqrt (1 - s ^ 2) := by
        have hc : ∫ _ in L..m, Real.sqrt (1 - m ^ 2) = Real.sqrt (1 - m ^ 2) * (m - L) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [← hc]
        exact intervalIntegral.integral_mono_on (by dsimp [m]; linarith) intervalIntegrable_const
          (hcont.intervalIntegrable (μ := volume) L m) fun s hs => Real.sqrt_le_sqrt (by nlinarith [hs.1, hs.2])
      linarith
    let ε : ℝ := min (1 / 4) ((∫ s in L..1, Real.sqrt (1 - s ^ 2)) / Real.pi)
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos htail_pos Real.pi_pos)
    have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hsubIcc : Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have heq_int : ∫ s in Xf ε..Xf (1 - ε), Real.sqrt (1 - s ^ 2) = (1 - 2 * ε) * (Real.pi / 4) := by
      rw [← hint_eps ε hε0 hε1]
      have hcongr : ∫ t in ε..(1 - ε), Real.sqrt (1 - Xf t ^ 2) * Xf' t =
          ∫ _ in ε..(1 - ε), (Real.pi / 4) :=
        intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_le (by linarith)] at ht
          exact hg_zero t (hsubIcc ht)
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
    have hX1 := hX_mem ε ⟨hε0, by linarith⟩
    have hX2_le : Xf (1 - ε) ≤ L := hX_le_ca (1 - ε) ⟨by linarith, by linarith⟩
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (Xf ε)) (hcont.intervalIntegrable (μ := volume) (Xf ε) (Xf (1 - ε)))
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (Xf (1 - ε))) (hcont.intervalIntegrable (μ := volume) (Xf (1 - ε)) L)
    have hsp3 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 L) (hcont.intervalIntegrable (μ := volume) L 1)
    have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..Xf ε, Real.sqrt (1 - s ^ 2) :=
      intervalIntegral.integral_nonneg hX1.1.le fun _ _ => Real.sqrt_nonneg _
    have hnn2 : 0 ≤ ∫ s in Xf (1 - ε)..L, Real.sqrt (1 - s ^ 2) :=
      intervalIntegral.integral_nonneg hX2_le fun _ _ => Real.sqrt_nonneg _
    have hle_tail : ∫ s in L..1, Real.sqrt (1 - s ^ 2) ≤ ε * (Real.pi / 2) := by
      linarith [integral_sqrt_one_sub_sq_zero_one]
    have hε_le : ε ≤ (∫ s in L..1, Real.sqrt (1 - s ^ 2)) / Real.pi := min_le_right _ _
    have hbound : ε * (Real.pi / 2) ≤ (∫ s in L..1, Real.sqrt (1 - s ^ 2)) / 2 := by
      have := mul_le_mul_of_nonneg_right hε_le (show 0 ≤ Real.pi / 2 by positivity)
      have hsimp : ((∫ s in L..1, Real.sqrt (1 - s ^ 2)) / Real.pi) * (Real.pi / 2) =
          (∫ s in L..1, Real.sqrt (1 - s ^ 2)) / 2 := by
        field_simp [Real.pi_pos.ne']
      linarith
    linarith
  have hca_eq : Real.sqrt c * a = 1 := le_antisymm hca_le1 hca_ge1
  have := congrArg (· ^ 2) hca_eq
  rw [mul_pow, Real.sq_sqrt hc_pos.le, one_pow] at this
  exact this

-- Lemma 4.4: 1D quantile Blaschke-Santalo for unconditional GoodBody S, with equality case.
private lemma santalo_unconditional {S : Set (ℝ × ℝ)} (hS : GoodBody S)
    (hunc : ∀ x y : ℝ, (x, y) ∈ S ↔ (|x|, |y|) ∈ S) :
    volume.real S * volume.real (polarBody S) ≤ Real.pi ^ 2 ∧
    (volume.real S * volume.real (polarBody S) = Real.pi ^ 2 →
      ∃ b > 0, ∀ x ∈ Ioo (-xMax S) (xMax S),
        lenK S x = 2 * b * Real.sqrt (1 - (x / xMax S) ^ 2)) := by
  have hsymS : ∀ p ∈ S, -p ∈ S := fun ⟨x, y⟩ h => by
    change (-x, -y) ∈ S; rw [hunc, abs_neg, abs_neg]; exact (hunc x y).mp h
  have hSp : GoodBody (polarBody S) := goodBody_polar hS
  have huncP : ∀ u v : ℝ, (u, v) ∈ polarBody S ↔ (|u|, |v|) ∈ polarBody S := by
    intro u v
    constructor
    · intro huv ⟨x, y⟩ hxy
      let sx : ℝ := if 0 ≤ u then 1 else -1
      let sy : ℝ := if 0 ≤ v then 1 else -1
      have hsx : sx * u = |u| := by
        dsimp [sx]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · push Not at h; rw [abs_of_neg h]; ring
      have hsy : sy * v = |v| := by
        dsimp [sy]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · push Not at h; rw [abs_of_neg h]; ring
      have hmem : (sx * x, sy * y) ∈ S := by
        rw [hunc]; have hxabs : |sx * x| = |x| := by
          dsimp [sx]; split_ifs <;> simp
        have hyabs : |sy * y| = |y| := by
          dsimp [sy]; split_ifs <;> simp
        rw [hxabs, hyabs]; exact (hunc x y).mp hxy
      have hle := huv (sx * x, sy * y) hmem
      dsimp [dot2] at hle ⊢
      have heq : x * |u| + y * |v| = sx * x * u + sy * y * v := by
        rw [← hsx, ← hsy]; ring
      linarith
    · intro huv ⟨x, y⟩ hxy
      have hmem : (|x|, |y|) ∈ S := (hunc x y).mp hxy
      have hle := huv (|x|, |y|) hmem
      dsimp [dot2] at hle ⊢
      have h1 : x * u ≤ |x| * |u| := by rw [← abs_mul]; exact le_abs_self _
      have h2 : y * v ≤ |y| * |v| := by rw [← abs_mul]; exact le_abs_self _
      linarith
  have hsymP : ∀ p ∈ polarBody S, -p ∈ polarBody S := fun _ hp => polarBody_neg hsymS hp
  have hsS := symm_topK_botK hS hsymS
  have hsP := symm_topK_botK hSp hsymP
  -- For unconditional bodies, topK(-x) = topK(x) and botK(x) = -topK(x), so lenK(x) = 2 * topK(x).
  have htop_even : ∀ {T : Set (ℝ × ℝ)}, GoodBody T → (∀ x y, (x, y) ∈ T ↔ (|x|, |y|) ∈ T) →
      ∀ x, topK T (-x) = topK T x ∧ botK T x = -topK T x ∧ lenK T x = 2 * topK T x := by
    intro T hT hTunc x
    have hslice_eq : sliceY T (-x) = sliceY T x := by
      ext y; simp only [sliceY, mem_ofPred]; rw [hTunc (-x) y, abs_neg, ← hTunc x y]
    have hsymT : ∀ p ∈ T, -p ∈ T := fun ⟨a, b⟩ h => by
      change (-a, -b) ∈ T; rw [hTunc, abs_neg, abs_neg]; exact (hTunc a b).mp h
    have hsT := symm_topK_botK hT hsymT
    have ht : topK T (-x) = topK T x := by simp only [topK, hslice_eq]
    have hb : botK T x = -topK T x := by
      have := hsT.2.1 x; rw [ht] at this; linarith
    exact ⟨ht, hb, by dsimp [lenK]; linarith⟩
  set a := xMax S
  set ap := xMax (polarBody S)
  have ha_pos : 0 < a := zero_lt_xMax hS
  have hap_pos : 0 < ap := zero_lt_xMax hSp
  -- Volume = 4 * ∫_0^a topK
  have hvol_quarter : ∀ {T : Set (ℝ × ℝ)}, GoodBody T → (∀ x y, (x, y) ∈ T ↔ (|x|, |y|) ∈ T) →
      IntervalIntegrable (topK T) volume 0 (xMax T) ∧
      volume.real T = 4 * ∫ x in (0 : ℝ)..xMax T, topK T x := by
    intro T hT hTunc
    have hsymT : ∀ p ∈ T, -p ∈ T := fun ⟨x, y⟩ h => by
      change (-x, -y) ∈ T; rw [hTunc, abs_neg, abs_neg]; exact (hTunc x y).mp h
    have hsT := symm_topK_botK hT hsymT
    have hlen_int : IntervalIntegrable (lenK T) volume (-xMax T) (xMax T) := by
      simpa [hsT.1] using lenK_intervalIntegrable hT
    have htop_eq : ∀ x, topK T x = lenK T x / 2 := fun x => by
      have := (htop_even hT hTunc x).2.2; linarith
    have htop_int : IntervalIntegrable (topK T) volume 0 (xMax T) := by
      have h1 : IntervalIntegrable (lenK T) volume 0 (xMax T) :=
        hlen_int.mono_set (by rw [uIcc_of_le (zero_lt_xMax hT).le, uIcc_of_le (by linarith [zero_lt_xMax hT])]; intro u hu; exact ⟨by linarith [zero_lt_xMax hT, hu.1], hu.2⟩)
      have hfun : topK T = fun x => lenK T x / 2 := funext htop_eq
      rw [hfun]; exact h1.div_const 2
    refine ⟨htop_int, ?_⟩
    rw [volume_real_eq_integral_lenK hT, hsT.1]
    have h1 := hlen_int.mono_set (by rw [uIcc_of_le (by linarith [zero_lt_xMax hT] : -xMax T ≤ 0), uIcc_of_le (by linarith [zero_lt_xMax hT])]; intro u hu; exact ⟨hu.1, le_trans hu.2 (zero_lt_xMax hT).le⟩)
    have h2 := hlen_int.mono_set (by rw [uIcc_of_le (zero_lt_xMax hT).le, uIcc_of_le (by linarith [zero_lt_xMax hT])]; intro u hu; exact ⟨by linarith [zero_lt_xMax hT, hu.1], hu.2⟩)
    have hsp := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have heven : ∫ x in (-xMax T)..0, lenK T x = ∫ x in (0 : ℝ)..xMax T, lenK T x := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := xMax T) (f := lenK T)
      simpa [hsT.2.2.2.1] using h.symm
    have hmul2 : ∫ x in (0 : ℝ)..xMax T, lenK T x = 2 * ∫ x in (0 : ℝ)..xMax T, topK T x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => (htop_even hT hTunc x).2.2
    linarith
  obtain ⟨hφ_int, hvolS_eq⟩ := hvol_quarter hS hunc
  obtain ⟨hψ_int, hvolP_eq⟩ := hvol_quarter hSp huncP
  have hφ_cont : ContinuousOn (topK S) (Ioo 0 a) :=
    (continuousOn_topK hS).mono fun x hx => by rw [hsS.1]; exact ⟨by linarith [ha_pos, hx.1], hx.2⟩
  have hψ_cont : ContinuousOn (topK (polarBody S)) (Ioo 0 ap) :=
    (continuousOn_topK hSp).mono fun x hx => by rw [hsP.1]; exact ⟨by linarith [hap_pos, hx.1], hx.2⟩
  have hφ_pos : ∀ x ∈ Ioo 0 a, 0 < topK S x := fun x hx => by
    have h1 := lenK_pos_on_Ioo hS (by rw [hsS.1]; exact ⟨by linarith [ha_pos, hx.1], hx.2⟩)
    have h2 := (htop_even hS hunc x).2.2
    linarith
  have hψ_pos : ∀ x ∈ Ioo 0 ap, 0 < topK (polarBody S) x := fun x hx => by
    have h1 := lenK_pos_on_Ioo hSp (by rw [hsP.1]; exact ⟨by linarith [hap_pos, hx.1], hx.2⟩)
    have h2 := (htop_even hSp huncP x).2.2
    linarith
  obtain ⟨hA_pos, x, hx_mem, hx_deriv, hx_mono, hx_surj, hx_0, hx_a⟩ :=
    quantile_inv ha_pos hφ_cont hφ_pos hφ_int
  obtain ⟨hB_pos, u, hu_mem, hu_deriv, hu_mono, hu_surj, hu_0, hu_ap⟩ :=
    quantile_inv hap_pos hψ_cont hψ_pos hψ_int
  set A := ∫ s in (0 : ℝ)..a, topK S s
  set B := ∫ s in (0 : ℝ)..ap, topK (polarBody S) s
  -- Polar duality inequality at (x t, topK S (x t)) and (u t, topK (polarBody S) (u t))
  have hpolar_pt : ∀ t ∈ Ioo (0 : ℝ) 1,
      x t * u t + topK S (x t) * topK (polarBody S) (u t) ≤ 1 := by
    intro t ht
    have hxIcc : x t ∈ Icc (xMin S) (xMax S) := by
      rw [hsS.1]; exact ⟨by linarith [(hx_mem t ht).1, ha_pos], (hx_mem t ht).2.le⟩
    have huIcc : u t ∈ Icc (xMin (polarBody S)) (xMax (polarBody S)) := by
      rw [hsP.1]; exact ⟨by linarith [(hu_mem t ht).1, hap_pos], (hu_mem t ht).2.le⟩
    have hp := mem_sliceY_topK hS hxIcc
    have hq := mem_sliceY_topK hSp huIcc
    exact hq _ hp
  let Xf : ℝ → ℝ := fun t => Real.sqrt (x t * u t)
  have hX_mem : ∀ t ∈ Ioo (0 : ℝ) 1, Xf t ∈ Ioo (0 : ℝ) 1 := by
    intro t ht
    have hxt : 0 < x t := (hx_mem t ht).1
    have hut : 0 < u t := (hu_mem t ht).1
    have hφt : 0 < topK S (x t) := hφ_pos (x t) (hx_mem t ht)
    have hψt : 0 < topK (polarBody S) (u t) := hψ_pos (u t) (hu_mem t ht)
    have hpol := hpolar_pt t ht
    have hprod_lt1 : x t * u t < 1 := by nlinarith [mul_pos hφt hψt]
    refine ⟨Real.sqrt_pos.mpr (mul_pos hxt hut), ?_⟩
    rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hprod_lt1
  let Xf' : ℝ → ℝ := fun t =>
    ((A / topK S (x t)) * u t + x t * (B / topK (polarBody S) (u t))) / (2 * Real.sqrt (x t * u t))
  have hX_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Xf (Xf' t) t := by
    intro t ht
    have hprod : HasDerivAt (fun s => x s * u s) ((A / topK S (x t)) * u t + x t * (B / topK (polarBody S) (u t))) t :=
      (hx_deriv t ht).mul (hu_deriv t ht)
    have hpos : x t * u t ≠ 0 := (mul_pos (hx_mem t ht).1 (hu_mem t ht).1).ne'
    exact hprod.sqrt hpos
  have hX'_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < Xf' t := by
    intro t ht
    have hxt := (hx_mem t ht).1
    have hut := (hu_mem t ht).1
    have hφt := hφ_pos (x t) (hx_mem t ht)
    have hψt := hψ_pos (u t) (hu_mem t ht)
    dsimp [Xf']; positivity
  -- Key pointwise inequality: √(A * B) ≤ √(1 - Xf(t)^2) * Xf'(t)
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
      Real.sqrt (A * B) ≤ Real.sqrt (1 - Xf t ^ 2) * Xf' t := by
    intro t ht
    have hxt := (hx_mem t ht).1
    have hut := (hu_mem t ht).1
    have hφt := hφ_pos (x t) (hx_mem t ht)
    have hψt := hψ_pos (u t) (hu_mem t ht)
    have hpol := hpolar_pt t ht
    have hXsq : Xf t ^ 2 = x t * u t := Real.sq_sqrt (mul_pos hxt hut).le
    have h1 : Real.sqrt (topK S (x t) * topK (polarBody S) (u t)) ≤ Real.sqrt (1 - Xf t ^ 2) := by
      rw [hXsq]; exact Real.sqrt_le_sqrt (by linarith)
    have hamgm : 2 * Real.sqrt (A * B * (x t * u t) / (topK S (x t) * topK (polarBody S) (u t))) ≤
        (A / topK S (x t)) * u t + x t * (B / topK (polarBody S) (u t)) := by
      set p1 := (A / topK S (x t)) * u t
      set p2 := x t * (B / topK (polarBody S) (u t))
      have hp1 : 0 < p1 := by positivity
      have hp2 : 0 < p2 := by positivity
      have hprod : p1 * p2 = A * B * (x t * u t) / (topK S (x t) * topK (polarBody S) (u t)) := by
        dsimp [p1, p2]; field_simp [hφt.ne', hψt.ne']
      rw [← hprod]
      have hsq : (Real.sqrt p1 - Real.sqrt p2) ^ 2 ≥ 0 := sq_nonneg _
      have h1' : Real.sqrt p1 ^ 2 = p1 := Real.sq_sqrt hp1.le
      have h2' : Real.sqrt p2 ^ 2 = p2 := Real.sq_sqrt hp2.le
      have h3' : Real.sqrt (p1 * p2) = Real.sqrt p1 * Real.sqrt p2 := Real.sqrt_mul hp1.le p2
      nlinarith
    have hX'_ge : Real.sqrt (A * B / (topK S (x t) * topK (polarBody S) (u t))) ≤ Xf' t := by
      dsimp [Xf']
      rw [le_div_iff₀ (by positivity)]
      have heq : Real.sqrt (A * B / (topK S (x t) * topK (polarBody S) (u t))) *
          (2 * Real.sqrt (x t * u t)) =
          2 * Real.sqrt (A * B * (x t * u t) / (topK S (x t) * topK (polarBody S) (u t))) := by
        have hmul : A * B * (x t * u t) / (topK S (x t) * topK (polarBody S) (u t)) =
            (A * B / (topK S (x t) * topK (polarBody S) (u t))) * (x t * u t) := by ring
        rw [hmul, Real.sqrt_mul (by positivity) (x t * u t)]
        ring
      linarith
    calc Real.sqrt (A * B)
        = Real.sqrt (topK S (x t) * topK (polarBody S) (u t)) *
          Real.sqrt (A * B / (topK S (x t) * topK (polarBody S) (u t))) := by
            rw [← Real.sqrt_mul (by positivity)]
            congr 1; field_simp [hφt.ne', hψt.ne']
      _ ≤ Real.sqrt (1 - Xf t ^ 2) * Xf' t :=
          mul_le_mul h1 hX'_ge (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hint_eps : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∫ t in ε..(1 - ε), Real.sqrt (1 - Xf t ^ 2) * Xf' t =
        ∫ s in Xf ε..Xf (1 - ε), Real.sqrt (1 - s ^ 2) := by
    intro ε hε0 hε1
    have hsubIcc : Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hX_cont : ContinuousOn Xf (uIcc ε (1 - ε)) := by
      rw [uIcc_of_le (by linarith)]
      exact fun t ht => (hX_deriv t (hsubIcc ht)).continuousAt.continuousWithinAt
    change ∫ t in ε..(1 - ε), ((fun s => Real.sqrt (1 - s ^ 2)) ∘ Xf) t * Xf' t = _
    refine intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hX_cont ?_ ?_
    · intro t ht; rw [min_eq_left (by linarith), max_eq_right (by linarith)] at ht
      exact hX_deriv t (hsubIcc (Ioo_subset_Icc_self ht))
    · intro t ht; rw [min_eq_left (by linarith), max_eq_right (by linarith)] at ht
      exact (hX'_pos t (hsubIcc (Ioo_subset_Icc_self ht))).le
  have hint_le_pi4 : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∫ s in Xf ε..Xf (1 - ε), Real.sqrt (1 - s ^ 2) ≤ Real.pi / 4 := by
    intro ε hε0 hε1
    rw [← integral_sqrt_one_sub_sq_zero_one]
    have hX1 := hX_mem ε ⟨hε0, by linarith⟩
    have hX2 := hX_mem (1 - ε) ⟨by linarith, by linarith⟩
    have hXle : Xf ε ≤ Xf (1 - ε) := by
      have hxle : x ε ≤ x (1 - ε) :=
        hx_mono.monotoneOn ⟨hε0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have hule : u ε ≤ u (1 - ε) :=
        hu_mono.monotoneOn ⟨hε0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      exact Real.sqrt_le_sqrt (mul_le_mul hxle hule (hu_mem ε ⟨hε0, by linarith⟩).1.le (hx_mem (1 - ε) ⟨by linarith, by linarith⟩).1.le)
    have hcont : Continuous (fun s : ℝ => Real.sqrt (1 - s ^ 2)) := by fun_prop
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (Xf ε)) (hcont.intervalIntegrable (μ := volume) (Xf ε) (Xf (1 - ε)))
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (Xf (1 - ε))) (hcont.intervalIntegrable (μ := volume) (Xf (1 - ε)) 1)
    have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..Xf ε, Real.sqrt (1 - s ^ 2) :=
      intervalIntegral.integral_nonneg hX1.1.le fun _ _ => Real.sqrt_nonneg _
    have hnn3 : 0 ≤ ∫ s in Xf (1 - ε)..1, Real.sqrt (1 - s ^ 2) :=
      intervalIntegral.integral_nonneg hX2.2.le fun _ _ => Real.sqrt_nonneg _
    linarith
  have hcont_integrand : ContinuousOn (fun t => Real.sqrt (1 - Xf t ^ 2) * Xf' t) (Ioo 0 1) := by
    have hx_c : ContinuousOn x (Ioo 0 1) := fun t ht => (hx_deriv t ht).continuousAt.continuousWithinAt
    have hu_c : ContinuousOn u (Ioo 0 1) := fun t ht => (hu_deriv t ht).continuousAt.continuousWithinAt
    have hX_c : ContinuousOn Xf (Ioo 0 1) := fun t ht => (hX_deriv t ht).continuousAt.continuousWithinAt
    have hφ_c : ContinuousOn (fun t => topK S (x t)) (Ioo 0 1) := hφ_cont.comp hx_c (fun t ht => hx_mem t ht)
    have hψ_c : ContinuousOn (fun t => topK (polarBody S) (u t)) (Ioo 0 1) :=
      hψ_cont.comp hu_c (fun t ht => hu_mem t ht)
    have hX'_c : ContinuousOn Xf' (Ioo 0 1) := by
      dsimp [Xf']
      refine (((continuousOn_const.div hφ_c fun t ht => (hφ_pos _ (hx_mem t ht)).ne').mul hu_c).add
        (hx_c.mul (continuousOn_const.div hψ_c fun t ht => (hψ_pos _ (hu_mem t ht)).ne'))).div
        (continuousOn_const.mul hX_c) fun t ht => by
          have := (hX_mem t ht).1; positivity
    exact ((continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).comp_continuousOn hX_c).mul hX'_c
  have hAB_le : Real.sqrt (A * B) ≤ Real.pi / 4 := by
    by_contra hgt; push Not at hgt
    let ε : ℝ := min (1 / 4) ((Real.sqrt (A * B) - Real.pi / 4) / (4 * Real.sqrt (A * B)))
    have hsq_pos : 0 < Real.sqrt (A * B) := Real.sqrt_pos.mpr (mul_pos hA_pos hB_pos)
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hsubIcc : Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlow : (1 - 2 * ε) * Real.sqrt (A * B) ≤ ∫ t in ε..(1 - ε), Real.sqrt (1 - Xf t ^ 2) * Xf' t := by
      have hconst : ∫ _ in ε..(1 - ε), Real.sqrt (A * B) = (1 - 2 * ε) * Real.sqrt (A * B) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((hcont_integrand.mono hsubIcc).intervalIntegrable_of_Icc (by linarith))
        (fun t ht => hpt t (hsubIcc ht))
    rw [hint_eps ε hε0 hε1] at hlow
    have hup := hint_le_pi4 ε hε0 hε1
    have hεs : 2 * ε * Real.sqrt (A * B) ≤ (Real.sqrt (A * B) - Real.pi / 4) / 2 := by
      have hle := min_le_right (1 / 4 : ℝ) ((Real.sqrt (A * B) - Real.pi / 4) / (4 * Real.sqrt (A * B)))
      have := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * Real.sqrt (A * B) by positivity)
      have hsimp : 2 * Real.sqrt (A * B) * ((Real.sqrt (A * B) - Real.pi / 4) / (4 * Real.sqrt (A * B))) =
          (Real.sqrt (A * B) - Real.pi / 4) / 2 := by
        field_simp [hsq_pos.ne']; ring
      linarith
    nlinarith
  have hineq : volume.real S * volume.real (polarBody S) ≤ Real.pi ^ 2 := by
    rw [hvolS_eq, hvolP_eq]
    have hsq : A * B ≤ (Real.pi / 4) ^ 2 := by
      have := mul_self_le_mul_self (Real.sqrt_nonneg _) hAB_le
      rwa [Real.mul_self_sqrt (mul_pos hA_pos hB_pos).le, ← sq] at this
    nlinarith
  refine ⟨hineq, ?_⟩
  intro heq_prod
  have hAB_eq : Real.sqrt (A * B) = Real.pi / 4 := by
    rw [hvolS_eq, hvolP_eq] at heq_prod
    have h1 : A * B = (Real.pi / 4) ^ 2 := by nlinarith
    rw [h1, Real.sqrt_sq (by positivity)]
  -- Vanishing of the gap g(t) = √(1 - Xf(t)^2) * Xf'(t) - √(A * B)
  let g : ℝ → ℝ := fun t => Real.sqrt (1 - Xf t ^ 2) * Xf' t - Real.sqrt (A * B)
  have hg_zero : ∀ t ∈ Ioo (0 : ℝ) 1, g t = 0 := by
    refine eq_zero_of_integral_le_mul_eps (hcont_integrand.sub continuousOn_const)
      (fun t ht => by dsimp [g]; linarith [hpt t ht])
      (by positivity : 0 ≤ Real.pi / 2) fun ε hε0 hε1 => ?_
    have hsubIcc : Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1int : IntervalIntegrable (fun t => Real.sqrt (1 - Xf t ^ 2) * Xf' t) volume ε (1 - ε) :=
      (hcont_integrand.mono hsubIcc).intervalIntegrable_of_Icc (by linarith)
    rw [show ∫ t in ε..(1 - ε), g t =
      (∫ t in ε..(1 - ε), Real.sqrt (1 - Xf t ^ 2) * Xf' t) - ∫ _ in ε..(1 - ε), Real.sqrt (A * B) from
        intervalIntegral.integral_sub h1int intervalIntegrable_const,
      hint_eps ε hε0 hε1, intervalIntegral.integral_const, smul_eq_mul, hAB_eq]
    linarith [hint_le_pi4 ε hε0 hε1]
  -- Extract both pointwise equalities: AM-GM equality (u/x = const) and polar equality
  have hpt_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
      (A / topK S (x t)) * u t = x t * (B / topK (polarBody S) (u t)) ∧
      topK S (x t) * topK (polarBody S) (u t) = 1 - x t * u t := fun t ht =>
    santalo_amgm_pol_pointwise hA_pos hB_pos (hx_mem t ht).1 (hu_mem t ht).1
      (hφ_pos (x t) (hx_mem t ht)) (hψ_pos (u t) (hu_mem t ht)) (hpolar_pt t ht)
      (by have := hg_zero t ht; dsimp [g, Xf, Xf'] at this; linarith)
  have hamgm_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
      (A / topK S (x t)) * u t = x t * (B / topK (polarBody S) (u t)) := fun t ht => (hpt_eq t ht).1
  have hpol_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
      topK S (x t) * topK (polarBody S) (u t) = 1 - x t * u t := fun t ht => (hpt_eq t ht).2
  -- u(t) / x(t) has derivative 0 on (0, 1), so u(t) = c * x(t)
  have hux_const : ∃ c > 0, ∀ t ∈ Ioo (0 : ℝ) 1, u t = c * x t := by
    have hderiv0 : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => u s / x s) 0 t := by
      intro t ht
      have h1 : HasDerivAt (fun s => u s / x s)
          ((B / topK (polarBody S) (u t) * x t - u t * (A / topK S (x t))) / x t ^ 2) t :=
        (hu_deriv t ht).div (hx_deriv t ht) (hx_mem t ht).1.ne'
      have hzero : (B / topK (polarBody S) (u t) * x t - u t * (A / topK S (x t))) / x t ^ 2 = 0 := by
        rw [div_eq_zero_iff]; left; linarith [hamgm_eq t ht]
      rwa [hzero] at h1
    obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hderiv0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hderiv0 t ht).deriv)
    have hc_pos : 0 < c := by
      have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      rw [← hc (1 / 2) hhalf]
      exact div_pos (hu_mem (1 / 2) hhalf).1 (hx_mem (1 / 2) hhalf).1
    refine ⟨c, hc_pos, fun t ht => ?_⟩
    have h1 := hc t ht
    exact (div_eq_iff (hx_mem t ht).1.ne').mp h1
  obtain ⟨c, hc_pos, huc⟩ := hux_const
  -- Show c * a^2 = 1
  have hca2 : c * a ^ 2 = 1 :=
    santalo_unconditional_eq_ca2 ha_pos hc_pos hx_mem huc (fun _ => rfl) hX_mem hx_a hint_eps
      (fun t ht => by have := hg_zero t ht; dsimp [g] at this; linarith [hAB_eq])
  -- Finally solve for lenK S on (-a, a)
  exact santalo_unconditional_finish hS hunc ha_pos hA_pos hB_pos hsS.1 hx_surj hu_mem
    hφ_pos hψ_pos hamgm_eq hpol_eq huc hca2

-- Helper: polar body of an elliptical Steiner symmetrization.
private lemma steiner_ellipse_polar {K' : Set (ℝ × ℝ)} (hK' : GoodBody K')
    (hsym : ∀ p ∈ K', -p ∈ K') {b : ℝ} (hb : 0 < b)
    (hlen : ∀ x ∈ Ioo (-xMax K') (xMax K'), lenK K' x = 2 * b * Real.sqrt (1 - (x / xMax K') ^ 2)) :
    polarBody (steiner K') = {q : ℝ × ℝ | (xMax K' * q.1) ^ 2 + (b * q.2) ^ 2 ≤ 1} := by
  set a := xMax K'
  have ha : 0 < a := zero_lt_xMax hK'
  have hsym' := symm_topK_botK hK' hsym
  have hmin' : xMin K' = -a := hsym'.1
  let S := steiner K'
  have hS : GoodBody S := goodBody_steiner hK'
  have h0S : (0 : ℝ × ℝ) ∈ S := by
    obtain ⟨r0, hr0, hbox⟩ := hS.2.2
    exact hbox ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
  -- Identify S explicitly as the ellipse {(x/a)^2 + (y/b)^2 <= 1}
  have hS_eq : S = {p : ℝ × ℝ | (p.1 / a) ^ 2 + (p.2 / b) ^ 2 ≤ 1} := by
    let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | (p.1 / a) ^ 2 + (p.2 / b) ^ 2 ≤ 1}
    have hE_closed : IsClosed E := isClosed_le (by fun_prop) continuous_const
    have hE_conv : Convex ℝ E := by
      rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 s t hs ht hst
      simp only [E, mem_ofPred] at h1 h2 ⊢
      have hcs1 : ((s * x1 + t * x2) / a) ^ 2 ≤ s * (x1 / a) ^ 2 + t * (x2 / a) ^ 2 := by
        have : s * (x1 / a) ^ 2 + t * (x2 / a) ^ 2 - ((s * x1 + t * x2) / a) ^ 2 =
            s * t * ((x1 - x2) / a) ^ 2 := by rw [show s = 1 - t by linarith]; ring
        nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg ((x1 - x2) / a))]
      have hcs2 : ((s * y1 + t * y2) / b) ^ 2 ≤ s * (y1 / b) ^ 2 + t * (y2 / b) ^ 2 := by
        have : s * (y1 / b) ^ 2 + t * (y2 / b) ^ 2 - ((s * y1 + t * y2) / b) ^ 2 =
            s * t * ((y1 - y2) / b) ^ 2 := by rw [show s = 1 - t by linarith]; ring
        nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg ((y1 - y2) / b))]
      dsimp; nlinarith
    have h0E : (0 : ℝ × ℝ) ∈ E := by simp [E]
    have hioo : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (-a) a → (p ∈ S ↔ p ∈ E) := by
      intro ⟨x, y⟩ hx
      rw [show (x, y) ∈ S ↔ x ∈ Icc (-a) a ∧ |y| ≤ lenK K' x / 2 by
        simpa [S, hmin'] using mem_steiner_iff hK' (x := x) (y := y)]
      rw [hlen x hx, show 2 * b * Real.sqrt (1 - (x / a) ^ 2) / 2 = b * Real.sqrt (1 - (x / a) ^ 2) by ring]
      simp only [E, mem_ofPred]
      have hx1 : (x / a) ^ 2 < 1 := by
        have : |x / a| < 1 := by rw [abs_div, abs_of_pos ha, div_lt_one ha, abs_lt]; exact hx
        nlinarith [sq_abs (x / a), abs_nonneg (x / a)]
      constructor
      · rintro ⟨_, hy⟩
        have h1 : (y / b) ^ 2 ≤ 1 - (x / a) ^ 2 := by
          have hy' : |y| / b ≤ Real.sqrt (1 - (x / a) ^ 2) := (div_le_iff₀ hb).mpr (by linarith)
          have hsq := mul_self_le_mul_self (div_nonneg (abs_nonneg y) hb.le) hy'
          rw [Real.mul_self_sqrt (by linarith)] at hsq
          have hEq : (|y| / b) * (|y| / b) = (y / b) ^ 2 := by rw [← sq, div_pow, sq_abs, ← div_pow]
          linarith
        linarith
      · intro hE
        refine ⟨Ioo_subset_Icc_self hx, ?_⟩
        have h1 : (|y| / b) ^ 2 ≤ 1 - (x / a) ^ 2 := by
          rw [div_pow, sq_abs, ← div_pow]; linarith
        have h2 : |y| / b ≤ Real.sqrt (1 - (x / a) ^ 2) := by
          rw [← Real.sqrt_sq (div_nonneg (abs_nonneg y) hb.le)]
          exact Real.sqrt_le_sqrt h1
        have h3 := (div_le_iff₀ hb).mp h2
        linarith
    apply Subset.antisymm
    · intro p hp
      have hp1 : p.1 ∈ Icc (-a) a := by rw [← hmin']; exact ((mem_steiner_iff hK').mp hp).1
      have hseq : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 2)) • p ∈ E := by
        intro n
        let t : ℝ := 1 / ((n : ℝ) + 2)
        have ht0 : 0 < t := by positivity
        have ht1 : t < 1 := by dsimp [t]; rw [div_lt_one (by positivity)]; linarith
        have hmemS : (1 - t) • p ∈ S := by
          have := hS.2.1 hp h0S (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
          simpa using this
        exact (hioo _ ⟨by dsimp; nlinarith [hp1.1], by dsimp; nlinarith [hp1.2]⟩).mp hmemS
      have htend : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • p) atTop (𝓝 p) := by
        have ht0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
            dsimp; push_cast; ring_nf
        have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • p) atTop (𝓝 ((1 - (0 : ℝ)) • p)) :=
          (tendsto_const_nhds.sub ht0).smul_const p
        simpa using h1
      exact hE_closed.mem_of_tendsto htend (Eventually.of_forall hseq)
    · intro p hp
      have hp1 : p.1 ∈ Icc (-a) a := by
        simp only [mem_ofPred] at hp
        have h1 : (p.1 / a) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p.2 / b)]
        have h2 : |p.1 / a| ≤ 1 := by rw [← sq_abs] at h1; nlinarith [abs_nonneg (p.1 / a)]
        rw [abs_div, abs_of_pos ha, div_le_one ha] at h2
        exact abs_le.mp h2
      have hseq : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 2)) • p ∈ S := by
        intro n
        let t : ℝ := 1 / ((n : ℝ) + 2)
        have ht0 : 0 < t := by positivity
        have ht1 : t < 1 := by dsimp [t]; rw [div_lt_one (by positivity)]; linarith
        have hmemE : (1 - t) • p ∈ E := by
          have := hE_conv hp h0E (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
          simpa using this
        exact (hioo _ ⟨by dsimp; nlinarith [hp1.1], by dsimp; nlinarith [hp1.2]⟩).mpr hmemE
      have htend : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • p) atTop (𝓝 p) := by
        have ht0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
            dsimp; push_cast; ring_nf
        have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • p) atTop (𝓝 ((1 - (0 : ℝ)) • p)) :=
          (tendsto_const_nhds.sub ht0).smul_const p
        simpa using h1
      exact hS.1.isClosed.mem_of_tendsto htend (Eventually.of_forall hseq)
  -- Identify polarBody S = {(u, t) | (a * u)^2 + (b * t)^2 <= 1}
  have hSp_eq : polarBody S = {q : ℝ × ℝ | (a * q.1) ^ 2 + (b * q.2) ^ 2 ≤ 1} := by
    ext ⟨u, t⟩
    simp only [polarBody, mem_ofPred]
    constructor
    · intro h
      set N := Real.sqrt ((a * u) ^ 2 + (b * t) ^ 2)
      by_cases hN0 : N = 0
      · have h0 : (a * u) ^ 2 + (b * t) ^ 2 = 0 := by
          have := congrArg (· ^ 2) hN0
          rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
        linarith
      · have hNpos : 0 < N := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hN0)
        have hNsq : N ^ 2 = (a * u) ^ 2 + (b * t) ^ 2 := Real.sq_sqrt (by positivity)
        have hpS : (a ^ 2 * u / N, b ^ 2 * t / N) ∈ S := by
          rw [hS_eq]; simp only [mem_ofPred]
          have hcalc : (a ^ 2 * u / N / a) ^ 2 + (b ^ 2 * t / N / b) ^ 2 =
              ((a * u) ^ 2 + (b * t) ^ 2) / N ^ 2 := by
            field_simp [ha.ne', hb.ne', hNpos.ne']
          rw [hcalc, ← hNsq, div_self (pow_ne_zero 2 hNpos.ne')]
        have hle := h _ hpS
        dsimp [dot2] at hle
        have hval : a ^ 2 * u / N * u + b ^ 2 * t / N * t = N := by
          have h1 : a ^ 2 * u / N * u + b ^ 2 * t / N * t = ((a * u) ^ 2 + (b * t) ^ 2) / N := by ring
          rw [h1, ← hNsq, sq, mul_div_cancel_right₀ _ hNpos.ne']
        have hNle1 : N ≤ 1 := by linarith
        have hNsq_le : N ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith) hNle1
        linarith [hNsq]
    · intro h ⟨x, y⟩ hxy
      rw [hS_eq] at hxy; simp only [mem_ofPred] at hxy
      have hcs : (x * u + y * t) ^ 2 ≤ ((x / a) ^ 2 + (y / b) ^ 2) * ((a * u) ^ 2 + (b * t) ^ 2) := by
        have hid : ((x / a) ^ 2 + (y / b) ^ 2) * ((a * u) ^ 2 + (b * t) ^ 2) - (x * u + y * t) ^ 2 =
            ((x / a) * (b * t) - (y / b) * (a * u)) ^ 2 := by
          field_simp [ha.ne', hb.ne']; ring
        nlinarith [sq_nonneg ((x / a) * (b * t) - (y / b) * (a * u))]
      have hle1 : (x * u + y * t) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x / a), sq_nonneg (y / b)]
      dsimp [dot2]; nlinarith
  exact hSp_eq

-- Helper for Meyer-Pajor equality: polar body slices match those of the Steiner ellipse.
private lemma meyer_pajor_polar_len_eq {K' : Set (ℝ × ℝ)} (hK' : GoodBody K')
    (hsym : ∀ p ∈ K', -p ∈ K') {b : ℝ} (hb : 0 < b)
    (hlen : ∀ x ∈ Ioo (-xMax K') (xMax K'), lenK K' x = 2 * b * Real.sqrt (1 - (x / xMax K') ^ 2))
    (heq_vol : volume.real (polarBody K') = volume.real (polarBody (steiner K'))) :
    xMax (swapSet (polarBody K')) = 1 / b ∧
      xMin (swapSet (polarBody K')) = -(1 / b) ∧
      ∀ t ∈ Ioo (-(1 / b)) (1 / b),
        lenK (swapSet (polarBody K')) t = (2 / xMax K') * Real.sqrt (1 - (b * t) ^ 2) := by
  set a := xMax K'
  have ha : 0 < a := zero_lt_xMax hK'
  let S := steiner K'
  have hS : GoodBody S := goodBody_steiner hK'
  have hSp_eq : polarBody S = {q : ℝ × ℝ | (a * q.1) ^ 2 + (b * q.2) ^ 2 ≤ 1} :=
    steiner_ellipse_polar hK' hsym hb hlen
  -- Compute slices of Q := swapSet (polarBody S) and compare with P := swapSet (polarBody K')
  let P := swapSet (polarBody K')
  let Q := swapSet (polarBody S)
  have hP : GoodBody P := goodBody_swap (goodBody_polar hK')
  have hQ : GoodBody Q := goodBody_swap (goodBody_polar hS)
  have hQ_mem : ∀ t u : ℝ, (t, u) ∈ Q ↔ (a * u) ^ 2 + (b * t) ^ 2 ≤ 1 := by
    intro t u; dsimp [Q]; rw [mem_swapSet, hSp_eq]; rfl
  have hQ_xmax : xMax Q = 1 / b ∧ xMin Q = -(1 / b) := by
    have hproj : projX Q = Icc (-(1 / b)) (1 / b) := by
      ext t; constructor
      · rintro ⟨⟨t', u⟩, hmem, rfl⟩
        have h := (hQ_mem t' u).mp hmem
        have h1 : (b * t') ^ 2 ≤ 1 := by nlinarith [sq_nonneg (a * u)]
        have h2 : |b * t'| ≤ 1 := by rw [← sq_abs] at h1; nlinarith [abs_nonneg (b * t')]
        rw [abs_mul, abs_of_pos hb] at h2
        have h3 : |t'| ≤ 1 / b := (le_div_iff₀' hb).mpr h2
        exact abs_le.mp h3
      · intro ht
        refine ⟨(t, 0), (hQ_mem t 0).mpr ?_, rfl⟩
        have h1 : |t| ≤ 1 / b := abs_le.mpr ht
        have h2 : |b * t| ≤ 1 := by rw [abs_mul, abs_of_pos hb]; exact (le_div_iff₀' hb).mp h1
        have h3 : (b * t) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (b * t)]
        linarith
    rw [projX_eq_Icc hQ] at hproj
    have hleQ := le_trans (xMin_neg_lt_zero hQ).le (zero_lt_xMax hQ).le
    have hleB : -(1 / b) ≤ 1 / b := neg_le_self (by positivity)
    have h1 : xMin Q = -(1 / b) := by
      have ha1 : xMin Q ∈ Icc (-(1 / b)) (1 / b) := hproj ▸ left_mem_Icc.mpr hleQ
      have hb1 : -(1 / b) ∈ Icc (xMin Q) (xMax Q) := hproj.symm ▸ left_mem_Icc.mpr hleB
      linarith [ha1.1, hb1.1]
    have h2 : xMax Q = 1 / b := by
      have ha1 : xMax Q ∈ Icc (-(1 / b)) (1 / b) := hproj ▸ right_mem_Icc.mpr hleQ
      have hb1 : 1 / b ∈ Icc (xMin Q) (xMax Q) := hproj.symm ▸ right_mem_Icc.mpr hleB
      linarith [ha1.2, hb1.2]
    exact ⟨h2, h1⟩
  have hQ_len : ∀ t ∈ Icc (-(1 / b)) (1 / b), lenK Q t = (2 / a) * Real.sqrt (1 - (b * t) ^ 2) := by
    intro t ht
    have hbt : (b * t) ^ 2 ≤ 1 := by
      have h1 : |t| ≤ 1 / b := abs_le.mpr ht
      have h2 : |b * t| ≤ 1 := by rw [abs_mul, abs_of_pos hb]; exact (le_div_iff₀' hb).mp h1
      rw [← sq_abs]; nlinarith [abs_nonneg (b * t)]
    have hr_nn : 0 ≤ Real.sqrt (1 - (b * t) ^ 2) / a := by positivity
    have hslice : sliceY Q t = Icc (-(Real.sqrt (1 - (b * t) ^ 2) / a)) (Real.sqrt (1 - (b * t) ^ 2) / a) := by
      ext u; simp only [sliceY, mem_ofPred, hQ_mem, mem_Icc]
      constructor
      · intro h
        have h1 : (a * u) ^ 2 ≤ 1 - (b * t) ^ 2 := by linarith
        have h2 : |a * u| ≤ Real.sqrt (1 - (b * t) ^ 2) := by
          rw [← Real.sqrt_sq (abs_nonneg (a * u)), sq_abs]; exact Real.sqrt_le_sqrt h1
        rw [abs_mul, abs_of_pos ha] at h2
        have h3 : |u| ≤ Real.sqrt (1 - (b * t) ^ 2) / a := (le_div_iff₀' ha).mpr h2
        exact abs_le.mp h3
      · intro hu
        have h1 : |u| ≤ Real.sqrt (1 - (b * t) ^ 2) / a := abs_le.mpr hu
        have h2 : |a * u| ≤ Real.sqrt (1 - (b * t) ^ 2) := by
          rw [abs_mul, abs_of_pos ha]; exact (le_div_iff₀' ha).mp h1
        have h3 : (a * u) ^ 2 ≤ 1 - (b * t) ^ 2 := by
          have := mul_self_le_mul_self (abs_nonneg (a * u)) h2
          rw [Real.mul_self_sqrt (by linarith), ← sq, sq_abs] at this; exact this
        linarith
    have htop : topK Q t = Real.sqrt (1 - (b * t) ^ 2) / a := by
      dsimp [topK]; rw [hslice, csSup_Icc (by linarith)]
    have hbot : botK Q t = -(Real.sqrt (1 - (b * t) ^ 2) / a) := by
      dsimp [botK]; rw [hslice, csInf_Icc (by linarith)]
    dsimp [lenK]; rw [htop, hbot]; ring
  -- Equality of polar volumes forces projX P = [-1/b, 1/b] and lenK P = lenK Q on (-1/b, 1/b)
  have hP_proj_sub : Icc (xMin P) (xMax P) ⊆ Icc (-(1 / b)) (1 / b) := by
    rw [← projX_eq_Icc hP, ← hQ_xmax.2, ← hQ_xmax.1, ← projX_eq_Icc hQ]
    rintro t ⟨⟨t', u⟩, hmem, rfl⟩
    have h0 : (0, t') ∈ polarBody S := by
      have hu := mem_swapSet.mp hmem
      simpa using meyer_pajor_slice hK' hsym hu hu
    exact ⟨(t', 0), mem_swapSet.mpr h0, rfl⟩
  have hP_sym : ∀ p ∈ P, -p ∈ P := by
    rintro ⟨t, u⟩ h
    exact mem_swapSet.mpr (polarBody_neg hsym (mem_swapSet.mp h))
  have hP_min : xMin P = -xMax P := (symm_topK_botK hP hP_sym).1
  have hP_len_le : ∀ t ∈ Icc (xMin P) (xMax P), lenK P t ≤ lenK Q t := by
    intro t ht
    set u1 := topK P t
    set u2 := botK P t
    have hu1 : (u1, t) ∈ polarBody K' := mem_swapSet.mp (mem_sliceY_topK hP ht)
    have hu2 : (u2, t) ∈ polarBody K' := mem_swapSet.mp (mem_sliceY_botK hP ht)
    have hp1 : (t, (u1 - u2) / 2) ∈ Q := mem_swapSet.mpr (meyer_pajor_slice hK' hsym hu1 hu2)
    have hp2 : (t, (u2 - u1) / 2) ∈ Q := mem_swapSet.mpr (meyer_pajor_slice hK' hsym hu2 hu1)
    have htop := le_topK hQ hp1
    have hbot := botK_le hQ hp2
    dsimp [lenK]; linarith
  have hvolPQ : ∫ t in xMin P..xMax P, lenK P t = ∫ t in (-(1 / b))..(1 / b), lenK Q t := by
    rw [← volume_real_eq_integral_lenK hP, ← hQ_xmax.2, ← hQ_xmax.1, ← volume_real_eq_integral_lenK hQ]
    dsimp [P, Q]; rw [volume_real_swapSet, volume_real_swapSet]; exact heq_vol
  have hP_xmax : xMax P = 1 / b := by
    have hleP := le_trans (xMin_neg_lt_zero hP).le (zero_lt_xMax hP).le
    have hmax_le : xMax P ≤ 1 / b := (hP_proj_sub (right_mem_Icc.mpr hleP)).2
    have hmin_ge : -(1 / b) ≤ xMin P := (hP_proj_sub (left_mem_Icc.mpr hleP)).1
    by_contra hne
    have hlt : xMax P < 1 / b := lt_of_le_of_ne hmax_le hne
    have hintQ : IntervalIntegrable (lenK Q) volume (-(1 / b)) (1 / b) := by
      simpa [hQ_xmax.1, hQ_xmax.2] using lenK_intervalIntegrable hQ
    have hleB : -(1 / b) ≤ 1 / b := neg_le_self (by positivity)
    have hQ1 := hintQ.mono_set (by rw [uIcc_of_le hmin_ge, uIcc_of_le hleB]; intro u hu; exact ⟨hu.1, le_trans hu.2 (le_trans hleP hmax_le)⟩)
    have hQ2 := hintQ.mono_set (by rw [uIcc_of_le hleP, uIcc_of_le hleB]; intro u hu; exact ⟨le_trans hmin_ge hu.1, le_trans hu.2 hmax_le⟩)
    have hQ3 := hintQ.mono_set (by rw [uIcc_of_le hmax_le, uIcc_of_le hleB]; intro u hu; exact ⟨le_trans (le_trans hmin_ge hleP) hu.1, hu.2⟩)
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals hQ1 hQ2
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hQ1.trans hQ2) hQ3
    have hnn1 : 0 ≤ ∫ t in (-(1 / b))..xMin P, lenK Q t :=
      intervalIntegral.integral_nonneg hmin_ge fun t ht => lenK_nonneg hQ (by rw [hQ_xmax.1, hQ_xmax.2]; exact ⟨ht.1, le_trans ht.2 (le_trans hleP hmax_le)⟩)
    have hmid : ∫ t in xMin P..xMax P, lenK P t ≤ ∫ t in xMin P..xMax P, lenK Q t :=
      intervalIntegral.integral_mono_on hleP (lenK_intervalIntegrable hP) hQ2 hP_len_le
    -- Strictly positive tail on [xMax P, 1/b]
    let m := (xMax P + 1 / b) / 2
    have hm_gt : xMax P < m := by dsimp [m]; linarith
    have hm_lt : m < 1 / b := by dsimp [m]; linarith
    have hm_pos : 0 < m := lt_trans (zero_lt_xMax hP) hm_gt
    have htail_pos : 0 < ∫ t in xMax P..(1 / b), lenK Q t := by
      have hQ3a := hQ3.mono_set (by rw [uIcc_of_le hm_gt.le, uIcc_of_le hmax_le]; intro u hu; exact ⟨hu.1, le_trans hu.2 hm_lt.le⟩)
      have hQ3b := hQ3.mono_set (by rw [uIcc_of_le hm_lt.le, uIcc_of_le hmax_le]; intro u hu; exact ⟨le_trans hm_gt.le hu.1, hu.2⟩)
      have hsp3 := intervalIntegral.integral_add_adjacent_intervals hQ3a hQ3b
      have hnn3b : 0 ≤ ∫ t in m..(1 / b), lenK Q t :=
        intervalIntegral.integral_nonneg hm_lt.le fun t ht => lenK_nonneg hQ (by rw [hQ_xmax.1, hQ_xmax.2]; exact ⟨by linarith [ht.1, hm_pos], ht.2⟩)
      have hbm : b * m < 1 := (lt_div_iff₀' hb).mp hm_lt
      have hbm_pos : 0 < b * m := mul_pos hb hm_pos
      have hlow : (2 / a) * Real.sqrt (1 - (b * m) ^ 2) * (m - xMax P) ≤ ∫ t in xMax P..m, lenK Q t := by
        have hc : ∫ _ in xMax P..m, (2 / a) * Real.sqrt (1 - (b * m) ^ 2) =
            (2 / a) * Real.sqrt (1 - (b * m) ^ 2) * (m - xMax P) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [← hc]
        refine intervalIntegral.integral_mono_on hm_gt.le intervalIntegrable_const hQ3a fun t ht => ?_
        rw [hQ_len t ⟨by linarith [ht.1, zero_lt_xMax hP], le_trans ht.2 hm_lt.le⟩]
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
        have ht_pos : 0 < t := lt_of_lt_of_le (zero_lt_xMax hP) ht.1
        have hbt_le : b * t ≤ b * m := mul_le_mul_of_nonneg_left ht.2 hb.le
        have hbt_nn : 0 ≤ b * t := mul_nonneg hb.le ht_pos.le
        nlinarith
      have hpos_c : 0 < (2 / a) * Real.sqrt (1 - (b * m) ^ 2) * (m - xMax P) :=
        mul_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (by nlinarith))) (by linarith)
      linarith
    linarith
  have hP_len_eq : ∀ t ∈ Ioo (-(1 / b)) (1 / b), lenK P t = (2 / a) * Real.sqrt (1 - (b * t) ^ 2) := by
    have hP_int : IntervalIntegrable (lenK P) volume (-(1 / b)) (1 / b) := by
      simpa [hP_min, hP_xmax] using lenK_intervalIntegrable hP
    have hQ_int : IntervalIntegrable (lenK Q) volume (-(1 / b)) (1 / b) := by
      simpa [hQ_xmax.1, hQ_xmax.2] using lenK_intervalIntegrable hQ
    have hzero_int : ∫ t in (-(1 / b))..(1 / b), (lenK Q t - lenK P t) = 0 := by
      rw [intervalIntegral.integral_sub hQ_int hP_int]
      rw [hP_min, hP_xmax] at hvolPQ
      linarith
    intro t0 ht0
    rw [← hQ_len t0 (Ioo_subset_Icc_self ht0)]
    by_contra hne
    have hle0 : lenK P t0 ≤ lenK Q t0 := hP_len_le t0 (by rw [hP_min, hP_xmax]; exact Ioo_subset_Icc_self ht0)
    have hgap : 0 < lenK Q t0 - lenK P t0 := sub_pos.mpr (lt_of_le_of_ne hle0 hne)
    have hP_cont : ContinuousOn (lenK P) (Ioo (-(1 / b)) (1 / b)) := by
      have hc := continuousOn_lenK hP
      rwa [hP_min, hP_xmax] at hc
    have hQ_cont : ContinuousOn (lenK Q) (Ioo (-(1 / b)) (1 / b)) := by
      have hc := continuousOn_lenK hQ
      rwa [hQ_xmax.1, hQ_xmax.2] at hc
    have hcont : ContinuousOn (fun t => lenK Q t - lenK P t) (Ioo (-(1 / b)) (1 / b)) :=
      hQ_cont.sub hP_cont
    have hev : ∀ᶠ t in 𝓝 t0, (lenK Q t0 - lenK P t0) / 2 ≤ lenK Q t - lenK P t :=
      (hcont.continuousAt (isOpen_Ioo.mem_nhds ht0)).eventually (Ici_mem_nhds (by linarith))
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ0, hδ0_pos, hδ0⟩ := hev
    let δ : ℝ := min (δ0 / 2) (min ((t0 - -(1 / b)) / 2) ((1 / b - t0) / 2))
    have hδ_pos : 0 < δ :=
      lt_min (half_pos hδ0_pos) (lt_min (half_pos (sub_pos.mpr ht0.1)) (half_pos (sub_pos.mpr ht0.2)))
    have htl : -(1 / b) < t0 - δ := by
      have : δ ≤ (t0 - -(1 / b)) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith [ht0.1]
    have htr : t0 + δ < 1 / b := by
      have : δ ≤ (1 / b - t0) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith [ht0.2]
    have hdiff_int : IntervalIntegrable (fun t => lenK Q t - lenK P t) volume (-(1 / b)) (1 / b) :=
      hQ_int.sub hP_int
    have hleB : -(1 / b) ≤ 1 / b := neg_le_self (by positivity)
    have hi1 := hdiff_int.mono_set (by rw [uIcc_of_le htl.le, uIcc_of_le hleB]; intro u hu; exact ⟨hu.1, le_trans hu.2 (by linarith)⟩)
    have hi2 := hdiff_int.mono_set (by rw [uIcc_of_le (by linarith : t0 - δ ≤ t0 + δ), uIcc_of_le hleB]; intro u hu; exact ⟨le_trans htl.le hu.1, le_trans hu.2 htr.le⟩)
    have hi3 := hdiff_int.mono_set (by rw [uIcc_of_le htr.le, uIcc_of_le hleB]; intro u hu; exact ⟨le_trans (by linarith) hu.1, hu.2⟩)
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    have hnn1 : 0 ≤ ∫ t in (-(1 / b))..(t0 - δ), (lenK Q t - lenK P t) :=
      intervalIntegral.integral_nonneg htl.le fun t ht => sub_nonneg.mpr (hP_len_le t (by rw [hP_min, hP_xmax]; exact ⟨ht.1, le_trans ht.2 (by linarith)⟩))
    have hnn3 : 0 ≤ ∫ t in (t0 + δ)..(1 / b), (lenK Q t - lenK P t) :=
      intervalIntegral.integral_nonneg htr.le fun t ht => sub_nonneg.mpr (hP_len_le t (by rw [hP_min, hP_xmax]; exact ⟨le_trans (by linarith) ht.1, ht.2⟩))
    have hlow : δ * (lenK Q t0 - lenK P t0) ≤ ∫ t in (t0 - δ)..(t0 + δ), (lenK Q t - lenK P t) := by
      have hc : ∫ _ in (t0 - δ)..(t0 + δ), (lenK Q t0 - lenK P t0) / 2 = δ * (lenK Q t0 - lenK P t0) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hc]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hi2 fun t ht => ?_
      apply hδ0
      have hδ_lt : δ < δ0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have hpos_l : 0 < δ * (lenK Q t0 - lenK P t0) := mul_pos hδ_pos hgap
    linarith
  exact ⟨hP_xmax, by rw [hP_min, hP_xmax], hP_len_eq⟩

-- Equality rigidity for Meyer-Pajor when steiner K' is an axis-aligned ellipse.
private lemma meyer_pajor_eq_ellipse {K' : Set (ℝ × ℝ)} (hK' : GoodBody K')
    (hsym : ∀ p ∈ K', -p ∈ K') {b : ℝ} (hb : 0 < b)
    (hlen : ∀ x ∈ Ioo (-xMax K') (xMax K'), lenK K' x = 2 * b * Real.sqrt (1 - (x / xMax K') ^ 2))
    (heq_vol : volume.real (polarBody K') = volume.real (polarBody (steiner K'))) :
    ∃ lam : ℝ,
      K' = {p : ℝ × ℝ | (p.1 / xMax K') ^ 2 + ((p.2 - lam * p.1) / b) ^ 2 ≤ 1} := by
  set a := xMax K'
  have ha : 0 < a := zero_lt_xMax hK'
  have hsym' := symm_topK_botK hK' hsym
  have hmin' : xMin K' = -a := hsym'.1
  let P := swapSet (polarBody K')
  have hP : GoodBody P := goodBody_swap (goodBody_polar hK')
  obtain ⟨hP_xmax, hP_min_val, hP_len_eq⟩ := meyer_pajor_polar_len_eq hK' hsym hb hlen heq_vol
  have hP_min : xMin P = -xMax P := by rw [hP_min_val, hP_xmax]
  -- Squeeze differentiation for midK K' on (0, a)
  let h : ℝ → ℝ := fun x => b * Real.sqrt (1 - (x / a) ^ 2)
  have htop_mid : ∀ x ∈ Ioo (-a) a, topK K' x = midK K' x + h x ∧ botK K' x = midK K' x - h x := by
    intro x hx
    have hl := hlen x hx
    dsimp [midK, lenK, h] at hl ⊢
    exact ⟨by linarith, by linarith⟩
  have hmid_deriv : ∀ x0 ∈ Ioo 0 a, HasDerivAt (midK K') (midK K' x0 / x0) x0 := by
    intro x0 hx0
    have hx0a : (x0 / a) ^ 2 < 1 := by
      have h1 : x0 / a < 1 := (div_lt_one ha).mpr hx0.2
      have h2 : 0 < x0 / a := div_pos hx0.1 ha
      nlinarith
    let t := Real.sqrt (1 - (x0 / a) ^ 2) / b
    have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr (by linarith)) hb
    have ht_lt : t < 1 / b := by
      dsimp [t]; rw [div_lt_div_iff_of_pos_right hb]
      rw [Real.sqrt_lt' zero_lt_one, one_pow]
      have : 0 < (x0 / a) ^ 2 := sq_pos_of_pos (div_pos hx0.1 ha)
      linarith
    have hbt_sq : (b * t) ^ 2 = 1 - (x0 / a) ^ 2 := by
      dsimp [t]; rw [mul_div_cancel₀ _ hb.ne', Real.sq_sqrt (by linarith)]
    have hrt_bt : Real.sqrt (1 - (b * t) ^ 2) = x0 / a := by
      rw [hbt_sq, show 1 - (1 - (x0 / a) ^ 2) = (x0 / a) ^ 2 by ring,
        Real.sqrt_sq (div_pos hx0.1 ha).le]
    have ht_mem : t ∈ Ioo (-(1 / b)) (1 / b) := ⟨by linarith, ht_lt⟩
    set u1 := topK P t
    set u2 := botK P t
    have hu12 : u1 - u2 = 2 * x0 / a ^ 2 := by
      have := hP_len_eq t ht_mem
      rw [hrt_bt] at this
      dsimp [lenK] at this
      rw [this]; ring
    have hu1_pol : (u1, t) ∈ polarBody K' :=
      mem_swapSet.mp (mem_sliceY_topK hP (by rw [hP_min, hP_xmax]; exact Ioo_subset_Icc_self ht_mem))
    have hu2_pol : (-u2, -t) ∈ polarBody K' :=
      polarBody_neg hsym (mem_swapSet.mp (mem_sliceY_botK hP (by rw [hP_min, hP_xmax]; exact Ioo_subset_Icc_self ht_mem)))
    have hineq1 : ∀ x ∈ Ioo (-a) a, u1 * x + t * midK K' x + t * h x ≤ 1 := by
      intro x hx
      have hmem := mem_sliceY_topK hK' (by rw [hmin']; exact Ioo_subset_Icc_self hx)
      have hle := hu1_pol _ hmem
      dsimp [dot2] at hle
      rw [(htop_mid x hx).1] at hle; linarith
    have hineq2 : ∀ x ∈ Ioo (-a) a, -u2 * x - t * midK K' x + t * h x ≤ 1 := by
      intro x hx
      have hmem := mem_sliceY_botK hK' (by rw [hmin']; exact Ioo_subset_Icc_self hx)
      have hle := hu2_pol _ hmem
      dsimp [dot2] at hle
      rw [(htop_mid x hx).2] at hle; linarith
    have hx0_ioo : x0 ∈ Ioo (-a) a := ⟨by linarith [hx0.1, ha], hx0.2⟩
    have hthx0 : t * h x0 = 1 - (x0 / a) ^ 2 := by
      dsimp [t, h]
      rw [show Real.sqrt (1 - (x0 / a) ^ 2) / b * (b * Real.sqrt (1 - (x0 / a) ^ 2)) =
        (Real.sqrt (1 - (x0 / a) ^ 2) * Real.sqrt (1 - (x0 / a) ^ 2)) * (b / b) by ring,
        div_self hb.ne', mul_one, Real.mul_self_sqrt (by linarith)]
    have hsum_x0 : (u1 - u2) * x0 + 2 * (t * h x0) = 2 := by
      rw [hu12, hthx0]; field_simp [ha.ne']; ring
    have heq1 : u1 * x0 + t * midK K' x0 + t * h x0 = 1 := by
      linarith [hineq1 x0 hx0_ioo, hineq2 x0 hx0_ioo, hsum_x0]
    have heq2 : -u2 * x0 - t * midK K' x0 + t * h x0 = 1 := by
      linarith [hineq1 x0 hx0_ioo, hineq2 x0 hx0_ioo, hsum_x0]
    have hslope_eq : -(u1 + u2) / (2 * t) = midK K' x0 / x0 := by
      have hdiff : (u1 + u2) * x0 + 2 * t * midK K' x0 = 0 := by linarith [heq1, heq2]
      field_simp [ht_pos.ne', hx0.1.ne']; linarith
    -- Derivative of h at x0
    have hh_deriv : HasDerivAt h (-(u1 - u2) / (2 * t)) x0 := by
      have h1 : HasDerivAt (fun x => 1 - (x / a) ^ 2) (-(2 * x0 / a ^ 2)) x0 := by
        have hd : HasDerivAt (fun x => 1 - (x / a) ^ 2) (0 - 2 * (x0 / a) ^ (2 - 1) * (1 / a)) x0 :=
          (hasDerivAt_const x0 (1 : ℝ)).sub (((hasDerivAt_id x0).div_const a).pow 2)
        rwa [show (0 : ℝ) - 2 * (x0 / a) ^ (2 - 1) * (1 / a) = -(2 * x0 / a ^ 2) by
          norm_num; ring] at hd
      have h2 := h1.sqrt (by linarith : 1 - (x0 / a) ^ 2 ≠ 0)
      have h3 : HasDerivAt h (b * (-(2 * x0 / a ^ 2) / (2 * Real.sqrt (1 - (x0 / a) ^ 2)))) x0 :=
        h2.const_mul b
      rwa [show b * (-(2 * x0 / a ^ 2) / (2 * Real.sqrt (1 - (x0 / a) ^ 2))) = -(u1 - u2) / (2 * t) by
        rw [hu12]; dsimp [t]
        have hsq_pos : Real.sqrt (1 - (x0 / a) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        field_simp [hb.ne', ha.ne', hsq_pos]] at h3
    -- Upper and lower bounding functions that both have derivative midK K' x0 / x0 at x0
    let U : ℝ → ℝ := fun x => -(u1 / t) * (x - x0) - (h x - h x0)
    let L : ℝ → ℝ := fun x => -(u2 / t) * (x - x0) + (h x - h x0)
    have hU0 : U x0 = 0 := by simp [U]
    have hL0 : L x0 = 0 := by simp [L]
    have hU_deriv : HasDerivAt U (midK K' x0 / x0) x0 := by
      have hd : HasDerivAt U (-(u1 / t) * (1 - 0) - (-(u1 - u2) / (2 * t) - 0)) x0 :=
        (((hasDerivAt_id x0).sub (hasDerivAt_const x0 x0)).const_mul (-(u1 / t))).sub
          (hh_deriv.sub (hasDerivAt_const x0 (h x0)))
      rwa [show -(u1 / t) * (1 - 0) - (-(u1 - u2) / (2 * t) - 0) = midK K' x0 / x0 by
        rw [← hslope_eq]; field_simp [ht_pos.ne']; ring] at hd
    have hL_deriv : HasDerivAt L (midK K' x0 / x0) x0 := by
      have hd : HasDerivAt L (-(u2 / t) * (1 - 0) + (-(u1 - u2) / (2 * t) - 0)) x0 :=
        (((hasDerivAt_id x0).sub (hasDerivAt_const x0 x0)).const_mul (-(u2 / t))).add
          (hh_deriv.sub (hasDerivAt_const x0 (h x0)))
      rwa [show -(u2 / t) * (1 - 0) + (-(u1 - u2) / (2 * t) - 0) = midK K' x0 / x0 by
        rw [← hslope_eq]; field_simp [ht_pos.ne']; ring] at hd
    -- Squeeze the difference quotient of midK K' between U/(x-x0) and L/(x-x0)
    rw [hasDerivAt_iff_tendsto_slope]
    have hU_tend : Tendsto (fun x => (x - x0)⁻¹ * U x) (𝓝[≠] x0) (𝓝 (midK K' x0 / x0)) :=
      (hasDerivAt_iff_tendsto_slope.mp hU_deriv).congr fun x => by
        simp only [slope, hU0, vsub_eq_sub, sub_zero, smul_eq_mul]
    have hL_tend : Tendsto (fun x => (x - x0)⁻¹ * L x) (𝓝[≠] x0) (𝓝 (midK K' x0 / x0)) :=
      (hasDerivAt_iff_tendsto_slope.mp hL_deriv).congr fun x => by
        simp only [slope, hL0, vsub_eq_sub, sub_zero, smul_eq_mul]
    have hmin_tend : Tendsto (fun x => min ((x - x0)⁻¹ * L x) ((x - x0)⁻¹ * U x)) (𝓝[≠] x0)
        (𝓝 (midK K' x0 / x0)) := by simpa using hL_tend.min hU_tend
    have hmax_tend : Tendsto (fun x => max ((x - x0)⁻¹ * L x) ((x - x0)⁻¹ * U x)) (𝓝[≠] x0)
        (𝓝 (midK K' x0 / x0)) := by simpa using hL_tend.max hU_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin_tend hmax_tend ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx0_ioo), self_mem_nhdsWithin] with x hx hne
      have hU_ge : midK K' x - midK K' x0 ≤ U x := by
        have h1 : t * (midK K' x - midK K' x0) ≤ -u1 * (x - x0) - t * (h x - h x0) := by
          linarith [hineq1 x hx, heq1]
        dsimp [U]; rw [← mul_le_mul_iff_right₀ ht_pos]; field_simp [ht_pos.ne']; linarith
      have hL_le : L x ≤ midK K' x - midK K' x0 := by
        have h2 : -u2 * (x - x0) + t * (h x - h x0) ≤ t * (midK K' x - midK K' x0) := by
          linarith [hineq2 x hx, heq2]
        dsimp [L]; rw [← mul_le_mul_iff_right₀ ht_pos]; field_simp [ht_pos.ne']; linarith
      simp only [slope, smul_eq_mul, vsub_eq_sub]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine le_trans (min_le_right _ _) ?_
        exact mul_le_mul_of_nonpos_left hU_ge (inv_nonpos.mpr (by linarith))
      · refine le_trans (min_le_left _ _) ?_
        exact mul_le_mul_of_nonneg_left hL_le (inv_nonneg.mpr (by linarith))
    · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hx0_ioo), self_mem_nhdsWithin] with x hx hne
      have hU_ge : midK K' x - midK K' x0 ≤ U x := by
        have h1 : t * (midK K' x - midK K' x0) ≤ -u1 * (x - x0) - t * (h x - h x0) := by
          linarith [hineq1 x hx, heq1]
        dsimp [U]; rw [← mul_le_mul_iff_right₀ ht_pos]; field_simp [ht_pos.ne']; linarith
      have hL_le : L x ≤ midK K' x - midK K' x0 := by
        have h2 : -u2 * (x - x0) + t * (h x - h x0) ≤ t * (midK K' x - midK K' x0) := by
          linarith [hineq2 x hx, heq2]
        dsimp [L]; rw [← mul_le_mul_iff_right₀ ht_pos]; field_simp [ht_pos.ne']; linarith
      simp only [slope, smul_eq_mul, vsub_eq_sub]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine le_trans ?_ (le_max_left _ _)
        exact mul_le_mul_of_nonpos_left hL_le (inv_nonpos.mpr (by linarith))
      · refine le_trans ?_ (le_max_right _ _)
        exact mul_le_mul_of_nonneg_left hU_ge (inv_nonneg.mpr (by linarith))
  -- midK K' x / x has derivative 0 on (0, a), so midK K' x = lam * x on (-a, a)
  have hdiv_deriv0 : ∀ x ∈ Ioo 0 a, HasDerivAt (fun s => midK K' s / s) 0 x := by
    intro x hx
    have h1 : HasDerivAt (fun s => midK K' s / s) ((midK K' x / x * x - midK K' x * 1) / x ^ 2) x :=
      (hmid_deriv x hx).div (hasDerivAt_id x) hx.1.ne'
    rwa [show (midK K' x / x * x - midK K' x * 1) / x ^ 2 = 0 by
      rw [div_mul_cancel₀ _ hx.1.ne', mul_one, sub_self, zero_div]] at h1
  obtain ⟨lam, hlam⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (hdiv_deriv0 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hdiv_deriv0 x hx).deriv)
  have hmid_lin : ∀ x ∈ Ioo (-a) a, midK K' x = lam * x := by
    intro x hx
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · have h1 := hlam (-x) ⟨by linarith, by linarith [hx.1]⟩
      have h2 := (div_eq_iff (show -x ≠ 0 by linarith)).mp h1
      rw [hsym'.2.2.2.2 x] at h2; linarith
    · have h0 := hsym'.2.2.2.2 0; simp at h0; linarith
    · exact (div_eq_iff hpos.ne').mp (hlam x ⟨hpos, hx.2⟩)
  -- Identify K' = {(x/a)^2 + ((y - lam * x)/b)^2 <= 1} by closure of Ioo (-a) a
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | (p.1 / a) ^ 2 + ((p.2 - lam * p.1) / b) ^ 2 ≤ 1}
  have hE_closed : IsClosed E := isClosed_le (by fun_prop) continuous_const
  have hE_conv : Convex ℝ E := by
    rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 s t hs ht hst
    simp only [E, mem_ofPred] at h1 h2 ⊢
    have hcs1 : ((s * x1 + t * x2) / a) ^ 2 ≤ s * (x1 / a) ^ 2 + t * (x2 / a) ^ 2 := by
      have : s * (x1 / a) ^ 2 + t * (x2 / a) ^ 2 - ((s * x1 + t * x2) / a) ^ 2 =
          s * t * ((x1 - x2) / a) ^ 2 := by rw [show s = 1 - t by linarith]; ring
      nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg ((x1 - x2) / a))]
    have hcs2 : ((s * y1 + t * y2 - lam * (s * x1 + t * x2)) / b) ^ 2 ≤
        s * ((y1 - lam * x1) / b) ^ 2 + t * ((y2 - lam * x2) / b) ^ 2 := by
      have hlin : s * y1 + t * y2 - lam * (s * x1 + t * x2) =
          s * (y1 - lam * x1) + t * (y2 - lam * x2) := by ring
      rw [hlin]
      have : s * ((y1 - lam * x1) / b) ^ 2 + t * ((y2 - lam * x2) / b) ^ 2 -
          ((s * (y1 - lam * x1) + t * (y2 - lam * x2)) / b) ^ 2 =
          s * t * (((y1 - lam * x1) - (y2 - lam * x2)) / b) ^ 2 := by
        rw [show s = 1 - t by linarith]; ring
      nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (((y1 - lam * x1) - (y2 - lam * x2)) / b))]
    dsimp; nlinarith
  have h0K' : (0 : ℝ × ℝ) ∈ K' := by
    obtain ⟨r0, hr0, hbox⟩ := hK'.2.2
    exact hbox ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
  have h0E : (0 : ℝ × ℝ) ∈ E := by simp [E]
  have hioo : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (-a) a → (p ∈ K' ↔ p ∈ E) := by
    intro ⟨x, y⟩ hx
    have hslice : (x, y) ∈ K' ↔ botK K' x ≤ y ∧ y ≤ topK K' x := by
      change y ∈ sliceY K' x ↔ _
      rw [sliceY_eq_Icc hK' (by rw [hmin']; exact Ioo_subset_Icc_self hx)]; rfl
    rw [hslice, (htop_mid x hx).1, (htop_mid x hx).2, hmid_lin x hx]
    simp only [E, mem_ofPred]
    have hx1 : (x / a) ^ 2 < 1 := by
      have : |x / a| < 1 := by rw [abs_div, abs_of_pos ha, div_lt_one ha, abs_lt]; exact hx
      nlinarith [sq_abs (x / a), abs_nonneg (x / a)]
    constructor
    · rintro ⟨h1, h2⟩
      have habs : |y - lam * x| ≤ h x := abs_le.mpr ⟨by linarith, by linarith⟩
      have hd : |y - lam * x| / b ≤ Real.sqrt (1 - (x / a) ^ 2) := (div_le_iff₀ hb).mpr (by dsimp [h] at habs; linarith)
      have hsq := mul_self_le_mul_self (div_nonneg (abs_nonneg _) hb.le) hd
      rw [Real.mul_self_sqrt (by linarith)] at hsq
      have hEq : (|y - lam * x| / b) * (|y - lam * x| / b) = ((y - lam * x) / b) ^ 2 := by
        rw [← sq, div_pow, sq_abs, ← div_pow]
      linarith
    · intro hE
      have h1 : (|y - lam * x| / b) ^ 2 ≤ 1 - (x / a) ^ 2 := by
        rw [div_pow, sq_abs, ← div_pow]; linarith
      have h2 : |y - lam * x| / b ≤ Real.sqrt (1 - (x / a) ^ 2) := by
        rw [← Real.sqrt_sq (div_nonneg (abs_nonneg _) hb.le)]
        exact Real.sqrt_le_sqrt h1
      have h3 : |y - lam * x| ≤ h x := by dsimp [h]; have := (div_le_iff₀ hb).mp h2; linarith
      have h4 := abs_le.mp h3
      exact ⟨by linarith, by linarith⟩
  refine ⟨lam, Subset.antisymm ?_ ?_⟩
  · intro p hp
    have hp1 : p.1 ∈ Icc (-a) a := by rw [← hmin', ← projX_eq_Icc hK']; exact ⟨p, hp, rfl⟩
    have hseq : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 2)) • p ∈ E := by
      intro n
      let t : ℝ := 1 / ((n : ℝ) + 2)
      have ht0 : 0 < t := by positivity
      have ht1 : t < 1 := by dsimp [t]; rw [div_lt_one (by positivity)]; linarith
      have hmemK' : (1 - t) • p ∈ K' := by
        have := hK'.2.1 hp h0K' (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
        simpa using this
      exact (hioo _ ⟨by dsimp; nlinarith [hp1.1], by dsimp; nlinarith [hp1.2]⟩).mp hmemK'
    have htend : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • p) atTop (𝓝 p) := by
      have ht0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
          dsimp; push_cast; ring_nf
      have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • p) atTop (𝓝 ((1 - (0 : ℝ)) • p)) :=
        (tendsto_const_nhds.sub ht0).smul_const p
      simpa using h1
    exact hE_closed.mem_of_tendsto htend (Eventually.of_forall hseq)
  · intro p hp
    have hp1 : p.1 ∈ Icc (-a) a := by
      simp only [mem_ofPred] at hp
      have h1 : (p.1 / a) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((p.2 - lam * p.1) / b)]
      have h2 : |p.1 / a| ≤ 1 := by rw [← sq_abs] at h1; nlinarith [abs_nonneg (p.1 / a)]
      rw [abs_div, abs_of_pos ha, div_le_one ha] at h2
      exact abs_le.mp h2
    have hseq : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 2)) • p ∈ K' := by
      intro n
      let t : ℝ := 1 / ((n : ℝ) + 2)
      have ht0 : 0 < t := by positivity
      have ht1 : t < 1 := by dsimp [t]; rw [div_lt_one (by positivity)]; linarith
      have hmemE : (1 - t) • p ∈ E := by
        have := hE_conv hp h0E (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
        simpa using this
      exact (hioo _ ⟨by dsimp; nlinarith [hp1.1], by dsimp; nlinarith [hp1.2]⟩).mpr hmemE
    have htend : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • p) atTop (𝓝 p) := by
      have ht0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
          dsimp; push_cast; ring_nf
      have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • p) atTop (𝓝 ((1 - (0 : ℝ)) • p)) :=
        (tendsto_const_nhds.sub ht0).smul_const p
      simpa using h1
    exact hK'.1.isClosed.mem_of_tendsto htend (Eventually.of_forall hseq)

-- ============================================================
-- Section 5: Diagonalization to a noncircular principal-axes ellipse
-- ============================================================

private lemma diag_sheared_ellipse {a0 b0 lam : ℝ} (ha0 : 0 < a0) (hb0 : 0 < b0)
    (hab_eq2 : a0 * b0 = 2) :
    ∃ a_ax b_ax c s : ℝ,
      0 < b_ax ∧ b_ax ≤ a_ax ∧ a_ax * b_ax = 2 ∧ c ^ 2 + s ^ 2 = 1 ∧
      ∀ x y : ℝ, (x / a0) ^ 2 + ((y - lam * x) / b0) ^ 2 =
        ((c * x + s * y) / a_ax) ^ 2 + ((-s * x + c * y) / b_ax) ^ 2 := by
  let A : ℝ := 1 / a0 ^ 2 + lam ^ 2 / b0 ^ 2
  let B : ℝ := -lam / b0 ^ 2
  let D : ℝ := 1 / b0 ^ 2
  have hQ_expand : ∀ x y : ℝ, (x / a0) ^ 2 + ((y - lam * x) / b0) ^ 2 = A * x ^ 2 + 2 * B * x * y + D * y ^ 2 := by
    intro x y; dsimp [A, B, D]; field_simp [ha0.ne', hb0.ne']; ring
  have hAD_B : A * D - B ^ 2 = 1 / 4 := by
    have h1 : A * D - B ^ 2 = 1 / (a0 * b0) ^ 2 := by
      dsimp [A, B, D]; field_simp [ha0.ne', hb0.ne']; ring
    rw [h1, hab_eq2]; norm_num
  have htr_pos : 0 < A + D := by dsimp [A, D]; positivity
  let disc : ℝ := Real.sqrt ((A - D) ^ 2 + 4 * B ^ 2)
  have hdisc_nn : 0 ≤ disc := Real.sqrt_nonneg _
  have hdisc_sq : disc ^ 2 = (A - D) ^ 2 + 4 * B ^ 2 := Real.sq_sqrt (by positivity)
  let lam1 : ℝ := (A + D - disc) / 2
  let lam2 : ℝ := (A + D + disc) / 2
  have hlam_sum : lam1 + lam2 = A + D := by dsimp [lam1, lam2]; ring
  have hlam_prod : lam1 * lam2 = 1 / 4 := by
    have h1 : lam1 * lam2 = ((A + D) ^ 2 - disc ^ 2) / 4 := by dsimp [lam1, lam2]; ring
    rw [h1, hdisc_sq]
    have h2 : ((A + D) ^ 2 - ((A - D) ^ 2 + 4 * B ^ 2)) / 4 = A * D - B ^ 2 := by ring
    rw [h2, hAD_B]
  have hlam_le : lam1 ≤ lam2 := by dsimp [lam1, lam2]; linarith
  have hlam1_pos : 0 < lam1 := by
    by_contra hle; push Not at hle
    have : lam2 ≤ 0 := by
      rcases lt_or_eq_of_le hle with hlt | h0
      · nlinarith
      · rw [h0] at hlam_prod; norm_num at hlam_prod
    linarith
  have hlam2_pos : 0 < lam2 := lt_of_lt_of_le hlam1_pos hlam_le
  have heig : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ A * c + B * s = lam1 * c ∧ B * c + D * s = lam1 * s := by
    by_cases hB0 : B = 0
    · have hdisc_eq : disc = |A - D| := by
        dsimp [disc]; rw [hB0]; simp [Real.sqrt_sq_eq_abs]
      rcases le_total A D with hAD | hDA
      · have h1 : lam1 = A := by
          dsimp [lam1]; rw [hdisc_eq, abs_of_nonpos (by linarith)]; ring
        exact ⟨1, 0, by norm_num, by rw [h1, hB0]; ring, by rw [h1, hB0]; ring⟩
      · have h1 : lam1 = D := by
          dsimp [lam1]; rw [hdisc_eq, abs_of_nonneg (by linarith)]; ring
        exact ⟨0, 1, by norm_num, by rw [h1, hB0]; ring, by rw [h1, hB0]; ring⟩
    · let v1 := B
      let v2 := lam1 - A
      let N := Real.sqrt (v1 ^ 2 + v2 ^ 2)
      have hN_pos : 0 < N := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero hB0, sq_nonneg v2])
      have hN_sq : N ^ 2 = v1 ^ 2 + v2 ^ 2 := Real.sq_sqrt (by positivity)
      refine ⟨v1 / N, v2 / N, ?_, ?_, ?_⟩
      · calc (v1 / N) ^ 2 + (v2 / N) ^ 2 = (v1 ^ 2 + v2 ^ 2) / N ^ 2 := by ring
          _ = N ^ 2 / N ^ 2 := by rw [← hN_sq]
          _ = 1 := div_self (pow_ne_zero 2 hN_pos.ne')
      · field_simp [hN_pos.ne']; dsimp [v1, v2]; ring
      · have hchar : lam1 ^ 2 - (A + D) * lam1 + (A * D - B ^ 2) = 0 := by
          rw [← hlam_sum, hAD_B, ← hlam_prod]; ring
        have hnum : B * v1 + D * v2 = lam1 * v2 := by
          dsimp [v1, v2]; linear_combination -hchar
        calc B * (v1 / N) + D * (v2 / N) = (B * v1 + D * v2) / N := by ring
          _ = (lam1 * v2) / N := by rw [hnum]
          _ = lam1 * (v2 / N) := by ring
  obtain ⟨c, s, hcs, heig1, heig2⟩ := heig
  have heig3 : A * (-s) + B * c = lam2 * (-s) := by linear_combination heig2 - s * hlam_sum
  have heig4 : B * (-s) + D * c = lam2 * c := by linear_combination -heig1 + c * hlam_sum
  have hdiag : ∀ x y : ℝ,
      A * x ^ 2 + 2 * B * x * y + D * y ^ 2 =
        lam1 * (c * x + s * y) ^ 2 + lam2 * (-s * x + c * y) ^ 2 := by
    intro x y
    have h1 : lam1 * (c * x + s * y) ^ 2 + lam2 * (-s * x + c * y) ^ 2 =
        (c * x + s * y) * ((lam1 * c) * x + (lam1 * s) * y) +
        (-s * x + c * y) * ((lam2 * (-s)) * x + (lam2 * c) * y) := by ring
    rw [h1, ← heig1, ← heig2, ← heig3, ← heig4]
    have h2 : (c * x + s * y) * ((A * c + B * s) * x + (B * c + D * s) * y) +
        (-s * x + c * y) * ((A * (-s) + B * c) * x + (B * (-s) + D * c) * y) =
        (c ^ 2 + s ^ 2) * (A * x ^ 2 + 2 * B * x * y + D * y ^ 2) := by ring
    rw [h2, hcs, one_mul]
  let a_ax : ℝ := 1 / Real.sqrt lam1
  let b_ax : ℝ := 1 / Real.sqrt lam2
  have ha_ax_pos : 0 < a_ax := by positivity
  have hb_ax_pos : 0 < b_ax := by positivity
  have hax_prod : a_ax * b_ax = 2 := by
    dsimp [a_ax, b_ax]
    rw [div_mul_div_comm, one_mul, ← Real.sqrt_mul hlam1_pos.le, hlam_prod]
    have hrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hrt]; norm_num
  have hba_le : b_ax ≤ a_ax := by
    dsimp [a_ax, b_ax]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hlam1_pos) (Real.sqrt_le_sqrt hlam_le)
  refine ⟨a_ax, b_ax, c, s, hb_ax_pos, hba_le, hax_prod, hcs, fun x y => ?_⟩
  rw [hQ_expand, hdiag]
  have h1 : 1 / a_ax ^ 2 = lam1 := by
    dsimp [a_ax]; rw [div_pow, one_pow, Real.sq_sqrt hlam1_pos.le, one_div_one_div]
  have h2 : 1 / b_ax ^ 2 = lam2 := by
    dsimp [b_ax]; rw [div_pow, one_pow, Real.sq_sqrt hlam2_pos.le, one_div_one_div]
  rw [div_pow (c * x + s * y), div_pow (-s * x + c * y)]
  have h3 : (c * x + s * y) ^ 2 / a_ax ^ 2 = (1 / a_ax ^ 2) * (c * x + s * y) ^ 2 := by ring
  have h4 : (-s * x + c * y) ^ 2 / b_ax ^ 2 = (1 / b_ax ^ 2) * (-s * x + c * y) ^ 2 := by ring
  rw [h3, h4, h1, h2]

private lemma admissible_max_is_noncircular_ellipse {C : Set Plane}
    (hAdm : OMA.S_mo_408288.IsAdmissibleRegion Q0 C)
    (hmax : ∀ D : Set Plane, OMA.S_mo_408288.IsAdmissibleRegion Q0 D → volume D ≤ volume C) :
    ∃ (a_ax b_ax cx cy c s : ℝ),
      0 < b_ax ∧ b_ax < a_ax ∧ c ^ 2 + s ^ 2 = 1 ∧
      ∀ p : Plane, p ∈ C ↔
        ((c * (p 0 - cx) + s * (p 1 - cy)) / a_ax) ^ 2 +
        ((-s * (p 0 - cx) + c * (p 1 - cy)) / b_ax) ^ 2 ≤ 1 := by
  let K : Set (ℝ × ℝ) := toProd '' C
  have hK_comp : IsCompact K := hAdm.1.image planeLinEquiv.toContinuousLinearEquiv.continuous
  have hK_conv : Convex ℝ K := hAdm.2.1.linear_image planeLinEquiv.toLinearMap
  have hQ_sub : Q0Prod ⊆ K := by rw [← toProd_image_Q0]; exact image_mono hAdm.2.2.1
  have hK : GoodBody K := goodBody_of_Q0 hK_comp hK_conv hQ_sub
  let K' : Set (ℝ × ℝ) := symmBody K
  have hK' : GoodBody K' := goodBody_symmBody hK
  have hsymK' : ∀ p ∈ K', -p ∈ K' := fun _ hp => symmBody_neg hp
  have hQK' : Q0Prod ⊆ K' := Q0Prod_subset_symmBody hQ_sub
  let S : Set (ℝ × ℝ) := steiner K'
  have hS : GoodBody S := goodBody_steiner hK'
  have huncS : ∀ x y : ℝ, (x, y) ∈ S ↔ (|x|, |y|) ∈ S := steiner_unconditional hK' hsymK'
  -- Volume inequalities chain
  have hvol_E0_le : 2 * Real.pi ≤ volume.real K := by
    have hle := hmax E0 isAdmissibleRegion_E0
    have hC_fin : volume C ≠ ⊤ := hAdm.1.measure_lt_top.ne
    have hr := ENNReal.toReal_mono hC_fin hle
    rw [volume_E0, ENNReal.toReal_ofReal (by positivity)] at hr
    rwa [← volume_real_plane_eq_prod]
  have hbm := (brunn_minkowski_symm hK).1
  have hdet := det2_le_two_of_admissible hAdm
  have hpol_le : volume.real K' ≤ 4 * volume.real (polarBody K') :=
    volume_real_le_four_mul_polar hQK' hdet
  have hmp : volume.real (polarBody K') ≤ volume.real (polarBody S) :=
    meyer_pajor_ineq hK' hsymK'
  have hvolS : volume.real S = volume.real K' := volume_real_steiner hK'
  have hsant := santalo_unconditional hS huncS
  have hK'_pos : 0 < volume.real K' := volume_real_pos hK'
  have hchain : volume.real K' ^ 2 ≤ 4 * Real.pi ^ 2 := by
    calc volume.real K' ^ 2 = volume.real K' * volume.real S := by rw [hvolS]; ring
      _ ≤ (4 * volume.real (polarBody K')) * volume.real S :=
          mul_le_mul_of_nonneg_right hpol_le (by linarith)
      _ ≤ (4 * volume.real (polarBody S)) * volume.real S := by
          have : 0 ≤ volume.real S := by linarith
          nlinarith
      _ = 4 * (volume.real S * volume.real (polarBody S)) := by ring
      _ ≤ 4 * Real.pi ^ 2 := by linarith [hsant.1]
  have hvolK'_eq : volume.real K' = 2 * Real.pi := by nlinarith [Real.pi_pos]
  have hvolK_eq : volume.real K = volume.real K' := by linarith
  have hvolS_eq : volume.real S = 2 * Real.pi := by linarith
  have hpolS_eq : volume.real (polarBody S) = Real.pi / 2 := by
    have h1 : Real.pi / 2 ≤ volume.real (polarBody K') := by linarith
    have h2 : volume.real (polarBody S) ≤ Real.pi / 2 := by
      have := hsant.1; rw [hvolS_eq] at this; nlinarith [Real.pi_pos]
    linarith
  have hmp_eq : volume.real (polarBody K') = volume.real (polarBody S) := by linarith
  have hsant_eq : volume.real S * volume.real (polarBody S) = Real.pi ^ 2 := by
    rw [hvolS_eq, hpolS_eq]; ring
  -- Apply equality cases of Santalo and Meyer-Pajor
  obtain ⟨b0, hb0, hlenS⟩ := hsant.2 hsant_eq
  set a0 := xMax K'
  have ha0 : 0 < a0 := zero_lt_xMax hK'
  have hxMaxS : xMax S = a0 := (xMax_steiner hK').1
  have hminK' : xMin K' = -a0 := (symm_topK_botK hK' hsymK').1
  have hlenK' : ∀ x ∈ Ioo (-a0) a0, lenK K' x = 2 * b0 * Real.sqrt (1 - (x / a0) ^ 2) := by
    intro x hx
    have h1 := hlenS x (by rwa [hxMaxS])
    rw [hxMaxS] at h1
    have h2 := (lenK_steiner hK' (by rw [hminK']; exact Ioo_subset_Icc_self hx)).2.2
    linarith
  obtain ⟨lam, hK'_eq⟩ := meyer_pajor_eq_ellipse hK' hsymK' hb0 hlenK' hmp_eq
  -- Compute a0 * b0 = 2 from volume.real K' = 2 * pi
  have hab_eq2 : a0 * b0 = 2 := by
    have himg : K' = lin2 a0 0 (lam * a0) b0 '' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
      rw [hK'_eq]; ext ⟨x, y⟩
      simp only [mem_ofPred, mem_image, Prod.exists]
      constructor
      · intro h
        refine ⟨x / a0, (y - lam * x) / b0, h, ?_⟩
        ext <;> dsimp [lin2] <;> field_simp [ha0.ne', hb0.ne'] <;> ring
      · rintro ⟨u, v, huv, h⟩
        have hx : x = a0 * u := by have := congrArg Prod.fst h; dsimp [lin2] at this; linarith
        have hy : y = lam * a0 * u + b0 * v := by have := congrArg Prod.snd h; dsimp [lin2] at this; linarith
        rw [hx, hy]
        have h1 : a0 * u / a0 = u := mul_div_cancel_left₀ u ha0.ne'
        have h2 : (lam * a0 * u + b0 * v - lam * (a0 * u)) / b0 = v := by
          field_simp [hb0.ne']; ring
        rw [h1, h2]; exact huv
    have hvol_calc : volume.real K' = a0 * b0 * Real.pi := by
      rw [himg, volume_real_lin2_image]
      have hdet : |a0 * b0 - 0 * (lam * a0)| = a0 * b0 := by
        rw [zero_mul, sub_zero, abs_of_pos (mul_pos ha0 hb0)]
      have hdisk : volume.real ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} : Set (ℝ × ℝ)) = Real.pi := by
        rw [Measure.real, volume_unitDiskProd, ENNReal.toReal_ofReal Real.pi_pos.le]
      rw [hdet, hdisk]
    rw [hvolK'_eq] at hvol_calc
    nlinarith [Real.pi_pos]
  -- Check differentiability of topK K' on Ioo (-a0) a0 and apply Brunn-Minkowski rigidity
  have htopK'_eq : ∀ x ∈ Ioo (-a0) a0, topK K' x = lam * x + b0 * Real.sqrt (1 - (x / a0) ^ 2) := by
    intro x hx
    have hx1 : (x / a0) ^ 2 < 1 := by
      have : |x / a0| < 1 := by rw [abs_div, abs_of_pos ha0, div_lt_one ha0, abs_lt]; exact hx
      nlinarith [sq_abs (x / a0), abs_nonneg (x / a0)]
    have hslice : sliceY K' x = Icc (lam * x - b0 * Real.sqrt (1 - (x / a0) ^ 2))
        (lam * x + b0 * Real.sqrt (1 - (x / a0) ^ 2)) := by
      ext y; change (x, y) ∈ K' ↔ y ∈ Icc _ _; rw [hK'_eq]; simp only [mem_ofPred, mem_Icc]
      constructor
      · intro h
        have h1 : (|y - lam * x| / b0) ^ 2 ≤ 1 - (x / a0) ^ 2 := by
          rw [div_pow, sq_abs, ← div_pow]; linarith
        have h2 : |y - lam * x| / b0 ≤ Real.sqrt (1 - (x / a0) ^ 2) := by
          rw [← Real.sqrt_sq (div_nonneg (abs_nonneg _) hb0.le)]; exact Real.sqrt_le_sqrt h1
        have h3 := abs_le.mp ((div_le_iff₀ hb0).mp h2)
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        have h3 : |y - lam * x| / b0 ≤ Real.sqrt (1 - (x / a0) ^ 2) :=
          (div_le_iff₀ hb0).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
        have hsq := mul_self_le_mul_self (div_nonneg (abs_nonneg _) hb0.le) h3
        rw [Real.mul_self_sqrt (by linarith)] at hsq
        have hEq : (|y - lam * x| / b0) * (|y - lam * x| / b0) = ((y - lam * x) / b0) ^ 2 := by
          rw [← sq, div_pow, sq_abs, ← div_pow]
        linarith
    have hnn : 0 ≤ b0 * Real.sqrt (1 - (x / a0) ^ 2) := by positivity
    dsimp [topK]
    rw [hslice, csSup_Icc (by linarith)]
  have htopK'_diff : ∀ x ∈ Ioo (-a0) a0, DifferentiableAt ℝ (topK K') x := by
    intro x hx
    have hx1 : (x / a0) ^ 2 < 1 := by
      have : |x / a0| < 1 := by rw [abs_div, abs_of_pos ha0, div_lt_one ha0, abs_lt]; exact hx
      nlinarith [sq_abs (x / a0), abs_nonneg (x / a0)]
    have hdiff_rhs : DifferentiableAt ℝ (fun u => lam * u + b0 * Real.sqrt (1 - (u / a0) ^ 2)) x := by
      have h1 : HasDerivAt (fun u => 1 - (u / a0) ^ 2) (-(2 * x / a0 ^ 2)) x := by
        have hd : HasDerivAt (fun u => 1 - (u / a0) ^ 2) (0 - 2 * (x / a0) ^ (2 - 1) * (1 / a0)) x :=
          (hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).div_const a0).pow 2)
        rwa [show (0 : ℝ) - 2 * (x / a0) ^ (2 - 1) * (1 / a0) = -(2 * x / a0 ^ 2) by
          norm_num; ring] at hd
      have h2 := h1.sqrt (by linarith : 1 - (x / a0) ^ 2 ≠ 0)
      exact (((hasDerivAt_id x).const_mul lam).add (h2.const_mul b0)).differentiableAt
    refine hdiff_rhs.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
    exact htopK'_eq u hu
  obtain ⟨cx, cy, hK_trans⟩ := brunn_minkowski_eq_translate hK hvolK_eq htopK'_diff
  obtain ⟨a_ax, b_ax, c, s, hb_ax_pos, hba_le, hax_prod, hcs, hQ_axes⟩ :=
    diag_sheared_ellipse ha0 hb0 hab_eq2
  have ha_ax_pos : 0 < a_ax := lt_of_lt_of_le hb_ax_pos hba_le
  -- Since (2, 0) ∈ Q0Prod ⊆ K', we get a_ax >= 2 > 1 >= b_ax!
  have h20_K' : ((2 : ℝ), (0 : ℝ)) ∈ K' := hQK' (by simp [Q0Prod])
  rw [hK'_eq] at h20_K'
  simp only [mem_ofPred] at h20_K'
  rw [hQ_axes] at h20_K'
  have h4_le : 4 / a_ax ^ 2 ≤ 1 := by
    have hinv_le : 1 / a_ax ^ 2 ≤ 1 / b_ax ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hb_ax_pos) (sq_le_sq' (by linarith) hba_le)
    have hterm1 : (c * 2 + s * 0) ^ 2 / a_ax ^ 2 = 4 * c ^ 2 * (1 / a_ax ^ 2) := by ring
    have hterm2 : (-s * 2 + c * 0) ^ 2 / b_ax ^ 2 = 4 * s ^ 2 * (1 / b_ax ^ 2) := by ring
    rw [div_pow, div_pow, hterm1, hterm2] at h20_K'
    have hs_nn : 0 ≤ 4 * s ^ 2 := by positivity
    have hcomb : 4 * c ^ 2 * (1 / a_ax ^ 2) + 4 * s ^ 2 * (1 / a_ax ^ 2) ≤ 1 := by nlinarith
    have hfact : 4 * c ^ 2 * (1 / a_ax ^ 2) + 4 * s ^ 2 * (1 / a_ax ^ 2) =
        4 * (c ^ 2 + s ^ 2) / a_ax ^ 2 := by ring
    rw [hfact, hcs, mul_one] at hcomb
    exact hcomb
  have ha_ge2 : 2 ≤ a_ax := by
    have h4 : 4 ≤ a_ax ^ 2 := (div_le_one (sq_pos_of_pos ha_ax_pos)).mp h4_le
    nlinarith
  have hba_lt : b_ax < a_ax := by nlinarith
  refine ⟨a_ax, b_ax, cx, cy, c, s, hb_ax_pos, hba_lt, hcs, fun p => ?_⟩
  have hpK : p ∈ C ↔ toProd p ∈ K := by
    constructor
    · intro hp; exact ⟨p, hp, rfl⟩
    · rintro ⟨q, hq, hqp⟩
      have : q = p := planeLinEquiv.injective hqp
      rwa [← this]
  rw [hpK, hK_trans]
  change (∃ q ∈ K', q + (cx, cy) = toProd p) ↔ _
  rw [hK'_eq]
  simp only [mem_ofPred]
  constructor
  · rintro ⟨q, hq, hqp⟩
    have hx : q.1 = p 0 - cx := by have := congrArg Prod.fst hqp; dsimp [toProd] at this; linarith
    have hy : q.2 = p 1 - cy := by have := congrArg Prod.snd hqp; dsimp [toProd] at this; linarith
    rw [← hx, ← hy, ← hQ_axes]; exact hq
  · intro h
    refine ⟨(p 0 - cx, p 1 - cy), ?_, by ext <;> dsimp [toProd] <;> ring⟩
    rw [hQ_axes]; exact h

-- ============================================================
-- Section 6: Degree-16 polynomial obstruction for 3-ellipses
-- ============================================================

private lemma coeff_mul_of_natDegree_le {R : Type*} [CommSemiring R] {p q : R[X]} {m n : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (m, n)]
  · intro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hij' : i + j = m + n := hij
    have hne' : i ≠ m ∨ j ≠ n := by
      by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
    by_cases him : m < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp him), zero_mul]
    · have hjn : n < j := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hjn), mul_zero]
  · intro hnot
    exfalso
    exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)

private lemma not_filledThreeEllipse_of_noncircular_ellipse
    {Cset : Set Plane} {a b cx cy c s : ℝ}
    (hb : 0 < b) (hba : b < a) (hcs : c ^ 2 + s ^ 2 = 1)
    (hC_eq : ∀ p : Plane, p ∈ Cset ↔
      ((c * (p 0 - cx) + s * (p 1 - cy)) / a) ^ 2 +
      ((-s * (p 0 - cx) + c * (p 1 - cy)) / b) ^ 2 ≤ 1)
    (h3E : OMA.S_mo_408288.IsFilledThreeEllipse Cset) : False := by
  obtain ⟨foci, R, -, hR_pos, hC_foci⟩ := h3E
  have ha : 0 < a := lt_trans hb hba
  -- Orthogonal coordinate map Ψ : Plane → ℝ × ℝ and inverse Φ : ℝ × ℝ → Plane
  let Ψ : Plane → ℝ × ℝ := fun p =>
    (c * (p 0 - cx) + s * (p 1 - cy), -s * (p 0 - cx) + c * (p 1 - cy))
  let Φ : ℝ × ℝ → Plane := fun q =>
    mkP (cx + c * q.1 - s * q.2) (cy + s * q.1 + c * q.2)
  have hΨΦ : ∀ q : ℝ × ℝ, Ψ (Φ q) = q := by
    intro ⟨x, y⟩
    ext <;> dsimp [Ψ, Φ, mkP]
    · linear_combination x * hcs
    · linear_combination y * hcs
  have hdist_iso : ∀ p q : Plane,
      dist p q = Real.sqrt (((Ψ p).1 - (Ψ q).1) ^ 2 + ((Ψ p).2 - (Ψ q).2) ^ 2) := by
    intro p q
    have hp : p = mkP (p 0) (p 1) := by ext i; fin_cases i <;> rfl
    have hq : q = mkP (q 0) (q 1) := by ext i; fin_cases i <;> rfl
    conv_lhs => rw [hp, hq]
    rw [dist_mkP (p 0, p 1) (q 0, q 1)]
    congr 1
    dsimp [Ψ]
    have h1 : (c * (p 0 - cx) + s * (p 1 - cy) - (c * (q 0 - cx) + s * (q 1 - cy))) ^ 2 +
        (-s * (p 0 - cx) + c * (p 1 - cy) - (-s * (q 0 - cx) + c * (q 1 - cy))) ^ 2 =
        (c ^ 2 + s ^ 2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by ring
    rw [h1, hcs, one_mul]
  let f : Fin 3 → ℝ × ℝ := fun i => Ψ (foci i)
  have hiff_xy : ∀ x y : ℝ,
      (x / a) ^ 2 + (y / b) ^ 2 ≤ 1 ↔
        ∑ i : Fin 3, Real.sqrt ((x - (f i).1) ^ 2 + (y - (f i).2) ^ 2) ≤ R := by
    intro x y
    have h1 := hC_eq (Φ (x, y))
    have h2 : Φ (x, y) ∈ Cset ↔ ∑ i : Fin 3, dist (Φ (x, y)) (foci i) ≤ R := by
      rw [hC_foci]; rfl
    have hΨ_xy : Ψ (Φ (x, y)) = (x, y) := hΨΦ (x, y)
    have hlhs : ((c * ((Φ (x, y)) 0 - cx) + s * ((Φ (x, y)) 1 - cy)) / a) ^ 2 +
        ((-s * ((Φ (x, y)) 0 - cx) + c * ((Φ (x, y)) 1 - cy)) / b) ^ 2 =
        (x / a) ^ 2 + (y / b) ^ 2 := by
      have hfst : c * ((Φ (x, y)) 0 - cx) + s * ((Φ (x, y)) 1 - cy) = x := congrArg Prod.fst hΨ_xy
      have hsnd : -s * ((Φ (x, y)) 0 - cx) + c * ((Φ (x, y)) 1 - cy) = y := congrArg Prod.snd hΨ_xy
      rw [hfst, hsnd]
    rw [hlhs] at h1
    have hrhs : ∑ i : Fin 3, dist (Φ (x, y)) (foci i) =
        ∑ i : Fin 3, Real.sqrt ((x - (f i).1) ^ 2 + (y - (f i).2) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hdist_iso, hΨ_xy]
    rw [hrhs] at h2
    exact h1.symm.trans h2
  -- On the boundary (a cos t, b sin t), sum of distances equals R
  have hbdry : ∀ t : ℝ,
      ∑ i : Fin 3, Real.sqrt ((a * Real.cos t - (f i).1) ^ 2 + (b * Real.sin t - (f i).2) ^ 2) = R := by
    intro t
    have hle : ∑ i : Fin 3, Real.sqrt ((a * Real.cos t - (f i).1) ^ 2 + (b * Real.sin t - (f i).2) ^ 2) ≤ R := by
      refine (hiff_xy (a * Real.cos t) (b * Real.sin t)).mp ?_
      rw [mul_div_cancel_left₀ _ ha.ne', mul_div_cancel_left₀ _ hb.ne', Real.cos_sq_add_sin_sq]
    have hge : R ≤ ∑ i : Fin 3, Real.sqrt ((a * Real.cos t - (f i).1) ^ 2 + (b * Real.sin t - (f i).2) ^ 2) := by
      let g : ℝ → ℝ := fun r =>
        ∑ i : Fin 3, Real.sqrt ((r * (a * Real.cos t) - (f i).1) ^ 2 + (r * (b * Real.sin t) - (f i).2) ^ 2)
      have hg_cont : Continuous g := by dsimp [g]; fun_prop
      have hgt : ∀ r : ℝ, 1 < r → R < g r := by
        intro r hr
        by_contra hle'; push Not at hle'
        have hmem := (hiff_xy (r * (a * Real.cos t)) (r * (b * Real.sin t))).mpr hle'
        have hval : (r * (a * Real.cos t) / a) ^ 2 + (r * (b * Real.sin t) / b) ^ 2 = r ^ 2 := by
          have h1 : r * (a * Real.cos t) / a = r * Real.cos t := by field_simp [ha.ne']
          have h2 : r * (b * Real.sin t) / b = r * Real.sin t := by field_simp [hb.ne']
          rw [h1, h2, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
        rw [hval] at hmem
        nlinarith
      have ht0 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      have htend' : Tendsto (fun n : ℕ => g (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 (g 1)) :=
        hg_cont.continuousAt.tendsto.comp ht0
      have hle_lim : R ≤ g 1 :=
        ge_of_tendsto htend' (Eventually.of_forall fun n =>
          (hgt _ (lt_add_of_pos_right 1 (by positivity))).le)
      simpa [g] using hle_lim
    exact le_antisymm hle hge
  -- Construct degree-4 complex polynomials P_i and degree-1 Q_poly
  let P : Fin 3 → ℂ[X] := fun i =>
    (C (a : ℂ) * (X ^ 2 + 1) - C (2 * (f i).1 : ℂ) * X) ^ 2 -
    (C (b : ℂ) * (X ^ 2 - 1) - C (2 * (f i).2 : ℂ) * C Complex.I * X) ^ 2
  let Q_poly : ℂ[X] := C (2 * R : ℂ) * X
  let A_poly : ℂ[X] := Q_poly ^ 2 + P 0 - P 1 - P 2
  let B_poly : ℂ[X] := A_poly ^ 2 - C 4 * P 1 * P 2 - C 4 * Q_poly ^ 2 * P 0
  let F_poly : ℂ[X] := B_poly ^ 2 - C 64 * Q_poly ^ 2 * P 0 * P 1 * P 2
  -- Evaluate F_poly at z = exp(i * t) for any real t
  have hF_root : ∀ t : ℝ, F_poly.eval (Complex.exp (t * Complex.I)) = 0 := by
    intro t
    set z : ℂ := Complex.exp (t * Complex.I)
    have hcos : 2 * z * (Real.cos t : ℂ) = z ^ 2 + 1 := by
      have hzinv : z⁻¹ = Complex.exp (-(t * Complex.I)) := (Complex.exp_neg _).symm
      have hc : (Real.cos t : ℂ) = (z + z⁻¹) / 2 := by
        rw [hzinv, Complex.ofReal_cos, Complex.cos, neg_mul]
      have hzne : z ≠ 0 := Complex.exp_ne_zero _
      rw [hc]; field_simp [hzne]
    have hsin : 2 * z * (Real.sin t : ℂ) = -Complex.I * (z ^ 2 - 1) := by
      have hzinv : z⁻¹ = Complex.exp (-(t * Complex.I)) := (Complex.exp_neg _).symm
      have hs : (Real.sin t : ℂ) = (z - z⁻¹) / (2 * Complex.I) := by
        rw [Complex.ofReal_sin, Complex.sin, neg_mul]
        change (Complex.exp (-(↑t * Complex.I)) - z) * Complex.I / 2 = (z - z⁻¹) / (2 * Complex.I)
        rw [← hzinv]
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        field_simp [hI]; rw [Complex.I_sq]; ring
      have hzne : z ≠ 0 := Complex.exp_ne_zero _
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      rw [hs]; field_simp [hzne, hI]; rw [Complex.I_sq]; ring
    let d : Fin 3 → ℂ := fun i =>
      (Real.sqrt ((a * Real.cos t - (f i).1) ^ 2 + (b * Real.sin t - (f i).2) ^ 2) : ℂ)
    have hsum_d : d 0 + d 1 + d 2 = (R : ℂ) := by
      have h := congrArg (Complex.ofReal) (hbdry t)
      simp only [Fin.sum_univ_three, Complex.ofReal_add] at h
      exact h
    have hP_eval : ∀ i : Fin 3, (P i).eval z = (2 * z * d i) ^ 2 := by
      intro i
      have hd_sq : d i ^ 2 = ((a * Real.cos t - (f i).1) ^ 2 + (b * Real.sin t - (f i).2) ^ 2 : ℝ) := by
        dsimp [d]
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      rw [mul_pow, hd_sq]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Complex.ofReal_add,
        Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_mul]
      have h1 : (a : ℂ) * (z ^ 2 + 1) - (2 * (f i).1 : ℂ) * z =
          2 * z * ((a : ℂ) * (Real.cos t : ℂ) - ((f i).1 : ℂ)) := by
        rw [← hcos]; ring
      have h2 : (b : ℂ) * (z ^ 2 - 1) - (2 * (f i).2 : ℂ) * Complex.I * z =
          Complex.I * (2 * z * ((b : ℂ) * (Real.sin t : ℂ) - ((f i).2 : ℂ))) := by
        have hsin' : (b : ℂ) * (z ^ 2 - 1) = Complex.I * (2 * z * ((b : ℂ) * (Real.sin t : ℂ))) := by
          have : Complex.I * (2 * z * (Real.sin t : ℂ)) = z ^ 2 - 1 := by
            rw [hsin]; linear_combination - (z ^ 2 - 1) * Complex.I_sq
          calc (b : ℂ) * (z ^ 2 - 1) = (b : ℂ) * (Complex.I * (2 * z * (Real.sin t : ℂ))) := by rw [this]
            _ = Complex.I * (2 * z * ((b : ℂ) * (Real.sin t : ℂ))) := by ring
        rw [hsin']; ring
      rw [h1, h2, mul_pow Complex.I, Complex.I_sq]
      ring
    have hQ_eval : Q_poly.eval z = 2 * z * (R : ℂ) := by
      simp [Q_poly]; ring
    simp only [F_poly, B_poly, A_poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_C, hP_eval, hQ_eval]
    rw [← hsum_d]
    ring
  -- Since exp(i * t) is injective on (0, 1), F_poly has infinitely many roots, so F_poly = 0
  have hF_zero : F_poly = 0 := by
    by_contra hne
    have hfin : (Set.range (fun n : ℕ => Complex.exp (((1 / ((n : ℝ) + 2)) : ℝ) * Complex.I))).Infinite := by
      refine Set.infinite_range_of_injective ?_
      intro m n hmn
      rw [Complex.exp_eq_exp_iff_exists_int] at hmn
      obtain ⟨k, hk⟩ := hmn
      have him := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.add_im, Complex.intCast_im, Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at him
      have him' : (1 : ℝ) / ((m : ℝ) + 2) = 1 / ((n : ℝ) + 2) + (k : ℝ) * (2 * Real.pi) := by linarith
      have hm_lt : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have hn_lt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
      have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hk0 : k = 0 := by
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        by_contra hkn
        rcases lt_or_gt_of_ne hkn with hlt | hgt
        · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          nlinarith
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
          nlinarith
      rw [hk0] at him'
      simp only [Int.cast_zero, zero_mul, add_zero, one_div, inv_inj] at him'
      exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
    have hsub : Set.range (fun n : ℕ => Complex.exp (((1 / ((n : ℝ) + 2)) : ℝ) * Complex.I)) ⊆
        (F_poly.roots.toFinset : Set ℂ) := by
      rintro _ ⟨n, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      exact hF_root _
    exact hfin ((F_poly.roots.toFinset.finite_toSet).subset hsub)
  -- Compute F_poly.coeff 16 = 9 * (a^2 - b^2)^4 ≠ 0
  have hP_deg : ∀ i : Fin 3, (P i).natDegree ≤ 4 ∧ (P i).coeff 4 = (a ^ 2 - b ^ 2 : ℂ) := by
    intro i
    have hP_exp : P i = C ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) * X ^ 4 +
        C (-4 * (a : ℂ) * ((f i).1 : ℂ) + 4 * (b : ℂ) * ((f i).2 : ℂ) * Complex.I) * X ^ 3 +
        C (2 * (a : ℂ) ^ 2 + 4 * ((f i).1 : ℂ) ^ 2 + 2 * (b : ℂ) ^ 2 + 4 * ((f i).2 : ℂ) ^ 2) * X ^ 2 +
        C (-4 * (a : ℂ) * ((f i).1 : ℂ) - 4 * (b : ℂ) * ((f i).2 : ℂ) * Complex.I) * X +
        C ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) := by
      dsimp [P]
      have hI2 : (C Complex.I : ℂ[X]) ^ 2 = -1 := by rw [← C_pow, Complex.I_sq, map_neg, map_one]
      have hC : ∀ u v : ℂ, C (u + v) = C u + C v := map_add C
      have hCm : ∀ u v : ℂ, C (u * v) = C u * C v := map_mul C
      have hCs : ∀ u v : ℂ, C (u - v) = C u - C v := map_sub C
      have hCn : ∀ u : ℂ, C (-u) = -C u := map_neg C
      have hCp : ∀ (u : ℂ) (k : ℕ), C (u ^ k) = C u ^ k := fun u k => map_pow C u k
      simp only [hC, hCm, hCs, hCn, hCp, map_ofNat]
      linear_combination -(4 * C ((f i).2 : ℂ) ^ 2 * X ^ 2) * hI2
    rw [hP_exp]
    refine ⟨?_, ?_⟩
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; norm_num)))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; norm_num)))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; norm_num)))
      exact le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow])
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
  have hQ_deg : Q_poly.natDegree ≤ 1 := by
    dsimp [Q_poly]; exact le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
  have hQ2_deg : (Q_poly ^ 2).natDegree ≤ 2 := by
    calc (Q_poly ^ 2).natDegree ≤ 2 * Q_poly.natDegree := Polynomial.natDegree_pow_le
      _ ≤ 2 := by omega
  have hA_deg : A_poly.natDegree ≤ 4 := by
    dsimp [A_poly]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (hP_deg 2).1)
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (hP_deg 1).1)
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) (hP_deg 0).1)
  have hA_c4 : A_poly.coeff 4 = -((a : ℂ) ^ 2 - (b : ℂ) ^ 2) := by
    dsimp [A_poly]
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Q_poly ^ 2).natDegree < 4),
      (hP_deg 0).2, (hP_deg 1).2, (hP_deg 2).2]
    ring
  have hA2_deg : (A_poly ^ 2).natDegree ≤ 8 := by
    calc (A_poly ^ 2).natDegree ≤ 2 * A_poly.natDegree := Polynomial.natDegree_pow_le
      _ ≤ 8 := by omega
  have hA2_c8 : (A_poly ^ 2).coeff 8 = ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) ^ 2 := by
    rw [sq, coeff_mul_of_natDegree_le hA_deg hA_deg, hA_c4]; ring
  have h4P1P2_deg : (C 4 * P 1 * P 2).natDegree ≤ 8 := by
    have h1 : (C (4 : ℂ) * P 1).natDegree ≤ 4 :=
      le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, zero_add]; exact (hP_deg 1).1)
    exact le_trans Polynomial.natDegree_mul_le (by have := (hP_deg 2).1; omega)
  have h4P1P2_c8 : (C 4 * P 1 * P 2).coeff 8 = 4 * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) ^ 2 := by
    have h1 : (C (4 : ℂ) * P 1).natDegree ≤ 4 :=
      le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, zero_add]; exact (hP_deg 1).1)
    rw [coeff_mul_of_natDegree_le h1 (hP_deg 2).1, Polynomial.coeff_C_mul, (hP_deg 1).2, (hP_deg 2).2]
    ring
  have h4Q2P0_deg : (C 4 * Q_poly ^ 2 * P 0).natDegree ≤ 6 := by
    have h1 : (C (4 : ℂ) * Q_poly ^ 2).natDegree ≤ 2 :=
      le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, zero_add]; exact hQ2_deg)
    exact le_trans Polynomial.natDegree_mul_le (by have := (hP_deg 0).1; omega)
  have hB_deg : B_poly.natDegree ≤ 8 := by
    dsimp [B_poly]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by omega))
    exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hA2_deg h4P1P2_deg)
  have hB_c8 : B_poly.coeff 8 = -3 * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) ^ 2 := by
    dsimp [B_poly]
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hA2_c8, h4P1P2_c8,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (C 4 * Q_poly ^ 2 * P 0).natDegree < 8)]
    ring
  have hB2_c16 : (B_poly ^ 2).coeff 16 = 9 * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) ^ 4 := by
    rw [sq, coeff_mul_of_natDegree_le hB_deg hB_deg, hB_c8]; ring
  have htail_deg : (C 64 * Q_poly ^ 2 * P 0 * P 1 * P 2).natDegree ≤ 14 := by
    have h1 : (C (64 : ℂ) * Q_poly ^ 2).natDegree ≤ 2 :=
      le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, zero_add]; exact hQ2_deg)
    have h2 : (C (64 : ℂ) * Q_poly ^ 2 * P 0).natDegree ≤ 6 := le_trans Polynomial.natDegree_mul_le (by have := (hP_deg 0).1; omega)
    have h3 : (C (64 : ℂ) * Q_poly ^ 2 * P 0 * P 1).natDegree ≤ 10 := le_trans Polynomial.natDegree_mul_le (by have := (hP_deg 1).1; omega)
    exact le_trans Polynomial.natDegree_mul_le (by have := (hP_deg 2).1; omega)
  have hF_c16 : F_poly.coeff 16 = 9 * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) ^ 4 := by
    dsimp [F_poly]
    rw [Polynomial.coeff_sub, hB2_c16,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (C 64 * Q_poly ^ 2 * P 0 * P 1 * P 2).natDegree < 16),
      sub_zero]
  rw [hF_zero, Polynomial.coeff_zero] at hF_c16
  have hab_ne : ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) ≠ 0 := by
    intro h0
    have hre : a ^ 2 - b ^ 2 = 0 := by exact_mod_cast h0
    nlinarith
  have h9ne : (9 : ℂ) * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) ^ 4 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 4 hab_ne)
  exact h9ne hF_c16.symm

end MO408288Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408288.main) := by
  intro h
  obtain ⟨C, hAdm, h3E, hmax⟩ := h MO408288Disproof.Q0 MO408288Disproof.isConvexQuadrilateral_Q0
  obtain ⟨a_ax, b_ax, cx, cy, c, s, hb, hba, hcs, hC_eq⟩ :=
    MO408288Disproof.admissible_max_is_noncircular_ellipse hAdm hmax
  exact MO408288Disproof.not_filledThreeEllipse_of_noncircular_ellipse hb hba hcs hC_eq h3E
