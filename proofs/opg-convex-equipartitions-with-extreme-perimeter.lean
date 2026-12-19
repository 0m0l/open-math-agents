import OMAStatements.S_opg_convex_equipartitions_with_extreme_perimeter
import Mathlib

namespace Nandakumar

open OMA.S_opg_convex_equipartitions_with_extreme_perimeter Set MeasureTheory
open scoped BigOperators

/-- Oriented 2D determinant (cross product) on Plane = EuclideanSpace R (Fin 2). -/
def cross2 (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

lemma cross2_self (u : Plane) : cross2 u u = 0 := by
  simp [cross2]; ring

lemma cross2_antisymm (u v : Plane) : cross2 u v = -cross2 v u := by
  simp [cross2]; ring

lemma cross2_add_left (u v w : Plane) : cross2 (u + v) w = cross2 u w + cross2 v w := by
  simp [cross2]; ring

lemma cross2_add_right (u v w : Plane) : cross2 u (v + w) = cross2 u v + cross2 u w := by
  simp [cross2]; ring

lemma cross2_sub_left (u v w : Plane) : cross2 (u - v) w = cross2 u w - cross2 v w := by
  simp [cross2]; ring

lemma cross2_sub_right (u v w : Plane) : cross2 u (v - w) = cross2 u v - cross2 u w := by
  simp [cross2]; ring

lemma cross2_smul_left (c : ℝ) (u v : Plane) : cross2 (c • u) v = c * cross2 u v := by
  simp [cross2]; ring

lemma cross2_smul_right (c : ℝ) (u v : Plane) : cross2 u (c • v) = c * cross2 u v := by
  simp [cross2]; ring

lemma inner_plane_eq (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

lemma norm_sq_plane_eq (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_plane_eq]
  ring

lemma norm_sq_lincomb (B C' : Plane) (x y : ℝ) :
    ‖x • B + y • C'‖ ^ 2 = x ^ 2 * ‖B‖ ^ 2 + 2 * x * y * inner ℝ B C' + y ^ 2 * ‖C'‖ ^ 2 := by
  rw [norm_sq_plane_eq, norm_sq_plane_eq, norm_sq_plane_eq, inner_plane_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma inner_from_norms (B C' : Plane) :
    2 * inner ℝ B C' = ‖B‖ ^ 2 + ‖C'‖ ^ 2 - ‖B - C'‖ ^ 2 := by
  have h := norm_sq_lincomb B C' 1 (-1)
  have h1 : (1 : ℝ) • B + (-1 : ℝ) • C' = B - C' := by simp [sub_eq_add_neg]
  rw [h1] at h
  linarith

lemma cross2_sq_add_inner_sq (u v : Plane) :
    cross2 u v ^ 2 + inner ℝ u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [cross2, inner_plane_eq, norm_sq_plane_eq, norm_sq_plane_eq]
  ring

/-- Reduced metric squared norm: x^2 + x*y + k^2 * y^2 (corresponding to B.C = 1/2). -/
def normSqK (k x y : ℝ) : ℝ := x ^ 2 + x * y + k ^ 2 * y ^ 2

noncomputable def normK (k x y : ℝ) : ℝ := Real.sqrt (normSqK k x y)

lemma normSqK_nonneg {k : ℝ} (hk : 1 / 2 ≤ k) (x y : ℝ) : 0 ≤ normSqK k x y := by
  have hk2 : 0 ≤ k ^ 2 - 1 / 4 := by nlinarith
  have hdecomp : normSqK k x y = (x + y / 2) ^ 2 + (k ^ 2 - 1 / 4) * y ^ 2 := by
    unfold normSqK; ring
  rw [hdecomp]
  positivity

lemma normK_nonneg (k x y : ℝ) : 0 ≤ normK k x y :=
  Real.sqrt_nonneg _

lemma normK_sq {k : ℝ} (hk : 1 / 2 ≤ k) (x y : ℝ) : normK k x y ^ 2 = normSqK k x y :=
  Real.sq_sqrt (normSqK_nonneg hk x y)

lemma normK_neg (k x y : ℝ) : normK k (-x) (-y) = normK k x y := by
  unfold normK normSqK
  congr 1
  ring

/-- Equal-area and convexity bounds extracted from an interior Y-fan and boundary V-fan at O = 0.
Vectors B, C' are the other two original endpoints shifted by -O; p = b*B + g*C';
r0 = z1*B + w1*C'; r1 = z2*B + w2*C'. -/
structure FanBounds (B C' : Plane) (a b g s z1 w1 z2 w2 : ℝ) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  hg : 0 ≤ g
  habg : a + b + g = 1
  ha_lt : a < 1
  hb_lt : b < 1
  hg_lt : g < 1
  hs_a : a ≤ s
  hs_b : b ≤ s
  hs_g : g ≤ s
  hz1 : 0 ≤ z1
  hw1 : 0 ≤ w1
  hzw1 : 1 ≤ z1 + w1
  hw1_le : w1 ≤ g
  harea1_u : g ≤ w1 * (z1 + g)
  harea1_v : s + b ≤ z1 * (w1 + s + b)
  hz2 : 0 ≤ z2
  hw2 : 0 ≤ w2
  hzw2 : 1 ≤ z2 + w2
  hz2_le : z2 ≤ b
  harea2_u : b ≤ z2 * (w2 + b)
  harea2_v : s + g ≤ w2 * (z2 + s + g)

/-- Swapping B and C' preserves FanBounds by swapping (b, g) and (z1, w1) <-> (w2, z2). -/
lemma FanBounds.swap {B C' : Plane} {a b g s z1 w1 z2 w2 : ℝ}
    (h : FanBounds B C' a b g s z1 w1 z2 w2) :
    FanBounds C' B a g b s w2 z2 w1 z1 where
  ha := h.ha
  hb := h.hg
  hg := h.hb
  habg := by linarith [h.habg]
  ha_lt := h.ha_lt
  hb_lt := h.hg_lt
  hg_lt := h.hb_lt
  hs_a := h.hs_a
  hs_b := h.hs_g
  hs_g := h.hs_b
  hz1 := h.hw2
  hw1 := h.hz2
  hzw1 := by linarith [h.hzw2]
  hw1_le := h.hz2_le
  harea1_u := h.harea2_u
  harea1_v := h.harea2_v
  hz2 := h.hw1
  hw2 := h.hz1
  hzw2 := by linarith [h.hzw1]
  hz2_le := h.hw1_le
  harea2_u := h.harea1_u
  harea2_v := h.harea1_v

/-- Analytic region 4.1: b + g <= 1/5. -/
def InAnalytic41 (b g : ℝ) : Prop :=
  0 < b ∧ 0 < g ∧ b + g ≤ 1 / 5

/-- Analytic region 4.2 (widened cleanly to u <= 1/32, t in [1/6, 17/32]):
either near side OC (b <= 1/32, g in [1/6, 17/32]) or near side OB (g <= 1/32, b in [1/6, 17/32], k >= 7/8). -/
def InAnalytic42 (b g k : ℝ) : Prop :=
  (0 < b ∧ b ≤ 1 / 32 ∧ 1 / 6 ≤ g ∧ g ≤ 17 / 32) ∨
  (0 < g ∧ g ≤ 1 / 32 ∧ 1 / 6 ≤ b ∧ b ≤ 17 / 32 ∧ 7 / 8 ≤ k)

end Nandakumar

namespace Nandakumar.Part1

open OMA.S_opg_convex_equipartitions_with_extreme_perimeter Nandakumar Set MeasureTheory
open scoped BigOperators Topology Pointwise

lemma hausdorff_segment (a b : Plane) :
    Measure.hausdorffMeasure 1 (segment ℝ a b) = ENNReal.ofReal (dist a b) := by
  rw [hausdorffMeasure_segment, edist_dist]

/- Parametrize the boundary by dividing each unit direction by its convex gauge. -/
set_option maxHeartbeats 800000 in
private lemma centered_boundary {D : Set Plane} (hc : Convex ℝ D)
    (hD : IsCompact D) (h0 : D ∈ 𝓝 0) :
    Measure.hausdorffMeasure 1 (frontier D) < ⊤ := by
  let e := Complex.orthonormalBasisOneI.repr
  let u := fun t : ℝ => e (Complex.exp (t * Complex.I))
  have hu (t : ℝ) : ‖u t‖ = 1 := by simp [u, e, Complex.norm_exp]
  have hs : ContDiff ℝ 1 u := by
    dsimp [u]
    exact e.toContinuousLinearEquiv.contDiff.comp
      (Complex.contDiff_exp.comp
        (Complex.ofRealCLM.contDiff.mul contDiff_const))
  obtain ⟨K, hK⟩ := hc.lipschitz_gauge h0
  let g := fun t : ℝ => (gauge D (u t), u t)
  have hg : LocallyLipschitz g :=
    (hK.locallyLipschitz.comp hs.locallyLipschitz).prodMk hs.locallyLipschitz
  let f := fun t : ℝ => (gauge D (u t))⁻¹ • u t
  have hf : LocallyLipschitz f := by
    intro x
    have hu0 : u x ≠ 0 := by intro h; simpa [h] using hu x
    have hn := ((gauge_pos (absorbent_nhds_zero h0) (hD.isVonNBounded ℝ)).2 hu0).ne'
    have hdiff : ContDiffAt ℝ 1 (fun z : ℝ × Plane => z.1⁻¹ • z.2) (g x) :=
      (contDiffAt_fst.inv hn).smul contDiffAt_snd
    obtain ⟨A, s, hsn, hA⟩ := hdiff.exists_lipschitzOnWith
    obtain ⟨B, t, htn, hB⟩ := hg x
    refine ⟨A * B, t ∩ g ⁻¹' s, Filter.inter_mem htn (hg.continuous.continuousAt hsn), ?_⟩
    intro a ha b hb
    calc
      edist (f a) (f b) ≤ ↑A * edist (g a) (g b) := @hA (g a) ha.2 (g b) hb.2
      _ ≤ ↑A * (↑B * edist a b) := mul_le_mul_right (@hB a ha.1 b hb.1) _
      _ = _ := by rw [← mul_assoc, ENNReal.coe_mul]
  let I := Icc (-Real.pi) Real.pi
  have hI : IsCompact I := isCompact_Icc
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hI
    hf.locallyLipschitzOn
  have hcov : frontier D ⊆ f '' I := by
    intro y hy
    have hgy := (gauge_eq_one_iff_mem_frontier hc h0).2 hy
    have hy0 : y ≠ 0 := by rintro rfl; simp at hgy
    have hny := norm_pos_iff.mpr hy0
    let v := ‖y‖⁻¹ • y
    have hv : ‖v‖ = 1 := by simp [v, norm_smul, hny.ne']
    have hv' : e.symm v ∈ Metric.sphere 0 1 := by simpa using hv
    rw [← Complex.image_exp_Ioc_eq_sphere] at hv'
    obtain ⟨t, ht, ht'⟩ := hv'
    have hut : u t = v := by simpa [u] using congrArg e ht'
    refine ⟨t, ⟨ht.1.le, ht.2⟩, ?_⟩
    simp [f, hut, v, gauge_smul_of_nonneg (inv_nonneg.mpr hny.le), hgy,
      smul_smul, hny.ne']
  refine (measure_mono hcov).trans_lt ((hL.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1)).trans_lt ?_)
  simp only [I, hausdorffMeasure_real, Real.volume_Icc, ENNReal.rpow_one]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

lemma hausdorff_frontier_lt_top {C : Set Plane} (hcomp : IsCompact C) (hconv : Convex ℝ C)
    (hint : (interior C).Nonempty) : Measure.hausdorffMeasure 1 (frontier C) < ⊤ := by
  obtain ⟨x, hx⟩ := hint
  let D := -x +ᵥ C
  have hD : D ∈ 𝓝 0 := by
    simpa [D, ← mem_interior_iff_mem_nhds, interior_vadd, mem_vadd_set_iff_neg_vadd_mem] using hx
  have h := centered_boundary (hconv.vadd (-x)) (hcomp.vadd (-x)) hD
  rw [frontier, closure_vadd, interior_vadd, ← vadd_set_sdiff] at h
  convert h using 1
  exact ((isometry_add_left (-x)).hausdorffMeasure_image (Or.inl (by norm_num)) (frontier C)).symm

private lemma cut_unique {m : ℕ} {C : Set Plane} {p x : Plane} {q : Fin m → Plane}
    {P : Fin 3 → Set Plane} (hc : Cuts C p q P) (hx : x ≠ p) {i j : Fin m}
    (hi : x ∈ segment ℝ p (q i)) (hj : x ∈ segment ℝ p (q j)) : i = j := by
  by_contra hn
  have H (a b : Fin m) (hab : a ≠ b) (hw : Wbtw ℝ p (q a) (q b)) : False :=
    (hc.2.1 a).1.2 ((hc.2.1 b).2.2 <|
      mem_openSegment_of_ne_left_right (hc.2.1 a).2.1.symm
        (fun h => hab (hc.1 h.symm)) hw.mem_segment)
  have h := (mem_segment_iff_wbtw.mp hi).sameRay_vsub_left.symm.trans
    (mem_segment_iff_wbtw.mp hj).sameRay_vsub_left (fun h => False.elim (hx (vsub_eq_zero_iff_eq.mp h)))
  rcases wbtw_total_of_sameRay_vsub_left h with h | h
  · exact H i j hn h
  · exact H j i (Ne.symm hn) h

private lemma piece_regular {C : Set Plane} {P : Fin 3 → Set Plane}
    (he : Equipartition C P) (hC : (interior C).Nonempty) (i : Fin 3) :
    closure (interior (P i)) = P i := by
  obtain ⟨hk, hc, hv⟩ := he.2.1 i
  have hp := Measure.measure_pos_of_nonempty_interior volume hC
  have hi : (interior (P i)).Nonempty := by
    by_contra hn
    have hz := hc.addHaar_frontier volume
    rw [frontier, not_nonempty_iff_eq_empty.mp hn, sdiff_empty, hk.isClosed.closure_eq, hv] at hz
    exact (ENNReal.div_pos hp.ne' (by norm_num)).ne' hz
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hi, hk.isClosed.closure_eq]

private lemma piece_sub {C : Set Plane} {P : Fin 3 → Set Plane}
    (he : Equipartition C P) (i : Fin 3) : P i ⊆ C :=
  he.1 ▸ subset_iUnion P i

private lemma covered {C : Set Plane} {P : Fin 3 → Set Plane}
    (he : Equipartition C P) {x : Plane} (hx : x ∈ C) : ∃ i, x ∈ P i :=
  mem_iUnion.mp (he.1.symm ▸ hx)

private lemma one_piece {C S : Set Plane} {P : Fin 3 → Set Plane}
    (he : Equipartition C P) (hs : IsPreconnected S)
    (hcov : ∀ x ∈ S, ∃ i, x ∈ interior (P i)) :
    ∃ i, S ⊆ interior (P i) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, empty_subset _⟩
  obtain ⟨i, hi⟩ := hcov x hx
  let T := ⋃ j : {j : Fin 3 // j ≠ i}, interior (P j)
  have hd : Disjoint (interior (P i)) T := disjoint_iUnion_right.mpr fun j => he.2.2 j.2.symm
  have hU : S ⊆ interior (P i) ∪ T := by
    intro y hy
    obtain ⟨j, hj⟩ := hcov y hy
    by_cases h : j = i
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,h⟩, hj⟩)
  refine ⟨i, (hs.subset_or_subset isOpen_interior (isOpen_iUnion fun _ => isOpen_interior)
    hd hU).resolve_right (fun h => hd.le_bot ⟨hi, h hx⟩)⟩

private lemma interior_cover_off_cuts {m : ℕ} {C : Set Plane} {p x : Plane}
    {q : Fin m → Plane} {P : Fin 3 → Set Plane} (he : Equipartition C P)
    (hc : Cuts C p q P) (hx : x ∈ interior C) (hoff : ∀ i, x ∉ segment ℝ p (q i)) :
    ∃ i, x ∈ interior (P i) := by
  obtain ⟨i, hi⟩ := covered he (interior_subset hx)
  refine ⟨i, Classical.byContradiction fun hn => ?_⟩
  have h : x ∈ interior C ∩ ⋃ j, frontier (P j) :=
    ⟨hx, mem_iUnion.mpr ⟨i, (mem_frontier_iff_notMem_interior hi).2 hn⟩⟩
  rw [hc.2.2] at h
  obtain ⟨j,hj⟩ := mem_iUnion.mp h.2
  exact hoff j hj

private lemma avoiding_ball {ι : Type*} [Finite ι] (s : ι → Set Plane)
    (h : ∀ i, IsClosed (s i)) {x : Plane} (hx : ∀ i, x ∉ s i) :
    ∃ d > 0, ∀ y ∈ Metric.ball x d, ∀ i, y ∉ s i := by
  have ho := (isClosed_iUnion_of_finite h).isOpen_compl
  obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.mp ho x (by simpa using hx)
  exact ⟨d, hd, fun y hy i hi => hsub hy (mem_iUnion.mpr ⟨i, hi⟩)⟩

private lemma piece_meets {C : Set Plane} {P : Fin 3 → Set Plane}
    (he : Equipartition C P) (hi : (interior C).Nonempty)
    {x : Plane} {d : ℝ} (hd : 0 < d) {i : Fin 3} (hx : x ∈ P i) :
    (Metric.ball x d ∩ interior (P i)).Nonempty := by
  rw [← piece_regular he hi i] at hx
  exact mem_closure_iff_nhds.mp hx _ (Metric.ball_mem_nhds _ hd)

private lemma closed_seg (p z : Plane) : IsClosed (segment ℝ p z) := by
  rw [segment_eq_image_lineMap]
  exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed

private lemma outer_unique {m : ℕ} {C : Set Plane} {p x : Plane}
    {q : Fin m → Plane} {P : Fin 3 → Set Plane} (he : Equipartition C P)
    (hc : Cuts C p q P) (hconv : Convex ℝ C) (hi : (interior C).Nonempty)
    (hoff : ∀ i, x ∉ segment ℝ p (q i)) : ∃ j, ∀ i, x ∈ P i → i = j := by
  obtain ⟨d,hd,h⟩ := avoiding_ball (fun i => segment ℝ p (q i))
    (fun i => closed_seg p (q i)) hoff
  let S := Metric.ball x d ∩ interior C
  have hS : Convex ℝ S := (convex_ball _ _).inter hconv.interior
  obtain ⟨j, hj⟩ := one_piece he hS.isPreconnected fun y hy =>
    interior_cover_off_cuts he hc hy.2 (h y hy.1)
  refine ⟨j, fun i hxi => Classical.byContradiction fun hn => ?_⟩
  obtain ⟨y,hy,hy'⟩ := piece_meets he hi hd hxi
  exact (he.2.2 hn).le_bot ⟨hy', hj ⟨hy, interior_mono (piece_sub he i) hy'⟩⟩

private lemma cut_form {p z : Plane} (hz : z ≠ p) :
    ∃ L : Plane →L[ℝ] ℝ, Function.Surjective L ∧ L z = L p := by
  let L : Plane →L[ℝ] ℝ :=
    (z 0 - p 0) • EuclideanSpace.proj 1 - (z 1 - p 1) • EuclideanSpace.proj 0
  have hL (v : Plane) : L v = (z 0 - p 0) * v 1 - (z 1 - p 1) * v 0 := rfl
  refine ⟨L, ?_, by rw [hL, hL]; ring⟩
  apply surjective_of_nonzero_of_finrank_eq_one (K := ℝ) (f := L.toLinearMap) (by simp)
  intro h
  have hzero (v : Plane) : L v = 0 := DFunLike.congr_fun h v
  have h0 := hzero (EuclideanSpace.single 1 1)
  have h1 := hzero (EuclideanSpace.single 0 1)
  simp [hL] at h0 h1
  apply hz
  ext i
  fin_cases i
  · exact sub_eq_zero.mp h0
  · exact (sub_eq_zero.mp h1).symm

/- In a disk meeting just one cut, each open half of the disk inside the body
belongs to a single piece. Every incident piece has interior points on some side. -/
private lemma inner_two {m : ℕ} {C : Set Plane} {p x : Plane}
    {q : Fin m → Plane} {P : Fin 3 → Set Plane} (he : Equipartition C P)
    (hc : Cuts C p q P) (hconv : Convex ℝ C) (hi : (interior C).Nonempty)
    (hx : x ≠ p) {k : Fin m} (hk : x ∈ segment ℝ p (q k)) :
    ∃ a b : Fin 3, ∀ i, x ∈ P i → i = a ∨ i = b := by
  obtain ⟨d,hd,h⟩ := avoiding_ball (fun j : {j : Fin m // j ≠ k} => segment ℝ p (q j))
    (fun j => closed_seg p (q j)) (fun j hj => j.2 (cut_unique hc hx hj hk))
  obtain ⟨L, hs, hL⟩ := cut_form (hc.2.1 k).2.1
  have hseg : segment ℝ p (q k) ⊆ {y | L y = L p} :=
    (convex_hyperplane L.toLinearMap.isLinear _).segment_subset rfl hL
  let S := Metric.ball x d ∩ interior C
  have hS : Convex ℝ S := (convex_ball _ _).inter hconv.interior
  have hcov (y : Plane) (hy : y ∈ S) (hy' : L y ≠ L p) : ∃ j, y ∈ interior (P j) := by
    refine interior_cover_off_cuts he hc hy.2 fun j hj => ?_
    by_cases hjk : j = k
    · exact hy' (hseg (hjk ▸ hj))
    · exact h y hy.1 ⟨j,hjk⟩ hj
  obtain ⟨a, ha⟩ := one_piece he
    (hS.inter (convex_halfSpace_lt L.toLinearMap.isLinear (L p))).isPreconnected
    (fun y hy => hcov y hy.1 (ne_of_lt hy.2))
  obtain ⟨b, hb⟩ := one_piece he
    (hS.inter (convex_halfSpace_gt L.toLinearMap.isLinear (L p))).isPreconnected
    (fun y hy => hcov y hy.1 (ne_of_gt hy.2))
  refine ⟨a,b, fun i hxi => ?_⟩
  have hden := (dense_compl_singleton (L p)).preimage (L.isOpenMap hs)
  obtain ⟨y, ⟨hy, hiy⟩, hny⟩ := hden.inter_open_nonempty _
    (Metric.isOpen_ball.inter isOpen_interior) (piece_meets he hi hd hxi)
  have hys : y ∈ S := ⟨hy, interior_mono (piece_sub he i) hiy⟩
  rcases lt_or_gt_of_ne (show L y ≠ L p from hny) with hlt | hgt
  · exact Or.inl (Classical.byContradiction fun hn => (he.2.2 hn).le_bot ⟨hiy,ha ⟨hys,hlt⟩⟩)
  · exact Or.inr (Classical.byContradiction fun hn => (he.2.2 hn).le_bot ⟨hiy,hb ⟨hys,hgt⟩⟩)

private lemma two_frontiers {C : Set Plane} {P : Fin 3 → Set Plane} (he : Equipartition C P)
    {x : Plane} (hx : x ∈ interior C) {i : Fin 3} (hi : x ∈ frontier (P i)) :
    ∃ j, j ≠ i ∧ x ∈ frontier (P j) := by
  have hfound : ∃ j, j ≠ i ∧ x ∈ P j := by
    by_contra! h
    obtain ⟨d,hd,ha⟩ := avoiding_ball (fun j : {j : Fin 3 // j ≠ i} => P j)
      (fun j => (he.2.1 j).1.isClosed) (fun j => h j j.2)
    apply hi.2
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (Filter.inter_mem (Metric.ball_mem_nhds _ hd) (mem_interior_iff_mem_nhds.mp hx)) ?_)
    rintro y ⟨hy, hyC⟩
    obtain ⟨j, hj⟩ := covered he hyC
    by_cases heq : j = i
    · exact heq ▸ hj
    · exact (ha y hy ⟨j,heq⟩ hj).elim
  obtain ⟨j, hji, hj⟩ := hfound
  refine ⟨j,hji,(mem_frontier_iff_notMem_interior hj).2 fun hj' => ?_⟩
  have hxi : x ∈ closure (interior (P i)) := by
    rw [piece_regular he ⟨x,hx⟩ i]
    exact (he.2.1 i).1.isClosed.closure_eq ▸ hi.1
  obtain ⟨_, h1, h2⟩ := mem_closure_iff_nhds.mp hxi _
    (isOpen_interior.mem_nhds hj')
  exact (he.2.2 hji).le_bot ⟨h1,h2⟩


private noncomputable def hit (s : Set Plane) : Plane → ENNReal := s.indicator 1

private lemma hit_meas {s : Set Plane} (hs : MeasurableSet s) : Measurable (hit s) :=
  measurable_one.indicator hs

private lemma sum_hit_one {ι : Type*} [Fintype ι] {s : ι → Set Plane} {x : Plane} {k : ι}
    (hk : x ∈ s k) (hu : ∀ i, x ∈ s i → i = k) : ∑ i, hit (s i) x = 1 := by
  classical
  rw [Finset.sum_eq_single k]
  · simp [hit, hk]
  · intro j _ hj
    exact indicator_of_notMem (fun h => hj (hu j h)) _
  · simp

private lemma sum_hit_pair {s : Fin 3 → Set Plane} {x : Plane} {i j : Fin 3}
    (hij : i ≠ j) (hi : x ∈ s i) (hj : x ∈ s j) (hu : ∀ k, x ∈ s k → k = i ∨ k = j) :
    ∑ k, hit (s k) x = 2 := by
  classical
  calc
    _ = ∑ k ∈ ({i,j} : Finset _), hit (s k) x := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ h
      have hk : x ∉ s k := fun hh => h (by simpa using hu k hh)
      simp [hit,hk]
    _ = 2 := by simp [hit, hij, hi, hj]; norm_num

/- Away from the finitely many endpoints, count one copy of the outer boundary
and two copies of each cut. -/
private lemma boundary_count {m : ℕ} {C : Set Plane} {p x : Plane}
    {q : Fin m → Plane} {P : Fin 3 → Set Plane} (he : Equipartition C P)
    (hc : Cuts C p q P) (hcomp : IsCompact C) (hconv : Convex ℝ C)
    (hi : (interior C).Nonempty) (hx : x ≠ p) (hqx : ∀ i, x ≠ q i) :
    (∑ i, hit (frontier (P i)) x) =
      hit (frontier C) x + 2 * ∑ j, hit (segment ℝ p (q j)) x := by
  classical
  have pm (i : Fin 3) : frontier (P i) ⊆ P i :=
    (he.2.1 i).1.isClosed.frontier_subset
  by_cases h : ∃ k, x ∈ segment ℝ p (q k)
  · obtain ⟨k, hk⟩ := h
    have hxin := (hc.2.1 k).2.2 (mem_openSegment_of_ne_left_right hx.symm (hqx k).symm hk)
    have hno : x ∉ frontier C := fun hh => hh.2 hxin
    rw [sum_hit_one (s := fun j => segment ℝ p (q j)) hk (fun i hmem => cut_unique hc hx hmem hk)]
    have hf : x ∈ interior C ∩ ⋃ i, frontier (P i) := hc.2.2.symm ▸
      (show x ∈ interior C ∩ ⋃ j, segment ℝ p (q j) from ⟨hxin, mem_iUnion.mpr ⟨k,hk⟩⟩)
    obtain ⟨i, hfi⟩ := mem_iUnion.mp hf.2
    obtain ⟨j,hji,hfj⟩ := two_frontiers he hxin hfi
    obtain ⟨a,b,hab⟩ := inner_two he hc hconv hi hx hk
    have hu (t : Fin 3) (ht : x ∈ frontier (P t)) : t = i ∨ t = j := by
      have ht' := hab t (pm t ht)
      have hi' := hab i (pm i hfi)
      have hj' := hab j (pm j hfj)
      grind
    rw [sum_hit_pair (s := fun i => frontier (P i)) hji.symm hfi hfj hu]
    simp [hit,hno]
  · push Not at h
    have hs : (∑ j, hit (segment ℝ p (q j)) x) = 0 := Finset.sum_eq_zero fun j _ => by
      simp [hit,h j]
    rw [hs, mul_zero, add_zero]
    by_cases hxf : x ∈ frontier C
    · obtain ⟨j,hj⟩ := outer_unique he hc hconv hi h
      obtain ⟨i,hxi⟩ := covered he (hcomp.isClosed.frontier_subset hxf)
      have hij := hj i hxi
      have hfi := (mem_frontier_iff_notMem_interior hxi).2
        (fun h' => hxf.2 (interior_mono (piece_sub he i) h'))
      rw [sum_hit_one (s := fun i => frontier (P i)) hfi (fun k hfk => (hj k (pm k hfk)).trans hij.symm)]
      simp [hit,hxf]
    · have hnot (i : Fin 3) : x ∉ frontier (P i) := by
        intro hfi
        have hxin : x ∈ interior C := by
          by_contra hn
          exact hxf ((mem_frontier_iff_notMem_interior (piece_sub he i (pm i hfi))).2 hn)
        have hh : x ∈ interior C ∩ ⋃ j, frontier (P j) := ⟨hxin, mem_iUnion.mpr ⟨i,hfi⟩⟩
        rw [hc.2.2] at hh
        obtain ⟨k,hk⟩ := mem_iUnion.mp hh.2
        exact h k hk
      simp [hit,hnot,hxf]

private lemma perimeter_decomposition {m : ℕ} {C : Set Plane} (hcomp : IsCompact C)
    (hconv : Convex ℝ C) (hi : (interior C).Nonempty) {p : Plane} {q : Fin m → Plane}
    {P : Fin 3 → Set Plane} (he : Equipartition C P) (hc : Cuts C p q P) :
    perimeterSum P = Measure.hausdorffMeasure 1 (frontier C) +
      2 * ENNReal.ofReal (∑ j, dist p (q j)) := by
  classical
  let μ : Measure Plane := Measure.hausdorffMeasure 1
  let : NullSingletonClass μ := Measure.nullSingletonClass_hausdorff Plane one_pos
  have H (s : Set Plane) (hs : MeasurableSet s) : ∫⁻ x, hit s x ∂μ = μ s :=
    lintegral_indicator_one hs
  have I (n : ℕ) (s : Fin n → Set Plane) (hs : ∀ i, MeasurableSet (s i)) :
      ∫⁻ x, ∑ i, hit (s i) x ∂μ = ∑ i, μ (s i) := by
    rw [lintegral_finsetSum _ (fun i _ => hit_meas (hs i))]
    simp_rw [H _ (hs _)]
  have hexc := ((finite_range q).insert p).countable.ae_notMem μ
  have ha : (fun x => ∑ i, hit (frontier (P i)) x) =ᵐ[μ]
      fun x => hit (frontier C) x + 2 * ∑ j, hit (segment ℝ p (q j)) x := by
    filter_upwards [hexc] with x hx
    apply boundary_count he hc hcomp hconv hi
    · exact fun h => hx (Or.inl h)
    · exact fun i h => hx (Or.inr ⟨i,h.symm⟩)
  have hcM (j : Fin m) := (closed_seg p (q j)).measurableSet
  have hfM (i : Fin 3) : MeasurableSet (frontier (P i)) := isClosed_frontier.measurableSet
  change (∑ i, μ (frontier (P i))) = μ (frontier C) + _
  rw [← I 3 _ hfM, lintegral_congr_ae ha, lintegral_add_left (hit_meas isClosed_frontier.measurableSet),
    lintegral_const_mul' _ _ (by norm_num), H _ isClosed_frontier.measurableSet, I m _ hcM,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => dist_nonneg]
  simp only [μ, hausdorff_segment]

theorem perimeterSum_lt_of_cutSum_lt
    {C : Set Plane} (hcomp : IsCompact C) (hconv : Convex ℝ C)
    {p : Plane} (hp : p ∈ interior C)
    {q : Fin 3 → Plane} {pieces : Fin 3 → Set Plane}
    (heq : Equipartition C pieces) (hcuts : Cuts C p q pieces)
    {O : Plane} (hO : O ∈ frontier C)
    {r : Fin 2 → Plane} {newPieces : Fin 3 → Set Plane}
    (hneq : Equipartition C newPieces) (hncuts : Cuts C O r newPieces)
    (hdist : (∑ j : Fin 3, dist p (q j)) < (∑ j : Fin 2, dist O (r j))) :
    perimeterSum pieces < perimeterSum newPieces := by
  -- The decomposition applies at every junction satisfying the cut conditions.
  have _ := hO
  rw [perimeter_decomposition hcomp hconv ⟨p,hp⟩ heq hcuts,
    perimeter_decomposition hcomp hconv ⟨p,hp⟩ hneq hncuts]
  apply ENNReal.add_lt_add_left (hausdorff_frontier_lt_top hcomp hconv ⟨p,hp⟩).ne
  apply ENNReal.mul_lt_mul_right (by norm_num) (by norm_num)
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)).2 hdist

end Nandakumar.Part1

namespace Nandakumar.Part2

open OMA.S_opg_convex_equipartitions_with_extreme_perimeter Nandakumar Set MeasureTheory
open scoped BigOperators

lemma mem_triangle {O B D : Plane} {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hs : z + w ≤ 1) :
    (1-z-w) • O + z • B + w • D ∈ convexHull ℝ ({O,B,D} : Set Plane) := by
  apply mem_convexHull_of_exists_fintype ![1-z-w,z,w] ![O,B,D]
  · intro i
    fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> simp
  · simp [Fin.sum_univ_succ, add_assoc]

private def standardTriangle : Set Plane :=
  {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 + v 1 ≤ 1}

private lemma standardTriangle_volume :
    volume standardTriangle = ENNReal.ofReal (1 / 2) := by
  let T := {v : ℝ × ℝ | v.1 ∈ Icc 0 1 ∧ v.2 ∈ Icc 0 (1-v.1)}
  have hm : MeasurableSet T :=
    measurableSet_region_between_cc measurable_const (measurable_const.sub measurable_id)
      measurableSet_Icc
  have hp := (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have he : standardTriangle =
      (MeasurableEquiv.finTwoArrow ∘ WithLp.ofLp) ⁻¹' T := by
    ext x
    change (0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1) ↔
      (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1 - x 0)
    constructor
    · rintro ⟨ha,hb,hc⟩
      exact ⟨⟨ha,by linarith⟩,hb,by linarith⟩
    · rintro ⟨⟨ha,_⟩,hb,hc⟩
      exact ⟨ha,hb,by linarith⟩
  rw [he, hp.measure_preimage hm.nullMeasurableSet]
  change (volume.prod volume) T = _
  rw [Measure.prod_apply hm]
  have hslice (x : ℝ) : volume (Prod.mk x ⁻¹' T) =
      (Icc (0:ℝ) 1).indicator (fun t => ENNReal.ofReal (1-t)) x := by
    by_cases h : x ∈ Icc (0:ℝ) 1
    · have hset : Prod.mk x ⁻¹' T = Icc 0 (1-x) := by
        ext y
        exact and_iff_right h
      simp [hset,h,Real.volume_Icc]
    · have hset : Prod.mk x ⁻¹' T = ∅ := by
        ext y
        exact ⟨fun hy => (h hy.1).elim,False.elim⟩
      simp [hset,h]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const, integral_id]
    all_goals norm_num
  · exact (continuous_const.sub continuous_id).integrableOn_Icc
  · exact (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun x hx => sub_nonneg.mpr hx.2)

private noncomputable def triangleMap (B D : Plane) : Plane →ₗ[ℝ] Plane :=
  Matrix.toLpLin 2 2 !![B 0, D 0; B 1, D 1]

private lemma triangleMap_apply (B D v : Plane) :
    triangleMap B D v = v 0 • B + v 1 • D := by
  ext i
  fin_cases i <;> simp [triangleMap, Matrix.toLpLin_apply,
    dotProduct, Fin.sum_univ_two, mul_comm]

private lemma triangleMap_det (B D : Plane) :
    LinearMap.det (triangleMap B D) = cross2 B D := by
  simp [triangleMap, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_fin_two, cross2,
    mul_comm]

lemma triangle_volume (x y z : Plane) :
    volume (convexHull ℝ ({x,y,z} : Set Plane)) =
      ENNReal.ofReal (|cross2 (y-x) (z-x)| / 2) := by
  let e : Fin 2 → Plane := fun i => PiLp.single 2 i 1
  have hc : Convex ℝ standardTriangle := by
    intro u hu v hv a b ha hb hab
    obtain ⟨hu₀, hu₁, hu₂⟩ := hu
    obtain ⟨hv₀, hv₁, hv₂⟩ := hv
    change 0 ≤ _ ∧ 0 ≤ _ ∧ _ ≤ 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨by positivity, by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hu₂ ha, mul_le_mul_of_nonneg_left hv₂ hb]
  have hstd : convexHull ℝ ({0,e 0,e 1} : Set Plane) = standardTriangle := by
    refine le_antisymm (convexHull_min ?_ hc) ?_
    · intro v hv
      rcases hv with rfl | rfl | hv
      · simp [standardTriangle]
      · norm_num [standardTriangle,e,PiLp.single_apply]
      · rcases hv with rfl
        norm_num [standardTriangle,e,PiLp.single_apply]
    · intro v hv
      obtain ⟨ha,hb,hs⟩ := hv
      convert mem_triangle (O := 0) (B := e 0) (D := e 1) ha hb hs using 1
      ext i
      fin_cases i <;> simp [e]
  let L := triangleMap (y-x) (z-x)
  have he0 : L (e 0) = y-x := by simp [L,triangleMap_apply,e]
  have he1 : L (e 1) = z-x := by simp [L,triangleMap_apply,e]
  have himg : (fun t : Plane => x + t) '' (L '' standardTriangle) =
      convexHull ℝ ({x,y,z} : Set Plane) := by
    rw [← hstd, LinearMap.image_convexHull]
    change (AffineEquiv.constVAdd ℝ Plane x).toAffineMap '' _ = _
    rw [AffineMap.image_convexHull]
    simp only [image_insert_eq,image_singleton,map_zero,he0,he1]
    change convexHull ℝ ({x+0,x+(y-x),x+(z-x)} : Set Plane) = _
    simp [add_comm x]
  rw [← himg, show volume ((fun t : Plane => x + t) '' (L '' standardTriangle)) = _ from
    measure_vadd volume x (L '' standardTriangle), Measure.addHaar_image_linearMap, standardTriangle_volume,
    ← ENNReal.ofReal_mul (abs_nonneg _), triangleMap_det]
  congr 1
  ring


lemma volume_pos_of_origin {K : Set Plane} {p : Plane} (hp : p ∈ interior K) :
    0 < volume K := Measure.measure_pos_of_nonempty_interior volume ⟨p,hp⟩

lemma interior_dense_piece {K : Set Plane} {p : Plane} {P : Fin 3 → Set Plane}
    (hp : p ∈ interior K) (hP : Equipartition K P) (i : Fin 3) :
    (interior (P i)).Nonempty ∧ closure (interior (P i)) = P i := by
  obtain ⟨hc,hv,hm⟩ := hP.2.1 i
  have hn : volume (P i) ≠ 0 := by
    rw [hm]
    exact (ENNReal.div_pos (volume_pos_of_origin hp).ne' (by norm_num)).ne'
  have hi : (interior (P i)).Nonempty := by
    by_contra! h
    have hf := hv.addHaar_frontier volume
    rw [frontier, hc.isClosed.closure_eq, h, sdiff_empty] at hf
    exact hn hf
  exact ⟨hi, (hv.closure_interior_eq_closure_of_nonempty_interior hi).trans hc.isClosed.closure_eq⟩

lemma radial_exit {K : Set Plane} (hc : Convex ℝ K) {R : Plane}
    (hr : R ∈ frontier K) (hi : openSegment ℝ 0 R ⊆ interior K) :
    ∀ t : ℝ, 1 < t → t • R ∉ K := by
  intro t ht hy
  have hmid : (1 / 2 : ℝ) • R ∈ interior K :=
    hi ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by simp⟩
  apply hr.2
  apply hc.openSegment_interior_self_subset_interior hmid hy
  have hden : 2*t-1 ≠ 0 := by linarith
  refine ⟨(2*t-2)/(2*t-1),1/(2*t-1),by apply div_pos <;> linarith,by apply div_pos <;> linarith,?_,?_⟩
  · field_simp [hden]
    ring
  · rw [smul_smul, smul_smul, ← add_smul]
    convert one_smul ℝ R using 2
    field_simp [hden]
    ring

lemma radial_coefficients_ge_one {K : Set Plane} (hc : Convex ℝ K) {X Y R : Plane}
    (hX : X ∈ K) (hY : Y ∈ K) (hr : R ≠ 0)
    (hmax : ∀ t : ℝ, 1 < t → t • R ∉ K) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : R = a • X + b • Y) : 1 ≤ a+b := by
  have hab : 0 < a+b := by
    by_contra! h
    have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    exact hr (by simpa [ha',hb'] using he)
  by_contra! h
  apply hmax (1/(a+b)) ((one_lt_div hab).2 h)
  rw [he,smul_add,smul_smul,smul_smul]
  apply hc hX hY (by positivity) (by positivity)
  field_simp

def wedge (B R : Plane) : Set Plane :=
  {X | ∃ l k : ℝ, 0 ≤ l ∧ 0 ≤ k ∧ X = l • B + k • R}

lemma wedge_convex (B R : Plane) : Convex ℝ (wedge B R) := by
  intro X hX Y hY a b ha hb _
  obtain ⟨l,k,hl,hk,rfl⟩ := hX
  obtain ⟨m,n,hm,hn,rfl⟩ := hY
  refine ⟨a*l+b*m,a*k+b*n,by positivity,by positivity,?_⟩
  module

lemma wedge_triangle_lower {K : Set Plane} (hc : Convex ℝ K) {B R : Plane}
    (hO : 0 ∈ K) (hB : B ∈ K) (hR : R ∈ K) :
    convexHull ℝ ({0,B,R} : Set Plane) ⊆ K ∩ wedge B R := by
  apply convexHull_min _ (hc.inter (wedge_convex B R))
  refine insert_subset ?_ (insert_subset ?_ (singleton_subset_iff.mpr ?_))
  · exact ⟨hO,0,0,le_rfl,le_rfl,by simp⟩
  · exact ⟨hB,1,0,zero_le_one,le_rfl,by simp⟩
  · exact ⟨hR,0,1,le_rfl,zero_le_one,by simp⟩

lemma wedge_triangle_upper {K : Set Plane} (hc : Convex ℝ K) {B D R : Plane}
    (hD : D ∈ K) (hr : R ≠ 0) (hmax : ∀ t : ℝ, 1 < t → t • R ∉ K)
    {z w : ℝ} (hw : 0 ≤ w) (hs : 1 ≤ z+w) (hw' : w < 1)
    (he : R = z • B + w • D) :
    K ∩ wedge B R ⊆ convexHull ℝ ({0, (z/(1-w)) • B, R} : Set Plane) := by
  have hz : 0 < z := by linarith
  have hw1 : 0 < 1-w := by linarith
  rintro X ⟨hX,l,k,hl,hk,hx⟩
  have bound : l*(1-w)/z + k ≤ 1 := by
    by_contra! h
    have hpos : 0 < l+k*z := by
      by_contra! hn
      have hl0 : l = 0 := by nlinarith [mul_nonneg hk hz.le]
      have hk0 : k = 0 := by nlinarith
      norm_num [hl0,hk0] at h
    have repr : R = (z/(l+k*z)) • X + (l*w/(l+k*z)) • D := by
      rw [hx, he]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hpos.ne']
      ring
    have H := radial_coefficients_ge_one hc hX hD hr hmax
      (div_nonneg hz.le hpos.le) (div_nonneg (mul_nonneg hl hw) hpos.le) repr
    rw [← add_div, le_div_iff₀ hpos] at H
    have H' : (1-k)*z < l*(1-w) := (lt_div_iff₀ hz).mp (by linarith)
    nlinarith
  have H := mem_triangle (O := 0) (B := (z/(1-w)) • B) (D := R)
    (div_nonneg (mul_nonneg hl hw1.le) hz.le) hk bound
  rw [smul_zero, zero_add, smul_smul] at H
  have cancel : l*(1-w)/z*(z/(1-w)) = l := by field_simp
  simpa only [cancel,← hx] using H

lemma swept_area_upper {K : Set Plane} (hc : Convex ℝ K) {B D R : Plane}
    (hD : D ∈ K) (hr : R ≠ 0) (hmax : ∀ t : ℝ, 1 < t → t • R ∉ K)
    {z w u : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) (hs : 1 ≤ z+w)
    (he : R = z • B + w • D) (hdet : cross2 B D ≠ 0) (hu : 0 ≤ u)
    (harea : volume (K ∩ wedge B R) = ENNReal.ofReal (u * (|cross2 B D| / 2))) :
    u ≤ w*(z+u) := by
  by_cases hw' : 1 ≤ w
  · nlinarith [mul_nonneg hz hw, mul_nonneg (sub_nonneg.mpr hw') hu]
  have hw1 : 0 < 1-w := by linarith
  have H := measure_mono (μ := volume) (wedge_triangle_upper hc hD hr hmax hw hs
    (lt_of_not_ge hw') he)
  rw [harea, triangle_volume, sub_zero, sub_zero, he, cross2_smul_left, cross2_add_right,
    cross2_smul_right, cross2_smul_right, cross2_self, mul_zero, zero_add, abs_mul, abs_mul,
    abs_of_nonneg (div_nonneg hz hw1.le), abs_of_nonneg hw] at H
  have H' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H
  have hd : 0 < |cross2 B D| / 2 := by positivity
  have hl : u ≤ z/(1-w)*w := (le_of_mul_le_mul_right (by nlinarith : u*(|cross2 B D|/2) ≤
    (z/(1-w)*w)*(|cross2 B D|/2)) hd)
  rw [div_mul_eq_mul_div, le_div_iff₀ hw1] at hl
  linarith


noncomputable def crossForm (v : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun := cross2 v
  map_add' := cross2_add_right v
  map_smul' a b := cross2_smul_right a v b

lemma crossForm_ne_zero {v : Plane} (hv : v ≠ 0) : crossForm v ≠ 0 := by
  intro h
  have H (i : Fin 2) := LinearMap.congr_fun h (PiLp.single 2 i 1)
  have h0 := H 0
  have h1 := H 1
  simp [crossForm,cross2] at h0 h1
  apply hv
  ext i
  fin_cases i <;> simp_all

lemma cross_line_null {v : Plane} (hv : v ≠ 0) (O : Plane) :
    volume {x : Plane | cross2 v (x-O) = 0} = 0 := by
  have hk := Measure.addHaar_submodule volume (crossForm v).ker
    (fun h => crossForm_ne_zero hv (LinearMap.ker_eq_top.mp h))
  have he : {x : Plane | cross2 v (x-O) = 0} =
      (fun x : Plane => x + (-O)) ⁻¹' ((crossForm v).ker : Set Plane) := by
    ext x
    simp [crossForm,sub_eq_add_neg]
  rw [he,measure_preimage_add_right,hk]

def swept (K : Set Plane) (O v : Plane) : Set Plane := K ∩ {x | cross2 v (x-O) ≤ 0}

lemma swept_continuousAt {K : Set Plane} (hK : IsCompact K) (O : Plane)
    {d : ℝ → Plane} {t : ℝ} (hd : ContinuousAt d t) (ht : d t ≠ 0) :
    ContinuousAt (fun s => volume.real (swept K O (d s))) t := by
  classical
  have hmeas (s : ℝ) : MeasurableSet (swept K O (d s)) :=
    hK.measurableSet.inter ((isClosed_le
      ((crossForm (d s)).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet)
  let F (s : ℝ) := (swept K O (d s)).indicator (1 : Plane → ℝ)
  let G := K.indicator (1 : Plane → ℝ)
  have hrepr (s : ℝ) : volume.real (swept K O (d s)) = ∫ x, F s x :=
    (integral_indicator_one (hmeas s)).symm
  simp_rw [hrepr]
  apply tendsto_integral_filter_of_dominated_convergence G
  · exact .of_forall fun s => stronglyMeasurable_const.aestronglyMeasurable.indicator (hmeas s)
  · refine .of_forall fun s => .of_forall fun x => ?_
    by_cases h : x ∈ swept K O (d s)
    · simp [G,F,h,h.1]
    · by_cases hx : x ∈ K <;> simp [G,F,h,hx]
  · exact (integrableOn_const (μ := volume) (C := (1:ℝ)) hK.measure_ne_top).integrable_indicator hK.measurableSet
  · have H : ∀ᵐ x : Plane, cross2 (d t) (x-O) ≠ 0 := by
      simpa only [ae_iff,not_not] using cross_line_null ht O
    filter_upwards [H] with x hx
    have hc : ContinuousAt (fun s => cross2 (d s) (x-O)) t := by
      simp only [cross2]
      fun_prop
    by_cases hKx : x ∈ K
    · rcases lt_or_gt_of_ne hx with hn | hp
      · apply Filter.Tendsto.congr' _ tendsto_const_nhds
        filter_upwards [hc.eventually_lt continuousAt_const hn] with s hs
        simp [F,swept,hKx,hn.le,hs.le]
      · apply Filter.Tendsto.congr' _ tendsto_const_nhds
        filter_upwards [continuousAt_const.eventually_lt hc hp] with s hs
        simp [F,swept,hKx,hp.not_ge,hs.not_ge]
    · simp [F,swept,hKx]

lemma exists_swept_thirds {K : Set Plane} (hK : IsCompact K) (O B D : Plane)
    (hd : cross2 B D ≠ 0) (hvol : 0 < volume.real K)
    (hleft : volume.real (swept K O B) ≤ volume.real K / 3)
    (hright : 2 * volume.real K / 3 ≤ volume.real (swept K O D)) :
    ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ 1 ∧
      volume.real (swept K O ((1-t₁) • B + t₁ • D)) = volume.real K / 3 ∧
      volume.real (swept K O ((1-t₂) • B + t₂ • D)) = 2 * volume.real K / 3 := by
  let d (s : ℝ) := (1-s) • B + s • D
  let f (s : ℝ) := volume.real (swept K O (d s))
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply swept_continuousAt hK O (d := d) (by dsimp [d]; fun_prop)
    intro he
    have H := congrArg (cross2 B) he
    have H' := congrArg (fun v => cross2 v D) he
    have hz : cross2 B 0 = 0 := by simp [cross2]
    have hz' : cross2 0 D = 0 := by simp [cross2]
    change cross2 B (d x) = cross2 B 0 at H
    change cross2 (d x) D = cross2 0 D at H'
    dsimp only [d] at H H'
    rw [cross2_add_right,cross2_smul_right,cross2_smul_right,cross2_self,mul_zero,zero_add,hz] at H
    rw [cross2_add_left,cross2_smul_left,cross2_smul_left,cross2_self,mul_zero,add_zero,hz'] at H'
    linarith [(mul_eq_zero.mp H).resolve_right hd,(mul_eq_zero.mp H').resolve_right hd]
  have hl : f 0 ≤ volume.real K / 3 := by simpa [f,d] using hleft
  have hr : 2 * volume.real K / 3 ≤ f 1 := by simpa [f,d] using hright
  obtain ⟨t₁, ht₁, hv₁⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1) hc.continuousOn
    (show volume.real K / 3 ∈ Icc (f 0) (f 1) from ⟨hl,by linarith⟩)
  obtain ⟨t₂, ht₂, hv₂⟩ := intermediate_value_Icc ht₁.2 hc.continuousOn
    (show 2 * volume.real K / 3 ∈ Icc (f t₁) (f 1) from ⟨by linarith,hr⟩)
  exact ⟨t₁,t₂,ht₁.1,lt_of_le_of_ne ht₂.1 (by rintro rfl; linarith),ht₂.2,hv₁,hv₂⟩


lemma connected_in_one_piece {K S : Set Plane} {p : Plane} {q : Fin 3 → Plane}
    {P : Fin 3 → Set Plane} (heq : Equipartition K P) (hcut : Cuts K p q P)
    (hconn : IsPreconnected S) (hS : S ⊆ interior K)
    (hfree : ∀ i, Disjoint S (segment ℝ p (q i))) :
    ∃ i, S ⊆ interior (P i) := by
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx⟩ := hn
    have cover : S ⊆ ⋃ i, interior (P i) := by
      intro y hy
      have hyK := hS hy
      have hyU := interior_subset hyK
      rw [← heq.1] at hyU
      obtain ⟨i,hi⟩ := mem_iUnion.mp hyU
      apply mem_iUnion.mpr
      refine ⟨i,?_⟩
      by_contra hn
      have hfr : y ∈ interior K ∩ ⋃ i, frontier (P i) :=
        ⟨hyK,mem_iUnion.mpr ⟨i,subset_closure hi,hn⟩⟩
      rw [hcut.2.2] at hfr
      obtain ⟨j,hj⟩ := mem_iUnion.mp hfr.2
      exact disjoint_left.mp (hfree j) hy hj
    obtain ⟨i,hix⟩ := mem_iUnion.mp (cover hx)
    have hdis : Disjoint (interior (P i)) (⋃ j : {j // i ≠ j}, interior (P j)) := by
      apply disjoint_iUnion_right.mpr
      exact fun j => heq.2.2 j.2
    have hcov : S ⊆ interior (P i) ∪ ⋃ j : {j // i ≠ j}, interior (P j) := by
      intro y hy
      obtain ⟨j,hj⟩ := mem_iUnion.mp (cover hy)
      by_cases h : i = j
      · exact Or.inl (h ▸ hj)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩)
    exact ⟨i,(hconn.subset_or_subset isOpen_interior (isOpen_iUnion fun _ => isOpen_interior)
      hdis hcov).resolve_right (fun hs => disjoint_left.mp hdis hix (hs hx))⟩
  · exact ⟨0,fun _ hy => (hn ⟨_,hy⟩).elim⟩

lemma junction_not_in_piece_interior {K : Set Plane} {p : Plane} {q : Fin 3 → Plane}
    {P : Fin 3 → Set Plane} (hp : p ∈ interior K)
    (heq : Equipartition K P) (hcut : Cuts K p q P) (i : Fin 3) : p ∉ interior (P i) := by
  intro hi
  have H : p ∈ interior K ∩ ⋃ j, segment ℝ p (q j) :=
    ⟨hp,mem_iUnion.mpr ⟨0,left_mem_segment ..⟩⟩
  rw [← hcut.2.2] at H
  obtain ⟨j,hj⟩ := mem_iUnion.mp H.2
  by_cases hij : i = j
  · exact hj.2 (hij ▸ hi)
  · have hd := (heq.2.2 hij).closure_right isOpen_interior
    rw [(interior_dense_piece hp heq j).2] at hd
    exact disjoint_left.mp hd hi ((heq.2.1 j).1.isClosed.closure_eq ▸ hj.1)

private lemma segment_avoids_cuts {p X Y : Plane} {q : Fin 3 → Plane}
    (f : Plane →L[ℝ] ℝ) (hf : ∀ i, f p < f (q i))
    (hX : f X = f p) (hXp : X ≠ p) (hY : f Y < f p) (i : Fin 3) :
    Disjoint (segment ℝ X Y) (segment ℝ p (q i)) := by
  apply disjoint_left.mpr
  rintro v ⟨a,b,ha,hb,hs,hv⟩ ⟨c,d,hc,hd,ht,hw⟩
  have eqn := congrArg f (hv.trans hw.symm)
  simp only [map_add,map_smul,smul_eq_mul,hX] at eqn
  have eqn' : b*(f Y-f p) = d*(f (q i)-f p) := by
    linear_combination eqn - (hs-ht)*f p
  have hb' : b = 0 := by
    by_contra h
    linarith [mul_neg_of_pos_of_neg (lt_of_le_of_ne hb (Ne.symm h)) (sub_neg.mpr hY),
      mul_nonneg hd (sub_nonneg.mpr (hf i).le)]
  have hd' : d = 0 := by
    rw [hb',zero_mul,eq_comm,mul_eq_zero] at eqn'
    exact eqn'.resolve_right (sub_ne_zero.mpr (hf i).ne')
  have ha' : a = 1 := by linarith
  have hc' : c = 1 := by linarith
  exact hXp (by simpa [ha',hb',hc',hd'] using hv.trans hw.symm)

lemma junction_mem_hull {K : Set Plane} (hc : Convex ℝ K) {p : Plane} {q : Fin 3 → Plane}
    {P : Fin 3 → Set Plane} (hp : p ∈ interior K)
    (heq : Equipartition K P) (hcut : Cuts K p q P) : p ∈ convexHull ℝ (range q) := by
  by_contra hn
  obtain ⟨f,c,hp',hf'⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ (range q))
    ((finite_range q).isClosed_convexHull ℝ) hn
  have hf (i : Fin 3) : f p < f (q i) :=
    hp'.trans (hf' _ (subset_convexHull _ _ (mem_range_self i)))
  have hf0 : f.toLinearMap ≠ 0 := by
    intro h
    have H := hf 0
    change f.toLinearMap p < f.toLinearMap (q 0) at H
    simp [h] at H
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := f.toLinearMap.ker) (by
    intro h
    have hh := Module.Dual.finrank_ker_add_one_of_ne_zero hf0
    change Module.finrank ℝ f.toLinearMap.ker + 1 = _ at hh
    rw [h] at hh
    norm_num [Plane,finrank_euclideanSpace] at hh)
  change f v = 0 at hv
  have small (d : Plane) : ∀ᶠ t : ℝ in nhds 0, p+t • d ∈ interior K := by
    have hh : Continuous (fun t : ℝ => p+t • d) := by fun_prop
    exact hh.continuousAt.eventually_mem (isOpen_interior.mem_nhds (by simpa using hp))
  have near : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), p+t • v ∈ interior K ∧
      p+t • (-v) ∈ interior K ∧ p+t • (p-q 0) ∈ interior K :=
    ((small v).and ((small (-v)).and (small (p-q 0)))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,⟨hA,hB,hC⟩,ht⟩ := (near.and self_mem_nhdsWithin).exists
  let A := p+t • v
  let B := p+t • (-v)
  let Y := p+t • (p-q 0)
  have ht' : 0 < t := ht
  have hY : f Y < f p := by
    simpa [Y,map_add,map_smul,map_sub,smul_eq_mul] using
      add_lt_of_neg_right (f p) (mul_neg_of_pos_of_neg ht' (sub_neg.mpr (hf 0)))
  have hA' : A ≠ p := by simp [A,ht'.ne',hv0]
  have hB' : B ≠ p := by simp [B,ht'.ne',hv0]
  let S := segment ℝ A Y ∪ segment ℝ B Y
  have hconn : IsPreconnected S := IsPreconnected.union Y (right_mem_segment ..)
    (right_mem_segment ..) (convex_segment (𝕜 := ℝ) A Y).isPreconnected (convex_segment (𝕜 := ℝ) B Y).isPreconnected
  have hS : S ⊆ interior K := union_subset (hc.interior.segment_subset hA hC)
    (hc.interior.segment_subset hB hC)
  obtain ⟨i,hi⟩ := connected_in_one_piece heq hcut hconn hS (fun i => disjoint_union_left.mpr
    ⟨segment_avoids_cuts f hf (by simp [A,hv]) hA' hY i,
     segment_avoids_cuts f hf (by simp [B,hv]) hB' hY i⟩)
  apply junction_not_in_piece_interior hp heq hcut i
  have H := (heq.2.1 i).2.1.interior (hi (Or.inl (left_mem_segment ℝ A Y)))
    (hi (Or.inr (left_mem_segment ℝ B Y))) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  convert H using 1
  dsimp [A,B]
  module


lemma coordinates {B D : Plane} (hd : cross2 B D ≠ 0) (X : Plane) :
    X = (cross2 X D / cross2 B D) • B + (cross2 B X / cross2 B D) • D := by
  ext i
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff hd]
  fin_cases i <;> simp [cross2] <;> ring

lemma multiple_of_cross_zero {B D : Plane} (hb : B ≠ 0) (hd : cross2 B D = 0) :
    ∃ t : ℝ, D = t • B := by
  have H : B 0 ≠ 0 ∨ B 1 ≠ 0 := by
    by_contra! h
    apply hb
    ext i
    fin_cases i <;> simp_all
  rcases H with h | h
  · refine ⟨D 0/B 0,?_⟩
    ext i
    simp only [PiLp.smul_apply,smul_eq_mul]
    rw [div_mul_eq_mul_div,eq_div_iff h]
    fin_cases i
    · rfl
    · change D 1 * B 0 = D 0 * B 1
      unfold cross2 at hd
      linear_combination hd
  · refine ⟨D 1/B 1,?_⟩
    ext i
    simp only [PiLp.smul_apply,smul_eq_mul]
    rw [div_mul_eq_mul_div,eq_div_iff h]
    fin_cases i
    · change D 0 * B 1 = D 1 * B 0
      unfold cross2 at hd
      linear_combination -hd
    · rfl

lemma endpoints_noncollinear {K : Set Plane} (hc : Convex ℝ K) {p : Plane}
    {q : Fin 3 → Plane} {P : Fin 3 → Set Plane} (hp : p ∈ interior K)
    (heq : Equipartition K P) (hcut : Cuts K p q P) :
    ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → cross2 (q j-q i) (q k-q i) ≠ 0 := by
  intro i j k hij hik hjk hd
  have hall (m : Fin 3) : m = i ∨ m = j ∨ m = k := by omega
  have H := junction_mem_hull hc hp heq hcut
  have bad (a b c : Fin 3) (hab : a ≠ b) (hcb : c ≠ b)
      (hs : ∀ m : Fin 3, m = a ∨ m = b ∨ m = c) (hb : Wbtw ℝ (q a) (q b) (q c)) : False := by
    have hr : range q ⊆ segment ℝ (q a) (q c) := by
      rintro _ ⟨m,rfl⟩
      rcases hs m with rfl | rfl | rfl
      · exact left_mem_segment ..
      · exact hb.mem_segment
      · exact right_mem_segment ..
    have hseg := convexHull_min hr (convex_segment (𝕜 := ℝ) (q a) (q c)) H
    rw [segment_eq_image_lineMap] at hseg
    obtain ⟨t,_,ht⟩ := hseg
    apply (hcut.2.1 b).1.2
    have hsub := openSegment_subset_union (q a) (q c) ⟨t,ht⟩
    apply (hsub.trans (insert_subset_iff.mpr ⟨hp,union_subset
      (hc.openSegment_closure_interior_subset_interior (hcut.2.1 a).1.1 hp)
      (hc.openSegment_interior_closure_subset_interior hp (hcut.2.1 c).1.1)⟩))
    exact mem_openSegment_of_ne_left_right (hcut.1.ne hab) (hcut.1.ne hcb) hb.mem_segment
  obtain ⟨t,ht⟩ := multiple_of_cross_zero (sub_ne_zero.mpr (hcut.1.ne hij.symm)) hd
  have hcol : Collinear ℝ ({q i,q j,q k} : Set Plane) := by
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨q i,q j-q i,?_⟩
    intro x hx
    rcases hx with rfl | rfl | hx
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp⟩
    · rcases hx with rfl
      exact ⟨t,by rw [← ht]; simp⟩
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact bad i j k hij hjk.symm hall h
  · exact bad j k i hjk hik (fun m => by rcases hall m with h|h|h <;> tauto) h
  · exact bad k i j hik.symm hij.symm (fun m => by rcases hall m with h|h|h <;> tauto) h


lemma junction_weights {K : Set Plane} (hc : Convex ℝ K) {p : Plane}
    {q : Fin 3 → Plane} {P : Fin 3 → Set Plane} (hp : p ∈ interior K)
    (heq : Equipartition K P) (hcut : Cuts K p q P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ a b g : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ g ∧ a+b+g = 1 ∧ a < 1 ∧ b < 1 ∧ g < 1 ∧
      p - q i = b • (q j-q i) + g • (q k-q i) := by
  have H := junction_mem_hull hc hp heq hcut
  have he : range q = ({q i,q j,q k} : Set Plane) := by
    ext x
    simp only [mem_range,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨m,rfl⟩
      have : m = i ∨ m = j ∨ m = k := by omega
      rcases this with rfl | rfl | rfl <;> tauto
    · rintro (rfl | rfl | rfl) <;> exact ⟨_,rfl⟩
  rw [he,← convexJoin_singleton_segment,mem_convexJoin] at H
  obtain ⟨v,hv,m,⟨b,g,hb,hg,hbg,hm⟩,a,d,ha,hd,had,hp'⟩ := H
  obtain rfl : v = q i := hv
  rw [← hm] at hp'
  have habg : a+d*b+d*g = 1 := by nlinarith
  have hb' := mul_nonneg hd hb
  have hg' := mul_nonneg hd hg
  rw [smul_add,smul_smul,smul_smul] at hp'
  have small (s t u : ℝ) (X Y Z : Plane) (ht : 0 ≤ t) (hu : 0 ≤ u)
      (hs : s+t+u = 1) (hne : X ≠ p) (h : s • X + t • Y + u • Z = p) : s < 1 := by
    by_contra! h'
    have h1 : s = 1 := by linarith
    have h2 : t = 0 := by linarith
    have h3 : u = 0 := by linarith
    exact hne (by simpa [h1,h2,h3] using h)
  refine ⟨a,d*b,d*g,ha,hb',hg',habg,?_,?_,?_,?_⟩
  · apply small _ _ _ _ _ _ hb' hg' habg (hcut.2.1 i).2.1
    simpa [add_assoc] using hp'
  · apply small _ a (d*g) (q j) (q i) (q k) ha hg' (by linarith) (hcut.2.1 j).2.1
    simpa [add_assoc,add_left_comm,add_comm] using hp'
  · apply small _ a (d*b) (q k) (q i) (q j) ha hb' (by linarith) (hcut.2.1 k).2.1
    simpa [add_assoc,add_left_comm,add_comm] using hp'
  · rw [← hp']
    ext l
    simp only [PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    linear_combination habg * q i l

lemma volume_of_three_sectors {K : Set Plane} {p : Plane} {q : Fin 3 → Plane}
    {P S : Fin 3 → Set Plane} (hp : p ∈ interior K) (heq : Equipartition K P)
    (hcut : Cuts K p q P) (hconn : ∀ i, IsPreconnected (S i))
    (hsub : ∀ i, S i ⊆ interior K)
    (hfree : ∀ i j, Disjoint (S i) (segment ℝ p (q j)))
    (hcov : ∀ᵐ x : Plane, x ∈ K → ∃ i, x ∈ S i) :
    ∀ i, volume (S i) = volume K / 3 := by
  choose f hf using fun i => connected_in_one_piece heq hcut (hconn i) (hsub i) (hfree i)
  have hPK (i : Fin 3) : P i ⊆ K := by
    rw [← heq.1]
    exact subset_iUnion P i
  have hsur : Function.Surjective f := by
    intro j
    have hpos := isOpen_interior.measure_pos volume (interior_dense_piece hp heq j).1
    obtain ⟨x,hx,hx'⟩ := ((frequently_ae_mem_iff.mpr hpos.ne').and_eventually hcov).exists
    obtain ⟨i,hi⟩ := hx' (hPK j (interior_subset hx))
    refine ⟨i,?_⟩
    by_contra hn
    exact disjoint_left.mp (heq.2.2 hn) (hf i hi) hx
  have hinj := Finite.injective_iff_surjective.mpr hsur
  intro i
  rw [← (heq.2.1 (f i)).2.2]
  apply measure_congr
  have hnull := (heq.2.1 (f i)).2.1.addHaar_frontier volume
  have hfr : ∀ᵐ x : Plane, x ∉ frontier (P (f i)) := by simpa [ae_iff] using hnull
  filter_upwards [hcov,hfr] with x hx hxf
  change (x ∈ S i) = (x ∈ P (f i))
  apply propext
  constructor
  · exact fun h => interior_subset (hf i h)
  · intro h
    have hxi : x ∈ interior (P (f i)) := by
      by_contra H
      exact hxf ⟨subset_closure h,H⟩
    obtain ⟨j,hj⟩ := hx (hPK _ h)
    have hji : j = i := by
      by_contra hji
      exact disjoint_left.mp (heq.2.2 (hinj.ne hji)) (hf j hj) hxi
    exact hji ▸ hj

def sector (K : Set Plane) (p A B : Plane) : Set Plane :=
  interior K ∩ ({x | 0 < cross2 (A-p) (x-p)} ∩ {x | cross2 (B-p) (x-p) < 0})

lemma sector_convex {K : Set Plane} (hc : Convex ℝ K) (p A B : Plane) :
    Convex ℝ (sector K p A B) := by
  have hg (V : Plane) : {x : Plane | 0 < cross2 V (x-p)} =
      {x | crossForm V p < crossForm V x} := by
    ext x
    simp [crossForm,cross2_sub_right]
  have hl (V : Plane) : {x : Plane | cross2 V (x-p) < 0} =
      {x | crossForm V x < crossForm V p} := by
    ext x
    simp [crossForm,cross2_sub_right]
  rw [sector,hg,hl]
  exact hc.interior.inter ((convex_halfSpace_gt (crossForm _).isLinear _).inter
    (convex_halfSpace_lt (crossForm _).isLinear _))

lemma sector_avoids {K : Set Plane} {p A B C : Plane}
    (h : cross2 (A-p) (C-p) ≤ 0 ∨ 0 ≤ cross2 (B-p) (C-p)) :
    Disjoint (sector K p A B) (segment ℝ p C) := by
  apply disjoint_left.mpr
  rintro x ⟨_,ha,hb⟩ ⟨s,t,_,ht,hst,hx⟩
  change 0 < cross2 (A-p) (x-p) at ha
  change cross2 (B-p) (x-p) < 0 at hb
  have hv : x-p = t • (C-p) := by
    rw [← hx]
    ext i
    simp only [PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    linear_combination hst * p i
  rw [hv,cross2_smul_right] at ha hb
  rcases h with h | h
  · exact ha.not_ge (mul_nonpos_of_nonneg_of_nonpos ht h)
  · exact hb.not_ge (mul_nonneg ht h)


private lemma weighted_pos {a b c u v w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a+b+c = 1) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    0 < a*u+b*v+c*w := by
  have H : 0 < a ∨ 0 < b ∨ 0 < c := by by_contra! h; linarith
  rcases H with h|h|h <;> positivity

lemma original_sector_volume {K : Set Plane} (hc : Convex ℝ K) {p : Plane}
    {q : Fin 3 → Plane} {P : Fin 3 → Set Plane} (hp : p ∈ interior K)
    (heq : Equipartition K P) (hcut : Cuts K p q P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hD : 0 < cross2 (q j-q i) (q k-q i)) :
    volume (sector K p (q i) (q j)) = volume K / 3 ∧
    volume (sector K p (q j) (q k)) = volume K / 3 ∧
    volume (sector K p (q k) (q i)) = volume K / 3 := by
  obtain ⟨a,b,g,ha,hb,hg,hs,_,_,_,hr⟩ := junction_weights hc hp heq hcut hij hik hjk
  let A := q i
  let B := q j
  let C := q k
  change p-A = b • (B-A) + g • (C-A) at hr
  have hp' : p = A + (b • (B-A) + g • (C-A)) := by rw [← hr]; abel
  have H₀ : cross2 (A-p) (B-p) = g * cross2 (B-A) (C-A) := by
    rw [hp']
    simp [cross2]
    ring
  have H₁ : cross2 (B-p) (C-p) = a * cross2 (B-A) (C-A) := by
    rw [hp',show a = 1-b-g by linarith]
    simp [cross2]
    ring
  have H₂ : cross2 (C-p) (A-p) = b * cross2 (B-A) (C-A) := by
    rw [hp']
    simp [cross2]
    ring
  have h0 := H₀.ge.trans' (mul_nonneg hg hD.le)
  have h1 := H₁.ge.trans' (mul_nonneg ha hD.le)
  have h2 := H₂.ge.trans' (mul_nonneg hb hD.le)
  let S := ![sector K p A B,sector K p B C,sector K p C A]
  have hu := volume_of_three_sectors (S := S) hp heq hcut
    (by intro m; fin_cases m <;> apply (sector_convex hc ..).isPreconnected)
    (by intro m; fin_cases m <;> exact inter_subset_left)
  have free : ∀ m n, Disjoint (S m) (segment ℝ p (q n)) := by
    intro m n
    have H : n = i ∨ n = j ∨ n = k := by omega
    rcases H with rfl | rfl | rfl <;> fin_cases m <;> apply sector_avoids
    all_goals first
      | exact Or.inl (cross2_self _).le
      | exact Or.inr (cross2_self _).ge
      | exact Or.inr h0 | exact Or.inr h1 | exact Or.inr h2
  have aeL (m : Fin 3) : ∀ᵐ x : Plane, cross2 (q m-p) (x-p) ≠ 0 := by
    simpa only [ae_iff,not_not] using cross_line_null (sub_ne_zero.mpr (hcut.2.1 m).2.1) p
  have aeF : ∀ᵐ x : Plane, x ∉ frontier K := by simpa [ae_iff] using hc.addHaar_frontier volume
  have H := hu free (by
    filter_upwards [aeL i,aeL j,aeL k,aeF] with x hx₀ hx₁ hx₂ hfr
    intro hx
    have hi : x ∈ interior K := by
      by_contra hh
      exact hfr ⟨subset_closure hx,hh⟩
    change cross2 (A-p) (x-p) ≠ 0 at hx₀
    change cross2 (B-p) (x-p) ≠ 0 at hx₁
    change cross2 (C-p) (x-p) ≠ 0 at hx₂
    have hsum : a * cross2 (A-p) (x-p) + b * cross2 (B-p) (x-p) +
        g * cross2 (C-p) (x-p) = 0 := by
      rw [← cross2_smul_left,← cross2_smul_left,← cross2_smul_left,
        ← cross2_add_left,← cross2_add_left]
      have hv : a • (A-p) + b • (B-p) + g • (C-p) = 0 := by
        rw [hp',show a = 1-b-g by linarith]
        module
      simp [hv,cross2]
    rcases lt_or_gt_of_ne hx₀ with hA | hA <;>
      rcases lt_or_gt_of_ne hx₁ with hB | hB <;>
      rcases lt_or_gt_of_ne hx₂ with hC | hC
    all_goals first
      | exact ⟨0,hi,hA,hB⟩ | exact ⟨1,hi,hB,hC⟩ | exact ⟨2,hi,hC,hA⟩
      | linarith only [hsum,weighted_pos ha hb hg hs hA hB hC]
      | linarith only [hsum,weighted_pos ha hb hg hs (neg_pos.mpr hA) (neg_pos.mpr hB)
          (neg_pos.mpr hC)])
  exact ⟨H 0,H 1,H 2⟩


lemma supporting_form {K : Set Plane} (hc : Convex ℝ K) {A p : Plane}
    (hA : A ∈ frontier K) (hp : p ∈ interior K) :
    ∃ f : Plane →L[ℝ] ℝ, (∀ x ∈ closure K, 0 ≤ f (x-A)) ∧
      ∀ x ∈ interior K, 0 < f (x-A) := by
  obtain ⟨f,hf⟩ := geometric_hahn_banach_point_open hc.interior isOpen_interior hA.2
  refine ⟨f,?_,fun x hx => by simpa using hf x hx⟩
  have H : closure (interior K) ⊆ {x | f A ≤ f x} :=
    (isClosed_le continuous_const f.continuous).closure_subset_iff.mpr (fun x hx => (hf x hx).le)
  rw [hc.closure_interior_eq_closure_of_nonempty_interior ⟨p,hp⟩] at H
  exact fun x hx => by simpa using H hx

lemma triangle_coords_iff {p A B X : Plane} {l m : ℝ} (hd : cross2 (A-p) (B-p) ≠ 0)
    (hx : X-p = l • (A-p) + m • (B-p)) :
    X ∈ convexHull ℝ ({p,A,B} : Set Plane) ↔ 0 ≤ l ∧ 0 ≤ m ∧ l+m ≤ 1 := by
  constructor
  · intro h
    rw [← convexJoin_singleton_segment,mem_convexJoin] at h
    obtain ⟨v,hv,y,⟨c,d,hc,hd',hcd,hy⟩,a,b,ha,hb,hab,he⟩ := h
    change v = p at hv
    subst v
    have H : l • (A-p) + m • (B-p) = (b*c) • (A-p) + (b*d) • (B-p) := by
      rw [← hx,← he,← hy]
      ext i
      simp only [PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      linear_combination hab*p i + b*hcd*p i
    have H₁ := congrArg (fun v => cross2 v (B-p)) H
    have H₂ := congrArg (cross2 (A-p)) H
    simp only [cross2_add_left,cross2_smul_left,cross2_add_right,cross2_smul_right,
      cross2_self,mul_zero,zero_add,add_zero] at H₁ H₂
    have hl := mul_right_cancel₀ hd H₁
    have hm := mul_right_cancel₀ hd H₂
    rw [hl,hm]
    exact ⟨by positivity,by positivity,by nlinarith⟩
  · rintro ⟨hl,hm,hs⟩
    convert mem_triangle (O := p) (B := A) (D := B) hl hm hs using 1
    rw [eq_add_of_sub_eq hx]
    module

private lemma sector_coords {X p A B : Plane} {l m : ℝ}
    (hx : X-p = l • (A-p) + m • (B-p)) :
    cross2 (A-p) (X-p) = m * cross2 (A-p) (B-p) ∧
    cross2 (B-p) (X-p) = -l * cross2 (A-p) (B-p) ∧
    cross2 (B-A) (X-A) = (1-l-m) * cross2 (A-p) (B-p) := by
  rw [eq_add_of_sub_eq hx]
  simp [cross2]
  constructor
  · ring
  constructor <;> ring

private lemma cap_coordinate_pos {K : Set Plane} (hc : Convex ℝ K)
    {A B p X : Plane} (hA : A ∈ frontier K) (hB : B ∈ closure K)
    (hp : p ∈ interior K) (hX : X ∈ K) {l m : ℝ}
    (hx : X-p = l • (A-p) + m • (B-p)) (hs : 1 < l+m) : 0 < m := by
  obtain ⟨f,hf,hf'⟩ := supporting_form hc hA hp
  have H : X-A = (1-l-m) • (p-A) + m • (B-A) := by rw [eq_add_of_sub_eq hx]; module
  have H' := hf X (subset_closure hX)
  rw [H,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at H'
  by_contra! h
  linarith only [H',mul_neg_of_neg_of_pos (show 1-l-m < 0 by linarith) (hf' p hp),
    mul_nonpos_of_nonpos_of_nonneg h (hf B hB)]

lemma ae_not_on_line {d : Plane} (hd : d ≠ 0) (p : Plane) :
    ∀ᵐ x : Plane, cross2 d (x-p) ≠ 0 := by
  simpa only [ae_iff,not_not] using cross_line_null hd p

lemma measurable_swept {K : Set Plane} (hK : IsCompact K) (O v : Plane) :
    MeasurableSet (swept K O v) := hK.measurableSet.inter ((isClosed_le
      ((crossForm v).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet)

lemma sector_cap_area {K : Set Plane} (hk : IsCompact K) (hc : Convex ℝ K)
    {p A B : Plane} (hp : p ∈ interior K) (hA : A ∈ frontier K) (hB : B ∈ frontier K)
    (hAB : A ≠ B) (hd : 0 ≤ cross2 (A-p) (B-p)) :
    volume.real (sector K p A B) =
      volume.real (swept K A (B-A)) + cross2 (A-p) (B-p) / 2 := by
  have hA0 : A-p ≠ 0 := sub_ne_zero.mpr (fun h => hA.2 (h ▸ hp))
  have hB0 : B-p ≠ 0 := sub_ne_zero.mpr (fun h => hB.2 (h ▸ hp))
  have hBA := sub_ne_zero.mpr hAB.symm
  have hfr : ∀ᵐ x : Plane, x ∉ frontier K := by simpa [ae_iff] using hc.addHaar_frontier volume
  rcases hd.eq_or_lt with hz | hpos
  · have H : cross2 (B-A) (p-A) = 0 := by
      unfold cross2 at hz ⊢
      simp only [PiLp.sub_apply] at hz ⊢
      linear_combination -hz
    obtain ⟨t,ht⟩ := multiple_of_cross_zero hBA H
    obtain ⟨fa,ha,ha'⟩ := supporting_form hc hA hp
    obtain ⟨fb,hb,hb'⟩ := supporting_form hc hB hp
    have ht0 : 0 < t := by
      have hh := ha' p hp
      rw [ht,map_smul,smul_eq_mul] at hh
      exact pos_of_mul_pos_left hh (ha B hB.1)
    have hpb : p-B = (1-t) • (A-B) := by
      rw [eq_add_of_sub_eq ht]
      module
    have ht1 : 0 < 1-t := by
      have hh := hb' p hp
      rw [hpb,map_smul,smul_eq_mul] at hh
      exact pos_of_mul_pos_left hh (hb A hA.1)
    have he : sector K p A B =ᵐ[volume] swept K A (B-A) := by
      filter_upwards [hfr,ae_not_on_line hBA A] with x hx hline
      have htri := eq_add_of_sub_eq ht
      have hL : cross2 (A-p) (x-p) = -t * cross2 (B-A) (x-A) := by
        rw [htri]
        simp [cross2]
        ring
      have hR : cross2 (B-p) (x-p) = (1-t) * cross2 (B-A) (x-A) := by
        rw [htri]
        simp [cross2]
        ring
      change (_ ∧ 0 < cross2 (A-p) (x-p) ∧ cross2 (B-p) (x-p) < 0) =
        (_ ∧ cross2 (B-A) (x-A) ≤ 0)
      rw [hL,hR]
      apply propext
      constructor
      · rintro ⟨hi,_,hh⟩
        exact ⟨interior_subset hi,(neg_of_mul_neg_right hh ht1.le).le⟩
      · rintro ⟨hkx,hh⟩
        have hlt := lt_of_le_of_ne hh hline
        refine ⟨?_,mul_pos_of_neg_of_neg (neg_neg_of_pos ht0) hlt,mul_neg_of_pos_of_neg ht1 hlt⟩
        by_contra h
        exact hx ⟨subset_closure hkx,h⟩
    simp [measureReal_def,measure_congr he,← hz]
  · let T := convexHull ℝ ({p,A,B} : Set Plane)
    have htK : T ⊆ K := convexHull_min (insert_subset (interior_subset hp)
      (insert_subset (hk.isClosed.closure_eq ▸ hA.1)
        (singleton_subset_iff.mpr (hk.isClosed.closure_eq ▸ hB.1)))) hc
    have hT : IsCompact T := ((finite_singleton B).insert A |>.insert p).isCompact_convexHull ℝ
    have full : sector K p A B =ᵐ[volume] (swept K A (B-A) ∪ T : Set Plane) := by
      filter_upwards [hfr,ae_not_on_line hA0 p,ae_not_on_line hB0 p,ae_not_on_line hBA A]
        with x hxf hLA hLB hLC
      obtain ⟨l,m,hr⟩ : ∃ l m : ℝ, x-p = l • (A-p) + m • (B-p) :=
        ⟨_,_,coordinates hpos.ne' (x-p)⟩
      obtain ⟨h0,h1,h2⟩ := sector_coords hr
      have hmem := triangle_coords_iff hpos.ne' hr
      have hswap : x-p = m • (B-p) + l • (A-p) := by rw [hr,add_comm]
      change (x ∈ interior K ∧ 0 < cross2 (A-p) (x-p) ∧ cross2 (B-p) (x-p) < 0) =
        ((x ∈ K ∧ cross2 (B-A) (x-A) ≤ 0) ∨ x ∈ T)
      change x ∈ T ↔ _ at hmem
      rw [h0,h1,h2,hmem]
      rw [h0] at hLA
      rw [h1] at hLB
      rw [h2] at hLC
      apply propext
      constructor
      · rintro ⟨hi,hm,hl⟩
        by_cases hs : l+m ≤ 1
        · exact Or.inr ⟨by nlinarith [neg_of_mul_neg_left hl hpos.le],
            (pos_of_mul_pos_left hm hpos.le).le,hs⟩
        · exact Or.inl ⟨interior_subset hi,mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le⟩
      · intro H
        have hkx : x ∈ K := H.elim And.left (fun h => htK (hmem.mpr h))
        have hi : x ∈ interior K := by by_contra h; exact hxf ⟨subset_closure hkx,h⟩
        refine ⟨hi,?_⟩
        rcases H with ⟨_,hs⟩ | ⟨hl,hm,_⟩
        · have hs' : 1 < l+m := by
            have := neg_of_mul_neg_left (lt_of_le_of_ne hs hLC) hpos.le
            linarith
          exact ⟨mul_pos (cap_coordinate_pos hc hA hB.1 hp hkx hr hs') hpos,
            mul_neg_of_neg_of_pos (neg_neg_of_pos (cap_coordinate_pos hc hB hA.1 hp hkx hswap
              (by linarith))) hpos⟩
        · exact ⟨lt_of_le_of_ne (mul_nonneg hm hpos.le) hLA.symm,
            lt_of_le_of_ne (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) hpos.le) hLB⟩
    have dis : AEDisjoint volume (swept K A (B-A)) T := by
      apply measure_mono_null _ (cross_line_null hBA A)
      rintro x ⟨hxS,hxT⟩
      have hr := coordinates hpos.ne' (x-p)
      have hm := (triangle_coords_iff hpos.ne' hr).mp hxT
      have hside := (sector_coords hr).2.2
      have hle : cross2 (B-A) (x-A) ≤ 0 := hxS.2
      exact le_antisymm hle (hside.ge.trans' (mul_nonneg (by linarith [hm.2.2]) hpos.le))
    have hfin : volume (swept K A (B-A)) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hk.measure_ne_top
    rw [measureReal_def,measure_congr full,measure_union₀ hT.measurableSet.nullMeasurableSet dis,
      ENNReal.toReal_add hfin hT.measure_ne_top]
    rw [show volume T = _ from triangle_volume p A B,abs_of_pos hpos,
      ENNReal.toReal_ofReal (div_nonneg hpos.le (by norm_num))]
    rfl


def low (v : Plane) : Set Plane := {x | cross2 v x ≤ 0}
def high (v : Plane) : Set Plane := {x | 0 ≤ cross2 v x}

lemma swept_zero (K : Set Plane) (v : Plane) : swept K 0 v = K ∩ low v := by
  simp [swept,low]

lemma closed_low (v : Plane) : IsClosed (low v) :=
  isClosed_le (crossForm v).continuous_of_finiteDimensional continuous_const

lemma closed_high (v : Plane) : IsClosed (high v) :=
  isClosed_le continuous_const (crossForm v).continuous_of_finiteDimensional

lemma interior_low {v : Plane} (hv : v ≠ 0) : interior (low v) = {x | cross2 v x < 0} := by
  let f := (crossForm v).toContinuousLinearMap
  have hn : f ≠ 0 := fun h => crossForm_ne_zero hv (congrArg ContinuousLinearMap.toLinearMap h)
  change interior (f ⁻¹' Iic 0) = f ⁻¹' Iio 0
  rw [← (f.isOpenMap_of_ne_zero hn).preimage_interior_eq_interior_preimage f.continuous,interior_Iic]

lemma interior_high {v : Plane} (hv : v ≠ 0) : interior (high v) = {x | 0 < cross2 v x} := by
  let f := (crossForm v).toContinuousLinearMap
  have hn : f ≠ 0 := fun h => crossForm_ne_zero hv (congrArg ContinuousLinearMap.toLinearMap h)
  change interior (f ⁻¹' Ici 0) = f ⁻¹' Ioi 0
  rw [← (f.isOpenMap_of_ne_zero hn).preimage_interior_eq_interior_preimage f.continuous,interior_Ici]

lemma half_area_sum {K : Set Plane} (hk : IsCompact K) {v : Plane} (hv : v ≠ 0) :
    volume.real (K ∩ low v) + volume.real (K ∩ high v) = volume.real K := by
  have hdis : AEDisjoint volume (K ∩ low v) (K ∩ high v) := by
    apply measure_mono_null _ (cross_line_null hv 0)
    rintro x ⟨⟨_,hl⟩,_,hr⟩
    simpa using le_antisymm hl hr
  have he : (K ∩ low v) ∪ (K ∩ high v) = K := by
    ext x
    change ((_ ∧ cross2 v x ≤ 0) ∨ (_ ∧ 0 ≤ cross2 v x)) ↔ x ∈ K
    rcases le_total (cross2 v x) 0 with h|h <;> tauto
  rw [← measureReal_union₀ (hk.measurableSet.inter (closed_high v).measurableSet).nullMeasurableSet
    hdis (measure_ne_top_of_subset inter_subset_left hk.measure_ne_top)
    (measure_ne_top_of_subset inter_subset_left hk.measure_ne_top),he]

lemma exists_exit {K : Set Plane} (hk : IsCompact K) (hc : Convex ℝ K)
    {d : Plane} (hd : d ≠ 0) (hO : 0 ∈ K) {f : Plane →L[ℝ] ℝ}
    (hf : ∀ x ∈ interior K, 0 < f x) (hfd : 0 ≤ f d)
    (hlo : 0 < volume.real (K ∩ low d)) (hhi : volume.real (K ∩ low d) < volume.real K) :
    ∃ r : ℝ, 0 < r ∧ r • d ∈ frontier K ∧ openSegment ℝ 0 (r • d) ⊆ interior K ∧
      0 < f d ∧ ∀ x ∈ interior K, cross2 d x = 0 ↔ x ∈ segment ℝ 0 (r • d) := by
  have hnull : ∀ᵐ x : Plane, x ∉ frontier K ∧ cross2 d x ≠ 0 := by
    have H : ∀ᵐ x : Plane, x ∉ frontier K := by simpa [ae_iff] using hc.addHaar_frontier volume
    simpa using H.and (ae_not_on_line hd 0)
  have sides (S : Set Plane) (hs : 0 < volume.real S) : ∃ x ∈ S, x ∉ frontier K ∧ cross2 d x ≠ 0 :=
    ((frequently_ae_mem_iff.mpr (fun h => by simp [measureReal_def,h] at hs)).and_eventually hnull).exists
  obtain ⟨a,⟨ha,hal⟩,haf,_⟩ := sides _ hlo
  obtain ⟨b,⟨hb,hbh⟩,hbf,_⟩ := sides (K ∩ high d) (by linarith [half_area_sum hk hd])
  have hai : a ∈ interior K := by by_contra h; exact haf ⟨subset_closure ha,h⟩
  have hbi : b ∈ interior K := by by_contra h; exact hbf ⟨subset_closure hb,h⟩
  obtain ⟨y,hy,hy0⟩ := hc.interior.isPreconnected.intermediate_value hai hbi
    (crossForm d).continuous_of_finiteDimensional.continuousOn (show 0 ∈ Icc _ _ from ⟨hal,hbh⟩)
  obtain ⟨u,hu⟩ := multiple_of_cross_zero hd hy0
  have hypos := hf y hy
  rw [hu,map_smul,smul_eq_mul] at hypos
  have hu0 := pos_of_mul_pos_left hypos hfd
  have hfpos := pos_of_mul_pos_right hypos hu0.le
  let L : ℝ → Plane := fun t => t • d
  have hemb : Topology.IsClosedEmbedding L := isClosedEmbedding_smul_left hd
  have huK : u ∈ L ⁻¹' K := by change u • d ∈ K; rw [← hu]; exact interior_subset hy
  obtain ⟨r,hr,hmax⟩ := (hemb.isCompact_preimage hk).exists_isGreatest
    (show (L ⁻¹' K).Nonempty from ⟨u,huK⟩)
  have hur : u ≤ r := hmax huK
  have hr0 := hu0.trans_le hur
  have hfr : L r ∈ frontier K := by
    refine ⟨subset_closure hr,?_⟩
    intro hi
    have H : ∀ᶠ t in nhdsWithin r (Ioi r), L t ∈ interior K :=
      (hemb.continuous.continuousAt.eventually_mem (isOpen_interior.mem_nhds hi)).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨t,ht,ht'⟩ := (H.and self_mem_nhdsWithin).exists
    exact (hmax (show L t ∈ K from interior_subset ht)).not_gt ht'
  refine ⟨r,hr0,hfr,?_,hfpos,?_⟩
  · have hyline : y ∈ range (AffineMap.lineMap (0 : Plane) (r • d) : ℝ → Plane) := by
      refine ⟨u/r,?_⟩
      simp [AffineMap.lineMap_apply,smul_smul,hr0.ne',hu]
    exact (openSegment_subset_union _ _ hyline).trans (insert_subset_iff.mpr
      ⟨hy,union_subset (hc.openSegment_self_interior_subset_interior hO hy)
        (hc.openSegment_interior_self_subset_interior hy hr)⟩)
  · intro x hx
    constructor
    · intro h
      obtain ⟨t,rfl⟩ := multiple_of_cross_zero hd h
      have ht := hf _ hx
      rw [map_smul,smul_eq_mul] at ht
      have ht0 := pos_of_mul_pos_left ht hfpos.le
      have htr := hmax (show L t ∈ K from interior_subset hx)
      refine ⟨1-t/r,t/r,by have := (div_le_one hr0).mpr htr; linarith,by positivity,by ring,?_⟩
      simp [smul_smul,hr0.ne']
    · rintro ⟨a,b,_,_,_,he⟩
      simp [← he,cross2_smul_right,cross2_self]


lemma wedge_as_halfplanes {U V : Plane} (hd : 0 < cross2 U V) :
    wedge U V = high U ∩ low V := by
  ext x
  constructor
  · rintro ⟨l,m,hl,hm,rfl⟩
    change 0 ≤ cross2 U _ ∧ cross2 V _ ≤ 0
    simp only [cross2_add_right,cross2_smul_right,cross2_self,mul_zero,zero_add,add_zero]
    rw [cross2_antisymm V U]
    exact ⟨mul_nonneg hm hd.le,mul_nonpos_of_nonneg_of_nonpos hl (neg_nonpos.mpr hd.le)⟩
  · rintro ⟨hl,hr⟩
    change 0 ≤ cross2 U x at hl
    change cross2 V x ≤ 0 at hr
    refine ⟨_,_,div_nonneg ?_ hd.le,div_nonneg hl hd.le,coordinates hd.ne' x⟩
    rw [cross2_antisymm]
    linarith

lemma ordered_sides {U V x : Plane} {f : Plane →L[ℝ] ℝ}
    (hU : 0 ≤ f U) (hV : 0 ≤ f V) (hx : 0 < f x) (hd : 0 < cross2 U V) :
    cross2 U x ≤ 0 → cross2 V x < 0 := by
  intro hl
  by_contra! hr
  have H := congrArg f (coordinates hd.ne' x)
  simp only [map_add,map_smul,smul_eq_mul] at H
  rw [cross2_antisymm x V] at H
  linarith only [hx,H,mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hd.le) hU,
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hl hd.le) hV]

lemma wedge_area_diff {K : Set Plane} (hk : IsCompact K) (hc : Convex ℝ K)
    {f : Plane →L[ℝ] ℝ} (hf : ∀ x ∈ interior K, 0 < f x)
    {U V : Plane} (hU : 0 ≤ f U) (hV : 0 ≤ f V) (hd : 0 < cross2 U V) :
    volume.real (K ∩ wedge U V) = volume.real (K ∩ low V) - volume.real (K ∩ low U) := by
  have hU0 : U ≠ 0 := by rintro rfl; simp [cross2] at hd
  have hm := hk.measurableSet.inter ((closed_high U).inter (closed_low V)).measurableSet
  have hdis : AEDisjoint volume (K ∩ low U) (K ∩ (high U ∩ low V)) := by
    apply measure_mono_null _ (cross_line_null hU0 0)
    rintro x ⟨⟨_,hl⟩,_,hr,_⟩
    simpa using le_antisymm hl hr
  have he : (K ∩ low V : Set Plane) =ᵐ[volume] ((K ∩ low U) ∪ (K ∩ (high U ∩ low V)) : Set Plane) := by
    have hfr : ∀ᵐ x : Plane, x ∉ frontier K := by simpa [ae_iff] using hc.addHaar_frontier volume
    filter_upwards [hfr] with x hx
    apply propext
    change (x ∈ K ∧ cross2 V x ≤ 0) ↔
      (x ∈ K ∧ cross2 U x ≤ 0) ∨ (x ∈ K ∧ 0 ≤ cross2 U x ∧ cross2 V x ≤ 0)
    constructor
    · rintro ⟨hkx,h⟩
      rcases le_total (cross2 U x) 0 with h'|h' <;> tauto
    · rintro (⟨hkx,h⟩|⟨hkx,_,h⟩)
      · have hi : x ∈ interior K := by by_contra H; exact hx ⟨subset_closure hkx,H⟩
        exact ⟨hkx,(ordered_sides hU hV (hf x hi) hd h).le⟩
      · exact ⟨hkx,h⟩
  rw [wedge_as_halfplanes hd,eq_sub_iff_add_eq,add_comm,← measureReal_union₀ hm.nullMeasurableSet
    hdis (measure_ne_top_of_subset inter_subset_left hk.measure_ne_top)
    (measure_ne_top_of_subset inter_subset_left hk.measure_ne_top)]
  exact congrArg ENNReal.toReal (measure_congr he.symm)

lemma wedge_smul {U V : Plane} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    wedge (a • U) (b • V) = wedge U V := by
  ext x
  constructor
  · rintro ⟨l,m,hl,hm,he⟩
    exact ⟨l*a,m*b,by positivity,by positivity,by simpa only [smul_smul] using he⟩
  · rintro ⟨l,m,hl,hm,he⟩
    exact ⟨l/a,m/b,by positivity,by positivity,by simpa [smul_smul,ha.ne',hb.ne'] using he⟩

lemma wedge_symm (U V : Plane) : wedge U V = wedge V U := by
  ext x
  constructor <;> rintro ⟨l,m,hl,hm,he⟩ <;> exact ⟨m,l,hm,hl,he.trans (add_comm _ _)⟩

def chord (B D : Plane) (t : ℝ) : Plane := (1-t) • B + t • D

lemma chord_det (B D : Plane) (s t : ℝ) :
    cross2 (chord B D s) (chord B D t) = (t-s) * cross2 B D := by
  simp only [chord,cross2_add_left,cross2_add_right,cross2_smul_left,cross2_smul_right,cross2_self]
  rw [cross2_antisymm D B]
  ring

lemma chord_ne {B D : Plane} (hd : cross2 B D ≠ 0) (t : ℝ) : chord B D t ≠ 0 := by
  intro h
  have H := chord_det B D t (t+1)
  simp [h,cross2] at H
  exact hd (by simpa [cross2] using H.symm)

lemma chord_wedge_area {K : Set Plane} (hk : IsCompact K) (hc : Convex ℝ K)
    {f : Plane →L[ℝ] ℝ} (hf : ∀ x ∈ interior K, 0 < f x)
    {B D : Plane} (hB : 0 ≤ f B) (hD : 0 ≤ f D) (hd : 0 < cross2 B D)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    volume.real (K ∩ wedge (chord B D s) (chord B D t)) =
      volume.real (K ∩ low (chord B D t)) - volume.real (K ∩ low (chord B D s)) := by
  rcases hst.eq_or_lt with rfl|h
  · rw [sub_self]
    have H : volume (K ∩ wedge (chord B D s) (chord B D s)) = 0 := by
      apply measure_mono_null _ (cross_line_null (chord_ne hd.ne' s) 0)
      rintro x ⟨_,l,m,_,_,rfl⟩
      simp [cross2_add_right,cross2_smul_right,cross2_self]
    simp [measureReal_def,H]
  · have hf' (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) : 0 ≤ f (chord B D u) := by
      simp only [chord,map_add,map_smul,smul_eq_mul]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu') hB) (mul_nonneg hu hD)
    exact wedge_area_diff hk hc hf (hf' s hs (h.le.trans ht)) (hf' t (hs.trans h.le) ht)
      (by rw [chord_det]; exact mul_pos (sub_pos.mpr h) hd)


def fanPieces (K : Set Plane) (U V : Plane) : Fin 3 → Set Plane :=
  ![K ∩ low U,K ∩ (high U ∩ low V),K ∩ high V]

lemma make_boundary_partition {K : Set Plane} (hk : IsCompact K) (hc : Convex ℝ K)
    {U V : Plane} {f : Plane →L[ℝ] ℝ} (hf : ∀ x ∈ interior K, 0 < f x)
    (hu : 0 ≤ f U) (hv : 0 ≤ f V) (hd : 0 < cross2 U V)
    (hU : U ∈ frontier K) (hV : V ∈ frontier K)
    (hOU : openSegment ℝ 0 U ⊆ interior K) (hOV : openSegment ℝ 0 V ⊆ interior K)
    (heU : ∀ x ∈ interior K, cross2 U x = 0 ↔ x ∈ segment ℝ 0 U)
    (heV : ∀ x ∈ interior K, cross2 V x = 0 ↔ x ∈ segment ℝ 0 V)
    (hvolU : volume.real (K ∩ low U) = volume.real K / 3)
    (hvolV : volume.real (K ∩ low V) = 2 * volume.real K / 3) :
    Equipartition K (fanPieces K U V) ∧ Cuts K 0 ![U,V] (fanPieces K U V) := by
  let P := fanPieces K U V
  have hU0 : U ≠ 0 := by rintro rfl; simp [cross2] at hd
  have hV0 : V ≠ 0 := by rintro rfl; simp [cross2] at hd
  have hne : U ≠ V := by rintro rfl; simp [cross2_self] at hd
  have comp (i : Fin 3) : IsCompact (P i) := by
    fin_cases i
    · exact hk.inter_right (closed_low U)
    · exact hk.inter_right ((closed_high U).inter (closed_low V))
    · exact hk.inter_right (closed_high V)
  have conv (i : Fin 3) : Convex ℝ (P i) := by
    have H (v : Plane) : Convex ℝ (low v) := convex_halfSpace_le (crossForm v).isLinear _
    have G (v : Plane) : Convex ℝ (high v) := convex_halfSpace_ge (crossForm v).isLinear _
    fin_cases i
    · exact hc.inter (H U)
    · exact hc.inter ((G U).inter (H V))
    · exact hc.inter (G V)
  have hi0 : interior (P 0) = interior K ∩ {x | cross2 U x < 0} := by
    change interior (K ∩ low U) = _
    rw [interior_inter,interior_low hU0]
  have hi1 : interior (P 1) = interior K ∩ ({x | 0 < cross2 U x} ∩ {x | cross2 V x < 0}) := by
    change interior (K ∩ (high U ∩ low V)) = _
    rw [interior_inter,interior_inter,interior_high hU0,interior_low hV0]
  have hi2 : interior (P 2) = interior K ∩ {x | 0 < cross2 V x} := by
    change interior (K ∩ high V) = _
    rw [interior_inter,interior_high hV0]
  have hsplit (x : Plane) (hx : x ∈ interior K) := ordered_sides hu hv (hf x hx) hd
  change Equipartition K P ∧ Cuts K 0 ![U,V] P
  constructor
  · refine ⟨?_,?_,?_⟩
    · ext x
      simp only [Fin.exists_fin_succ,mem_iUnion,Fin.exists_fin_zero,or_false]
      change (_ ∧ cross2 U x ≤ 0 ∨ _ ∧ 0 ≤ cross2 U x ∧ cross2 V x ≤ 0 ∨ _ ∧ 0 ≤ cross2 V x) ↔ _
      rcases le_total (cross2 U x) 0 with h|h <;> rcases le_total (cross2 V x) 0 with h'|h' <;> tauto
    · intro i
      refine ⟨comp i,conv i,?_⟩
      apply (ENNReal.toReal_eq_toReal_iff' (comp i).measure_ne_top (ENNReal.div_ne_top hk.measure_ne_top (by norm_num))).mp
      rw [ENNReal.toReal_div]
      change volume.real (P i) = volume.real K / (3 : ENNReal).toReal
      norm_num
      fin_cases i
      · exact hvolU
      · have H := wedge_area_diff hk hc hf hu hv hd
        rw [wedge_as_halfplanes hd,hvolU,hvolV] at H
        change volume.real (K ∩ (high U ∩ low V)) = _
        linarith
      · change volume.real (K ∩ high V) = _
        linarith [half_area_sum hk hV0]
    · intro i j hij
      apply disjoint_left.mpr
      intro x hx hy
      have cases3 (n : Fin 3) : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;> first | exact hij rfl |
        (simp only [hi0,hi1,hi2,mem_inter_iff,mem_ofPred_eq] at hx hy
         first | exact hx.2.not_ge hy.2.1.le | exact hy.2.not_ge hx.2.1.le |
           exact hx.2.2.not_ge hy.2.le | exact hy.2.2.not_ge hx.2.le |
           exact (hsplit x hx.1 hx.2.le).not_ge hy.2.le | exact (hsplit x hy.1 hy.2.le).not_ge hx.2.le)
  · refine ⟨?_,?_,?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | exact (hne h).elim | exact (hne h.symm).elim
    · intro i
      fin_cases i
      · exact ⟨hU,hU0,hOU⟩
      · exact ⟨hV,hV0,hOV⟩
    · ext x
      by_cases hx : x ∈ interior K
      · simp only [mem_inter_iff,hx,true_and,mem_iUnion]
        have hKx := interior_subset hx
        have hfront (i : Fin 3) : x ∈ frontier (P i) ↔ x ∈ P i ∧ x ∉ interior (P i) := by
          rw [frontier,(comp i).isClosed.closure_eq,mem_sdiff]
        simp only [Fin.exists_fin_succ,Fin.exists_fin_zero,or_false,hfront]
        change (x ∈ P 0 ∧ x ∉ interior (P 0) ∨ x ∈ P 1 ∧ x ∉ interior (P 1) ∨
          x ∈ P 2 ∧ x ∉ interior (P 2)) ↔ x ∈ segment ℝ 0 U ∨ x ∈ segment ℝ 0 V
        rw [hi0,hi1,hi2,← heU x hx,← heV x hx]
        change ((x ∈ K ∧ cross2 U x ≤ 0) ∧ ¬(x ∈ interior K ∧ cross2 U x < 0) ∨
          (x ∈ K ∧ 0 ≤ cross2 U x ∧ cross2 V x ≤ 0) ∧
            ¬(x ∈ interior K ∧ 0 < cross2 U x ∧ cross2 V x < 0) ∨
          (x ∈ K ∧ 0 ≤ cross2 V x) ∧ ¬(x ∈ interior K ∧ 0 < cross2 V x)) ↔ _
        simp only [hx,hKx,true_and,not_lt]
        grind only
      · simp [hx]


lemma angular_bounds {K : Set Plane} (hc : Convex ℝ K) {B D R : Plane}
    (hO : 0 ∈ K) (hB : B ∈ K) (hD : D ∈ K) (hR : R ∈ K) (hR0 : R ≠ 0)
    (hmax : ∀ t : ℝ, 1 < t → t • R ∉ K) {z w u : ℝ}
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hzw : 1 ≤ z+w) (he : R = z • B + w • D)
    (hd : cross2 B D ≠ 0) (hK : IsCompact K)
    (harea : volume.real (K ∩ wedge B R) = u*(|cross2 B D|/2)) :
    w ≤ u ∧ u ≤ w*(z+u) := by
  have hd' : 0 < |cross2 B D|/2 := by positivity
  have hu : 0 ≤ u := nonneg_of_mul_nonneg_left (harea ▸ measureReal_nonneg) hd'
  have hfin : volume (K ∩ wedge B R) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hK.measure_ne_top
  constructor
  · have H := measureReal_mono (μ := volume) (wedge_triangle_lower hc hO hB hR) hfin
    rw [harea,measureReal_def,triangle_volume,sub_zero,sub_zero,he,cross2_add_right,cross2_smul_right,
      cross2_smul_right,cross2_self,mul_zero,zero_add,abs_mul,abs_of_nonneg hw,
      ENNReal.toReal_ofReal (by positivity)] at H
    exact le_of_mul_le_mul_right (by linarith : w*(|cross2 B D|/2) ≤ u*(|cross2 B D|/2)) hd'
  · apply swept_area_upper hc hD hR0 hmax hz hw hzw he hd hu
    rw [← harea,measureReal_def,ENNReal.ofReal_toReal hfin]

private structure Endpoint (K : Set Plane) (B D : Plane) (t u v : ℝ) (R : Plane) (r z w : ℝ)
    : Prop where
  rpos : 0 < r
  ray : R = r • chord B D t
  frontier_mem : R ∈ frontier K
  open_inside : openSegment ℝ 0 R ⊆ interior K
  line_iff : ∀ x ∈ interior K, cross2 R x = 0 ↔ x ∈ segment ℝ 0 R
  coords : R = z • B + w • D
  hz : 0 ≤ z
  hw : 0 ≤ w
  hsum : 1 ≤ z+w
  hw_bound : w ≤ u
  hz_bound : z ≤ v
  hu_bound : u ≤ w*(z+u)
  hv_bound : v ≤ z*(w+v)

private lemma make_endpoint {K : Set Plane} (hk : IsCompact K) (hc : Convex ℝ K)
    {B D : Plane} (hO : 0 ∈ K) (hB : B ∈ K) (hD : D ∈ K) (hd : 0 < cross2 B D)
    {f : Plane →L[ℝ] ℝ} (hf : ∀ x ∈ interior K, 0 < f x) (hfB : 0 ≤ f B) (hfD : 0 ≤ f D)
    {t u v : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hl : 0 < volume.real (K ∩ low (chord B D t)))
    (hh : volume.real (K ∩ low (chord B D t)) < volume.real K)
    (hu : volume.real (K ∩ low (chord B D t)) - volume.real (K ∩ low B) = u*(cross2 B D/2))
    (hv : volume.real (K ∩ low D) - volume.real (K ∩ low (chord B D t)) = v*(cross2 B D/2)) :
    ∃ R r z w, Endpoint K B D t u v R r z w := by
  let d := chord B D t
  have hd0 := chord_ne hd.ne' t
  have hfd : 0 ≤ f d := by
    simp only [d,chord,map_add,map_smul,smul_eq_mul]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') hfB) (mul_nonneg ht hfD)
  obtain ⟨r,hr,hfr,hop,_,hline⟩ := exists_exit hk hc hd0 hO hf hfd hl hh
  let R := r • d
  let z := r*(1-t)
  let w := r*t
  have hre : R = z • B + w • D := by simp [R,d,z,w,chord,smul_add,smul_smul]
  have hz : 0 ≤ z := mul_nonneg hr.le (sub_nonneg.mpr ht')
  have hw : 0 ≤ w := mul_nonneg hr.le ht
  have hR0 : R ≠ 0 := smul_ne_zero hr.ne' hd0
  have hmax := radial_exit hc hfr hop
  have hs := radial_coefficients_ge_one hc hB hD hR0 hmax hz hw hre
  have HR : R ∈ K := hk.isClosed.closure_eq ▸ hfr.1
  have hu' := chord_wedge_area hk hc hf hfB hfD hd (s := 0) le_rfl ht ht'
  have hv' := chord_wedge_area hk hc hf hfB hfD hd ht ht' (le_refl 1)
  have he₀ : chord B D 0 = B := by simp [chord]
  have he₁ : chord B D 1 = D := by simp [chord]
  rw [he₀,hu] at hu'
  rw [he₁,hv] at hv'
  have H := angular_bounds hc hO hB hD HR hR0 hmax hz hw hs hre hd.ne' hk (u := u) (by
    have H := wedge_smul (U := B) (V := d) zero_lt_one hr
    rw [one_smul] at H
    rw [show wedge B R = wedge B d from H,abs_of_pos hd]
    exact hu')
  have hd' : cross2 D B = -cross2 B D := cross2_antisymm .. 
  have H' := angular_bounds hc hO hD hB HR hR0 hmax hw hz (by linarith) (hre.trans (add_comm _ _))
    (by rw [hd']; exact neg_ne_zero.mpr hd.ne') hk (u := v) (by
      have H := wedge_smul (U := D) (V := d) zero_lt_one hr
      rw [one_smul] at H
      rw [show wedge D R = wedge D d from H,wedge_symm D d,hd',abs_neg,abs_of_pos hd]
      exact hv')
  refine ⟨R,r,z,w,hr,rfl,hfr,hop,?_,hre,hz,hw,hs,H.1,H'.1,H.2,H'.2⟩
  intro x hx
  simpa [R,d,cross2_smul_left,hr.ne'] using hline x hx


private def FanResult (K : Set Plane) (p O B D : Plane) : Prop :=
  ∃ (r : Fin 2 → Plane) (P : Fin 3 → Set Plane)
    (a b g s z₁ w₁ z₂ w₂ : ℝ),
    Equipartition K P ∧ Cuts K O r P ∧ p-O = b • (B-O) + g • (D-O) ∧
    r 0-O = z₁ • (B-O) + w₁ • (D-O) ∧ r 1-O = z₂ • (B-O) + w₂ • (D-O) ∧
    FanBounds (B-O) (D-O) a b g s z₁ w₁ z₂ w₂

private lemma scaled_low {r : ℝ} (hr : 0 < r) (V : Plane) : low (r • V) = low V := by
  ext x
  change cross2 (r • V) x ≤ 0 ↔ cross2 V x ≤ 0
  rw [cross2_smul_left]
  simpa only [mul_zero] using (mul_le_mul_iff_right₀ hr (b := cross2 V x) (c := 0))

private lemma normalized_fan {K : Set Plane} (hk : IsCompact K) (hc : Convex ℝ K)
    {p : Plane} {q : Fin 3 → Plane} {P : Fin 3 → Set Plane}
    (hp : p ∈ interior K) (heq : Equipartition K P) (hcut : Cuts K p q P) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : q i = 0)
    (hdet : 0 < cross2 (q j-q i) (q k-q i)) :
    FanResult K p (q i) (q j) (q k) := by
  let B := q j
  let D := q k
  let δ := cross2 B D / 2
  have hd : 0 < cross2 B D := by simpa [hi,B,D] using hdet
  have hd' : 0 < δ := by dsimp [δ]; positivity
  let s := volume.real K / (3*δ)
  have vs : volume.real K = 3*s*δ := by dsimp [s]; field_simp
  have hpos : 0 < volume.real K := ENNReal.toReal_pos (volume_pos_of_origin hp).ne' hk.measure_ne_top
  obtain ⟨a,b,g,ha,hb,hg,hs,ha',hb',hg',hpcoord⟩ := junction_weights hc hp heq hcut hij hik hjk
  have hp' : p = b • B + g • D := by simpa [hi,B,D] using hpcoord
  have hO : (0 : Plane) ∈ frontier K := hi ▸ (hcut.2.1 i).1
  have hB : B ∈ frontier K := (hcut.2.1 j).1
  have hD : D ∈ frontier K := (hcut.2.1 k).1
  have hz : (0 : Plane) ∈ K := hk.isClosed.closure_eq ▸ hO.1
  have hBK : B ∈ K := hk.isClosed.closure_eq ▸ hB.1
  have hDK : D ∈ K := hk.isClosed.closure_eq ▸ hD.1
  have c₀ : cross2 (0-p) (B-p) = g * cross2 B D := by rw [hp']; simp [cross2]; ring
  have c₁ : cross2 (B-p) (D-p) = a * cross2 B D := by
    rw [hp',show a = 1-b-g by linarith]
    simp [cross2]
    ring
  have c₂ : cross2 (D-p) (0-p) = b * cross2 B D := by rw [hp']; simp [cross2]; ring
  obtain ⟨v₀,v₁,v₂⟩ := original_sector_volume hc hp heq hcut hij hik hjk hdet
  rw [hi] at v₀ v₂
  have third {T : Set Plane} (h : volume T = volume K / 3) : volume.real T = s*δ := by
    rw [measureReal_def,h,ENNReal.toReal_div]
    change volume.real K / (3 : ENNReal).toReal = _
    norm_num
    linarith
  have HA := sector_cap_area hk hc hp hO hB (by simpa [hi,B] using hcut.1.ne hij)
    (c₀.ge.trans' (mul_nonneg hg hd.le))
  have HB := sector_cap_area hk hc hp hB hD (hcut.1.ne hjk) (c₁.ge.trans' (mul_nonneg ha hd.le))
  have HD := sector_cap_area hk hc hp hD hO (by simpa [hi,D] using hcut.1.ne hik.symm)
    (c₂.ge.trans' (mul_nonneg hb hd.le))
  rw [third v₀,c₀,sub_zero,swept_zero] at HA
  rw [third v₁,c₁] at HB
  rw [third v₂,c₂] at HD
  have hcap : swept K D (0-D) = K ∩ high D := by
    ext x
    change (_ ∧ cross2 (0-D) (x-D) ≤ 0) ↔ (_ ∧ 0 ≤ cross2 D x)
    have H : cross2 (0-D) (x-D) = -cross2 D x := by simp [cross2]; ring
    rw [H,neg_nonpos]
  rw [hcap] at HD
  change s*δ = _ + g*cross2 B D / 2 at HA
  have hlB : volume.real (K ∩ low B) = (s-g)*δ := by dsimp [δ] at HA ⊢; linarith
  have hD0 : D ≠ 0 := by rintro h; simp [h,cross2] at hd
  have hsplitD := half_area_sum hk hD0
  have hlD : volume.real (K ∩ low D) = (2*s+b)*δ := by dsimp [δ] at HD vs ⊢; linarith
  have upper (u : ℝ) (H : 0 ≤ (s-u)*δ) : u ≤ s :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_left H hd')
  have hs_a : a ≤ s := upper a (by
    have H := measureReal_nonneg (μ := volume) (s := swept K B (D-B))
    dsimp [δ] at HB ⊢
    linarith)
  have hs_b : b ≤ s := upper b (by
    have H := measureReal_nonneg (μ := volume) (s := K ∩ high D)
    dsimp [δ] at HD ⊢
    linarith)
  have hs_g : g ≤ s := upper g (hlB ▸ measureReal_nonneg)
  obtain ⟨f,hf,hf'⟩ := supporting_form hc hO hp
  simp only [sub_zero] at hf hf'
  obtain ⟨t₁,t₂,ht₁,ht₁₂,ht₂,hm₁,hm₂⟩ := exists_swept_thirds hk 0 B D hd.ne' hpos
    (by rw [swept_zero,hlB,vs]; nlinarith [mul_nonneg hg hd'.le])
    (by rw [swept_zero,hlD,vs]; nlinarith [mul_nonneg hb hd'.le])
  rw [swept_zero] at hm₁ hm₂
  change volume.real (K ∩ low (chord B D t₁)) = _ at hm₁
  change volume.real (K ∩ low (chord B D t₂)) = _ at hm₂
  obtain ⟨U,r₁,z₁,w₁,e₁⟩ := make_endpoint hk hc hz hBK hDK hd hf' (hf B hB.1) (hf D hD.1)
    ht₁ (ht₁₂.le.trans ht₂) (by linarith [hm₁]) (by linarith [hm₁]) (u := g) (v := s+b)
    (by rw [hm₁,hlB,vs]; change _ = _*δ; ring) (by rw [hlD,hm₁,vs]; change _ = _*δ; ring)
  obtain ⟨V,r₂,z₂,w₂,e₂⟩ := make_endpoint hk hc hz hBK hDK hd hf' (hf B hB.1) (hf D hD.1)
    (ht₁.trans ht₁₂.le) ht₂ (by linarith [hm₂]) (by linarith [hm₂]) (u := s+g) (v := b)
    (by rw [hm₂,hlB,vs]; change _ = _*δ; ring) (by rw [hlD,hm₂,vs]; change _ = _*δ; ring)
  have huv : 0 < cross2 U V := by
    rw [e₁.ray,e₂.ray,cross2_smul_left,cross2_smul_right,chord_det]
    exact mul_pos e₁.rpos (mul_pos e₂.rpos (mul_pos (sub_pos.mpr ht₁₂) hd))
  obtain ⟨hP,hC⟩ := make_boundary_partition hk hc hf' (hf U e₁.frontier_mem.1)
    (hf V e₂.frontier_mem.1) huv e₁.frontier_mem e₂.frontier_mem e₁.open_inside e₂.open_inside
    e₁.line_iff e₂.line_iff (by rwa [e₁.ray,scaled_low e₁.rpos])
    (by rwa [e₂.ray,scaled_low e₂.rpos])
  have bounds : FanBounds B D a b g s z₁ w₁ z₂ w₂ :=
    ⟨ha,hb,hg,hs,ha',hb',hg',hs_a,hs_b,hs_g,e₁.hz,e₁.hw,e₁.hsum,e₁.hw_bound,e₁.hu_bound,
      by linarith only [e₁.hv_bound],e₂.hz,e₂.hw,e₂.hsum,e₂.hz_bound,e₂.hv_bound,
      by linarith only [e₂.hu_bound]⟩
  rw [hi]
  refine ⟨![U,V],fanPieces K U V,a,b,g,s,z₁,w₁,z₂,w₂,hP,hC,?_,?_,?_,?_⟩
  · simpa only [sub_zero] using hp'
  · change U-0 = z₁ • (B-0) + w₁ • (D-0)
    simpa only [sub_zero] using e₁.coords
  · change V-0 = z₂ • (B-0) + w₂ • (D-0)
    simpa only [sub_zero] using e₂.coords
  · simpa only [sub_zero] using bounds


open scoped Pointwise

private lemma translate_equip {K : Set Plane} {P : Fin 3 → Set Plane} (v : Plane)
    (h : Equipartition K P) : Equipartition (v +ᵥ K) (fun i => v +ᵥ P i) := by
  refine ⟨?_,?_,?_⟩
  · rw [← vadd_set_iUnion,h.1]
  · intro i
    obtain ⟨hk,hc,hm⟩ := h.2.1 i
    exact ⟨hk.vadd _ ,(convex_vadd v).mpr hc,by rw [measure_vadd,measure_vadd,hm]⟩
  · intro i j hij
    simpa only [interior_vadd,disjoint_vadd_set] using h.2.2 hij

private lemma translate_cuts {n : ℕ} {K : Set Plane} {p : Plane} {q : Fin n → Plane}
    {P : Fin 3 → Set Plane} (v : Plane) (h : Cuts K p q P) :
    Cuts (v +ᵥ K) (v+p) (fun j => v+q j) (fun i => v +ᵥ P i) := by
  refine ⟨fun i j he => h.1 (add_left_cancel he),?_,?_⟩
  · intro i
    obtain ⟨hfr,hne,hop⟩ := h.2.1 i
    have H (S : Set Plane) : frontier (v +ᵥ S) = v +ᵥ frontier S :=
      ((Homeomorph.vadd v).image_frontier S).symm
    rw [H,interior_vadd]
    refine ⟨vadd_mem_vadd_set hfr,fun he => hne (add_left_cancel he),?_⟩
    change openSegment ℝ (v +ᵥ p) (v +ᵥ q i) ⊆ _
    rw [← vadd_openSegment]
    exact image_mono hop
  · have H (S : Set Plane) : frontier (v +ᵥ S) = v +ᵥ frontier S :=
      ((Homeomorph.vadd v).image_frontier S).symm
    have he := congrArg (v +ᵥ ·) h.2.2
    simpa only [vadd_set_inter,vadd_set_iUnion,vadd_segment,← interior_vadd,← H,vadd_eq_add] using he

private lemma translate_result {K : Set Plane} {p O B D : Plane}
    (v : Plane) (h : FanResult K p O B D) : FanResult (v +ᵥ K) (v+p) (v+O) (v+B) (v+D) := by
  obtain ⟨r,P,a,b,g,s,z₁,w₁,z₂,w₂,hP,hC,hp,h₁,h₂,H⟩ := h
  refine ⟨fun i => v+r i,fun i => v +ᵥ P i,a,b,g,s,z₁,w₁,z₂,w₂,translate_equip v hP,
    translate_cuts v hC,?_,?_,?_,?_⟩
  all_goals simpa only [add_sub_add_left_eq_sub] 

theorem exists_fan_for_origin
    {C : Set Plane} (hcomp : IsCompact C) (hconv : Convex ℝ C)
    {p : Plane} (hp : p ∈ interior C)
    {q : Fin 3 → Plane} {pieces : Fin 3 → Set Plane}
    (heq : Equipartition C pieces) (hcuts : Cuts C p q pieces) :
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → cross2 (q j - q i) (q k - q i) ≠ 0) ∧
    ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      0 < cross2 (q j - q i) (q k - q i) →
      ∃ (r : Fin 2 → Plane) (newPieces : Fin 3 → Set Plane)
        (a b g s z1 w1 z2 w2 : ℝ),
        Equipartition C newPieces ∧ Cuts C (q i) r newPieces ∧
        p - q i = b • (q j - q i) + g • (q k - q i) ∧
        r 0 - q i = z1 • (q j - q i) + w1 • (q k - q i) ∧
        r 1 - q i = z2 • (q j - q i) + w2 • (q k - q i) ∧
        FanBounds (q j - q i) (q k - q i) a b g s z1 w1 z2 w2 := by
  refine ⟨endpoints_noncollinear hconv hp heq hcuts,?_⟩
  intro i j k hij hik hjk hd
  change FanResult C p (q i) (q j) (q k)
  let v := -(q i)
  have hp' : v+p ∈ interior (v +ᵥ C) := by
    rw [interior_vadd]
    exact vadd_mem_vadd_set hp
  have H := normalized_fan (hcomp.vadd v) ((convex_vadd v).mpr hconv) hp'
    (translate_equip v heq) (translate_cuts v hcuts) hij hik hjk
    (by simp [v]) (by simpa only [add_sub_add_left_eq_sub] using hd)
  simpa [v] using translate_result (q i) H

end Nandakumar.Part2

namespace Nandakumar.Part3

open OMA.S_opg_convex_equipartitions_with_extreme_perimeter Nandakumar

private theorem bound_from_sq {a b : ℝ} (hb : 0 ≤ b) (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra! hh
  nlinarith only [h, mul_pos (sub_pos.mpr hh) (show 0 < a+b by linarith)]

private theorem strict_from_sq {a b : ℝ} (hb : 0 ≤ b) (h : a^2 < b^2) : a < b := by
  by_contra! hh
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ a+b by linarith)]

private theorem eq2_coeff {t v z w : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv : t ≤ v)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hzw : 1 ≤ z + w)
    (hzt : z ≤ t) (hu : t ≤ z * (w + t)) (hvv : v ≤ w * (z + v)) :
    0 ≤ w^2 + z*w + t - 1 ∧ 1-t+t^2 ≤ z^2+w^2+z*w := by
  constructor
  · nlinarith [mul_nonneg hw (sub_nonneg.mpr hzw)]
  by_cases ht : t ≤ 1/2
  · have h₁ : 0 ≤ (1+t)*(z*(w+t)-t) := mul_nonneg (by linarith) (by linarith)
    have h₂ : 0 ≤ (2-t-(1+t)*z)*(w+t-1) := by
      apply mul_nonneg _ (by linarith)
      nlinarith [mul_nonneg (show 0 ≤ 1+t by linarith) (sub_nonneg.mpr hzt),
        mul_nonneg (show 0 ≤ 1/2-t by linarith) (show 0 ≤ 2+t by linarith)]
    nlinarith [sq_nonneg ((z-t)+(w+t-1)), sq_nonneg (z-t), sq_nonneg (w+t-1)]
  · have hw' : t ≤ w * (z+t) := by
      by_cases hw' : w ≤ 1
      · nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hw')]
      · nlinarith [mul_nonneg hw hz, mul_nonneg ht0 (show 0 ≤ w-1 by linarith)]
    have hlin : (4+2*t)/5 ≤ z+w := by
      by_contra! h
      have hh := mul_pos (sub_pos.mpr h) (show 0 < (4+2*t)/5 + z+w+2*t by linarith)
      nlinarith [sq_nonneg (z-w), mul_nonneg (show 0 ≤ 2*t-1 by linarith)
        (show 0 ≤ 4-3*t by linarith)]
    nlinarith [sq_nonneg (z-w), mul_nonneg (sub_nonneg.mpr hlin)
      (show 0 ≤ z+w+(4+2*t)/5 by linarith),
      mul_nonneg (show 0 ≤ 2*t-1 by linarith) (show 0 ≤ 13-11*t by linarith)]

private theorem eq2_identity (B C' : Plane) (t z w : ℝ) :
    ‖z • B + w • C'‖^2 - ‖C' - t • B‖^2 =
    (z^2+z*w+t-t^2)*(‖B‖^2-‖B-C'‖^2) +
    (w^2+z*w+t-1)*(‖C'‖^2-‖B-C'‖^2) +
    (z^2+w^2+z*w-(1-t+t^2))*‖B-C'‖^2 := by
  have he : C' - t • B = (-t) • B + (1:ℝ) • C' := by simp [sub_eq_add_neg, add_comm]
  rw [he, norm_sq_lincomb, norm_sq_lincomb]
  linear_combination (z*w+t) * inner_from_norms B C'

theorem eq2_bound {B C' : Plane}
    (hB : ‖B - C'‖ ≤ ‖B‖) (hC : ‖B - C'‖ ≤ ‖C'‖)
    {t v z w : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv : t ≤ v)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hzw : 1 ≤ z + w)
    (hzt : z ≤ t) (hu : t ≤ z * (w + t)) (hvv : v ≤ w * (z + v)) :
    ‖C' - t • B‖ ≤ ‖z • B + w • C'‖ := by
  obtain ⟨hq,hr⟩ := eq2_coeff ht0 ht1 hv hz hw hzw hzt hu hvv
  have hp : 0 ≤ z^2+z*w+t-t^2 := by nlinarith [mul_nonneg hz hw, mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have he := eq2_identity B C' t z w
  have hb := sq_le_sq' (by linarith [norm_nonneg B, norm_nonneg (B-C')]) hB
  have hc := sq_le_sq' (by linarith [norm_nonneg C', norm_nonneg (B-C')]) hC
  apply bound_from_sq (norm_nonneg _)
  linarith only [he,
    mul_nonneg hp (sub_nonneg.mpr hb), mul_nonneg hq (sub_nonneg.mpr hc),
    mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg ‖B-C'‖)]

theorem eq2_bound_strict {B C' : Plane}
    (hB : ‖B - C'‖ < ‖B‖) (hC : ‖B - C'‖ ≤ ‖C'‖)
    {t v z w : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hv : t ≤ v)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hzw : 1 ≤ z + w)
    (hzt : z ≤ t) (hu : t ≤ z * (w + t)) (hvv : v ≤ w * (z + v)) :
    ‖C' - t • B‖ < ‖z • B + w • C'‖ := by
  obtain ⟨hq,hr⟩ := eq2_coeff ht0.le ht1.le hv hz hw hzw hzt hu hvv
  have hp : 0 < z^2+z*w+t-t^2 := by nlinarith [mul_nonneg hz hw, mul_pos ht0 (sub_pos.mpr ht1)]
  have he := eq2_identity B C' t z w
  have hb := sq_lt_sq' (by linarith [norm_nonneg (B-C')]) hB
  have hc := sq_le_sq' (by linarith [norm_nonneg C', norm_nonneg (B-C')]) hC
  apply strict_from_sq (norm_nonneg _)
  linarith only [he,
    mul_pos hp (sub_pos.mpr hb), mul_nonneg hq (sub_nonneg.mpr hc),
    mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg ‖B-C'‖)]

private theorem small_gain {x y m c : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (_hm : 0 ≤ m) (hc : 0 ≤ c) (hs : x^2-y^2=m*c) (hh : m ≤ x+y) :
    x-y ≤ c := by
  by_contra! h
  have hp : 0 < x+y := by linarith
  nlinarith only [mul_pos (sub_pos.mpr h) hp, mul_nonneg hc (sub_nonneg.mpr hh), hs]

private theorem large_gain {x y m c : ℝ} (hm : 0 < m) (_hc : 0 ≤ c)
    (hxy : y ≤ x) (hs : x^2-y^2=m*c) (hh : x+y ≤ m) :
    c ≤ x-y := by
  by_contra! h
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hh), hs,
    mul_pos hm (sub_pos.mpr h)]

theorem metric_reduction_general {B C' : Plane}
    (hcross : cross2 B C' ≠ 0)
    (hshortC : ‖B - C'‖ ≤ ‖C'‖) (hCB : ‖C'‖ ≤ ‖B‖)
    {a b g s z1 w1 z2 w2 : ℝ}
    (hfb : FanBounds B C' a b g s z1 w1 z2 w2)
    (hred : let k := ‖C'‖ / ‖B‖
      normK k b g + normK k (b - 1) g + normK k b (g - 1) <
        normK k z1 w1 + normK k z2 w2) :
    ‖b • B + g • C'‖ + ‖b • B + g • C' - B‖ + ‖b • B + g • C' - C'‖ <
      ‖z1 • B + w1 • C'‖ + ‖z2 • B + w2 • C'‖ := by
  have hL : 0 < ‖B‖ := by
    apply norm_pos_iff.mpr
    rintro rfl
    simp [cross2] at hcross
  let L := ‖B‖
  have hL' : 0 < L := hL
  let k := ‖C'‖ / L
  let d := ‖C'‖^2 - ‖B-C'‖^2
  have hkL : k*L = ‖C'‖ := div_mul_cancel₀ _ hL.ne'
  have hk : 1/2 ≤ k := by
    apply (le_div_iff₀ hL).mpr
    have H := norm_add_le (B-C') C'
    rw [sub_add_cancel] at H
    linarith
  have hd : 0 ≤ d := sub_nonneg.mpr (sq_le_sq' (by linarith [norm_nonneg C', norm_nonneg (B-C')]) hshortC)
  let A := fun x y : ℝ => ‖x • B + y • C'‖
  let R := fun x y : ℝ => normK k x y * L
  have hR (x y : ℝ) : 0 ≤ R x y := mul_nonneg (normK_nonneg ..) hL.le
  have hA (x y : ℝ) : 0 ≤ A x y := norm_nonneg _
  have hRs (x y : ℝ) : (R x y)^2 = (x^2+x*y)*L^2 + y^2*‖C'‖^2 := by
    dsimp only [R]
    rw [mul_pow, normK_sq hk, normSqK, ← hkL]
    ring
  have hdiff (x y : ℝ) : (A x y)^2-(R x y)^2=x*y*d := by
    dsimp only [A,d]
    rw [norm_sq_lincomb, hRs]
    dsimp [L]
    linear_combination x*y*inner_from_norms B C'
  have hmono (x y : ℝ) (hh : 0 ≤ x*y) : R x y ≤ A x y :=
    bound_from_sq (hA ..) (by linarith only [hdiff x y, mul_nonneg hh hd])
  have hanti (x y : ℝ) (hh : x*y ≤ 0) : A x y ≤ R x y :=
    bound_from_sq (hR ..) (by linarith only [hdiff x y, mul_nonpos_of_nonpos_of_nonneg hh hd])
  have hr0 : b*L ≤ R b g := by
    apply bound_from_sq (hR ..)
    rw [hRs]
    nlinarith only [mul_nonneg (mul_nonneg hfb.hb hfb.hg) (sq_nonneg L),
      mul_nonneg (sq_nonneg g) (sq_nonneg ‖C'‖)]
  have hr1 : R (b-1) g ≤ (1-b)*L := by
    apply bound_from_sq (mul_nonneg (sub_nonneg.mpr hfb.hb_lt.le) hL.le)
    rw [hRs]
    have hc : ‖C'‖^2 ≤ L^2 := sq_le_sq' (by linarith [norm_nonneg C', hL.le]) hCB
    nlinarith only [mul_nonneg (sq_nonneg g) (sub_nonneg.mpr hc),
      mul_nonneg (mul_nonneg hfb.hg (show 0 ≤ 1-b-g by linarith [hfb.habg,hfb.ha])) (sq_nonneg L)]
  let c := g*d/(2*L)
  have hc : 0 ≤ c := div_nonneg (mul_nonneg hfb.hg hd) (by linarith)
  have he : c*(2*L)=g*d := div_mul_cancel₀ _ (by positivity : 2*L ≠ 0)
  have hb := hfb.hb
  have hi := small_gain (hA b g) (hR b g) (m := 2*b*L) (by positivity) hc
    (by linear_combination hdiff b g - b*he)
    (by linarith [hmono b g (mul_nonneg hfb.hb hfb.hg)])
  have h1 := hanti (b-1) g (mul_nonpos_of_nonpos_of_nonneg (by linarith [hfb.hb_lt]) hfb.hg)
  have hj := large_gain (x := R (b-1) g) (y := A (b-1) g) (m := 2*(1-b)*L)
    (by have := hfb.hb_lt; positivity) hc h1
    (by linear_combination -hdiff (b-1) g - (1-b)*he) (by linarith)
  have h2 := hanti b (g-1) (mul_nonpos_of_nonneg_of_nonpos hfb.hb (by linarith [hfb.hg_lt]))
  change normK k b g + normK k (b-1) g + normK k b (g-1) < _ at hred
  have hscaled : R b g + R (b-1) g + R b (g-1) < R z1 w1 + R z2 w2 := by
    simpa only [R, add_mul] using mul_lt_mul_of_pos_right hred hL
  have he1 : b • B + g • C' - B = (b-1) • B + g • C' := by rw [sub_smul, one_smul]; abel
  have he2 : b • B + g • C' - C' = b • B + (g-1) • C' := by rw [sub_smul, one_smul]; abel
  rw [he1,he2]
  change A b g + A (b-1) g + A b (g-1) < A z1 w1 + A z2 w2
  linarith only [hi,hj,h2,hscaled,hmono z1 w1 (mul_nonneg hfb.hz1 hfb.hw1),
    hmono z2 w2 (mul_nonneg hfb.hz2 hfb.hw2)]


theorem normK_eq2_cut1 {k b g s z1 w1 : ℝ} (hk0 : 1 / 2 < k) (hk1 : k ≤ 1)
    (ha : 0 ≤ 1 - b - g) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hs_a : 1 - b - g ≤ s) (hs_b : b ≤ s) (hs_g : g ≤ s)
    (hz1 : 0 ≤ z1) (hw1 : 0 ≤ w1) (hzw1 : 1 ≤ z1 + w1) (hw1_le : w1 ≤ g)
    (harea1_u : g ≤ w1 * (z1 + g)) (harea1_v : s + b ≤ z1 * (w1 + s + b)) :
    normK k 1 (-g) ≤ normK k z1 w1 := by
  have _ := And.intro hs_a hs_b
  obtain ⟨hq,hr⟩ := eq2_coeff (v := s+b) hg (by linarith) (by linarith) hw1 hz1
    (by linarith) hw1_le harea1_u (by linarith only [harea1_v])
  apply Real.sqrt_le_sqrt
  unfold normSqK
  have hk2 : 0 ≤ 1-k^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (show 0 ≤ 1+k by linarith)]
  nlinarith only [mul_nonneg hq hk2, mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg k)]

theorem normK_eq2_cut2 {k b g s z2 w2 : ℝ} (hk0 : 1 / 2 < k) (hk1 : k ≤ 1)
    (ha : 0 ≤ 1 - b - g) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hs_a : 1 - b - g ≤ s) (hs_b : b ≤ s) (hs_g : g ≤ s)
    (hz2 : 0 ≤ z2) (hw2 : 0 ≤ w2) (hzw2 : 1 ≤ z2 + w2) (hz2_le : z2 ≤ b)
    (harea2_u : b ≤ z2 * (w2 + b)) (harea2_v : s + g ≤ w2 * (z2 + s + g)) :
    normK k (-b) 1 ≤ normK k z2 w2 := by
  have _ := And.intro hs_a hs_g
  have hb1 : b ≤ 1 := by linarith
  obtain ⟨_,hr⟩ := eq2_coeff (v := s+g) hb hb1 (by linarith) hz2 hw2 hzw2 hz2_le
    harea2_u (by linarith only [harea2_v])
  have hp : 0 ≤ z2^2+z2*w2+b-b^2 := by
    nlinarith [mul_nonneg hz2 hw2, mul_nonneg hb (sub_nonneg.mpr hb1)]
  apply Real.sqrt_le_sqrt
  unfold normSqK
  have hk2 : 0 ≤ 1-k^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (show 0 ≤ 1+k by linarith)]
  nlinarith only [mul_nonneg hp hk2, mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg k)]

private theorem radial_loss {x h e m A D : ℝ} (hm : 0 < m) (hmx : m ≤ x)
    (hh : 0 ≤ h) (he : 0 ≤ e) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hAs : A^2 = (x+h)^2+e) (hDs : D^2 = x^2+e) :
    h-(A-D) ≤ h*e/(2*m^2) := by
  have ha : x+h ≤ A := bound_from_sq hA (by linarith)
  have hd : x ≤ D := bound_from_sq hD (by linarith)
  have hp : 0 < A+D := by linarith
  have ha' := mul_nonneg (show 0 ≤ A-(x+h) by linarith) (show 0 ≤ A+(x+h)-2*m by linarith)
  have hd' := mul_nonneg (show 0 ≤ D-x by linarith) (show 0 ≤ D+x-2*m by linarith)
  have hs : m*(A+D-(2*x+h)) ≤ e := by nlinarith only [ha', hd', hAs, hDs]
  apply (le_div_iff₀ (by positivity)).mpr
  by_contra! hn
  have hl : 0 < h-(A-D) := by
    by_contra! hn'
    have hnp := mul_nonpos_of_nonpos_of_nonneg hn' (show 0 ≤ 2*m^2 by positivity)
    linarith only [hn,hnp,mul_nonneg hh he]
  have hsum : (h-(A-D))*(A+D) = h*(A+D-(2*x+h)) := by
    nlinarith only [hAs,hDs]
  nlinarith only [mul_nonneg (mul_nonneg hl.le hm.le) (show 0 ≤ A+D-2*m by linarith),
    mul_nonneg hh (sub_nonneg.mpr hs), congrArg (fun r : ℝ => r*m) hsum, hn]

private theorem analytic_box {k b g B G K J : ℝ} (hk0 : 1/2 < k)
    (hb : 0 < b) (hg : 0 < g) (hbB : b ≤ B) (hgG : g ≤ G)
    (hK : K ≤ k) (hJ : k ≤ J) (hK0 : 0 ≤ K) (hG1 : G ≤ 1)
    (hx : 0 < 1-B-G/2) (hy : 0 < (1-G)*K^2-B/2)
    (hbox : (B+G*J)*(J+1/2)*
      (G/(2*(1-B-G/2)^2)+J*B/(2*((1-G)*K^2-B/2)^2)) < 1) :
    normK k b g + normK k (b - 1) g + normK k b (g - 1) <
      normK k 1 (-g) + normK k (-b) 1 := by
  let X := 1-B-G/2
  let Y := (1-G)*K^2-B/2
  let E := k^2-1/4
  let P := normK k b g
  let A := normK k 1 (-g)
  let D := normK k (b-1) g
  let F := normK k (-b) 1
  let H := normK k b (g-1)
  have hn (i j : ℝ) : (normK k i j)^2=i^2+i*j+k^2*j^2 := normK_sq hk0.le i j
  have hE : 0 < E := by dsimp [E]; nlinarith only [mul_pos (sub_pos.mpr hk0) (show 0 < k+1/2 by linarith)]
  have hX : 0 < X := hx
  have hY : 0 < Y := hy
  have hk : 0 < k := by linarith
  have hBD : b-(A-D) ≤ b*(g^2*E)/(2*X^2) := by
    apply radial_loss (x := 1-b-g/2) hX (by dsimp [X]; linarith) hb.le (by positivity)
      (normK_nonneg ..) (normK_nonneg ..)
    · dsimp [A,E]; linarith only [hn 1 (-g)]
    · dsimp [D,E]; linarith only [hn (b-1) g]
  have hYY : Y ≤ (1-g)*k^2-b/2 := by
    dsimp [Y]
    nlinarith only [hbB,mul_nonneg (sub_nonneg.mpr hgG) (sq_nonneg k),
      mul_nonneg (sub_nonneg.mpr hG1) (sub_nonneg.mpr (sq_le_sq' (by linarith) hK))]
  have hFH : g*k^2-(k*F-k*H) ≤ (g*k^2)*(b^2*E)/(2*Y^2) := by
    apply radial_loss (x := (1-g)*k^2-b/2) hY hYY (by positivity) (by positivity)
      (mul_nonneg hk.le (normK_nonneg ..)) (mul_nonneg hk.le (normK_nonneg ..))
    · dsimp [F,E]; linear_combination k^2 * hn (-b) 1
    · dsimp [H,E]; linear_combination k^2 * hn b (g-1)
  have hFH' : g*k-(F-H) ≤ g*k*(b^2*E)/(2*Y^2) := by
    refine le_of_mul_le_mul_left (a := k) ?_ hk
    calc
      _ = g*k^2-(k*F-k*H) := by ring
      _ ≤ _ := hFH
      _ = _ := by ring
  have hs : P^2=(b+g*k)^2-2*b*g*(k-1/2) := by dsimp [P]; linarith only [hn b g]
  have hp : P ≤ b+g*k := by
    apply bound_from_sq (by positivity)
    nlinarith only [hs,mul_pos (mul_pos hb hg) (sub_pos.mpr hk0)]
  have hslack : b*g*(k-1/2) ≤ (b+g*k-P)*(b+g*k) := by
    nlinarith only [hs,sq_nonneg (b+g*k-P)]
  let W := G/(2*X^2)+J*B/(2*Y^2)
  have hJ0 : 0 ≤ J := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hcoef : g/(2*X^2)+k*b/(2*Y^2) ≤ W := by
    apply add_le_add (div_le_div_of_nonneg_right hgG (by positivity))
    exact div_le_div_of_nonneg_right (mul_le_mul hJ hbB hb.le hJ0) (by positivity)
  have hloss : b + g*k - (A-D) - (F-H) ≤ b*g*E*W := by
    have hc := mul_le_mul_of_nonneg_left hcoef (show 0 ≤ b*g*E by positivity)
    calc
      _ ≤ b*(g^2*E)/(2*X^2)+g*k*(b^2*E)/(2*Y^2) := by linarith only [hBD,hFH']
      _ = b*g*E*(g/(2*X^2)+k*b/(2*Y^2)) := by ring
      _ ≤ _ := hc
  change (B+G*J)*(J+1/2)*W < 1 at hbox
  have hsmall : (b+g*k)*(k+1/2)*W < 1 := by
    apply lt_of_le_of_lt _ hbox
    apply mul_le_mul_of_nonneg_right _ hW
    exact mul_le_mul (add_le_add hbB (mul_le_mul hgG hJ hk.le hG0))
      (by linarith) (by linarith) (by positivity)
  have hstrict : b*g*E*W*(b+g*k) < b*g*(k-1/2) := by
    dsimp [E]
    nlinarith only [mul_pos (mul_pos (mul_pos hb hg) (sub_pos.mpr hk0)) (sub_pos.mpr hsmall)]
  have hlt : b*g*E*W < b+g*k-P := by
    refine lt_of_mul_lt_mul_right (a := b+g*k) ?_ (by positivity)
    linarith only [hstrict,hslack]
  change P+D+H < A+F
  linarith only [hloss,hlt]


theorem analytic_41 {k b g : ℝ} (hk0 : 1 / 2 < k) (hk1 : k ≤ 1)
    (h41 : InAnalytic41 b g) :
    normK k b g + normK k (b - 1) g + normK k b (g - 1) <
      normK k 1 (-g) + normK k (-b) 1 := by
  obtain ⟨hb,hg,hbg⟩ := h41
  by_cases h : b ≤ 1/10
  · by_cases h1 : k ≤ 7/8
    · apply analytic_box (B := 1/10) (G := 1/5) (K := 1/2) (J := 7/8) hk0 hb hg <;> (first | assumption | norm_num <;> linarith)
    · apply analytic_box (B := 1/10) (G := 1/5) (K := 7/8) (J := 1) hk0 hb hg <;> (first | assumption | norm_num <;> linarith)
  · by_cases h1 : k ≤ 11/20
    · apply analytic_box (B := 1/5) (G := 1/10) (K := 1/2) (J := 11/20) hk0 hb hg <;> (first | assumption | norm_num <;> linarith)
    · by_cases h2 : k ≤ 3/4
      · apply analytic_box (B := 1/5) (G := 1/10) (K := 11/20) (J := 3/4) hk0 hb hg <;> (first | assumption | norm_num <;> linarith)
      · apply analytic_box (B := 1/5) (G := 1/10) (K := 3/4) (J := 1) hk0 hb hg <;> (first | assumption | norm_num <;> linarith)

theorem analytic_42 {k b g : ℝ} (hk0 : 1 / 2 < k) (hk1 : k ≤ 1)
    (h42 : InAnalytic42 b g k) :
    normK k b g + normK k (b - 1) g + normK k b (g - 1) <
      normK k 1 (-g) + normK k (-b) 1 := by
  rcases h42 with ⟨hb,hb',hg',hG⟩ | ⟨hg,hg',hb',hB,hK⟩
  · have hg : 0 < g := by linarith
    by_cases h1 : k ≤ 3/4
    · apply analytic_box (B := 1/32) (G := 17/32) (K := 1/2) (J := 3/4) hk0 hb hg <;> (first | assumption | norm_num <;> linarith)
    · apply analytic_box (B := 1/32) (G := 17/32) (K := 3/4) (J := 1) hk0 hb hg <;> (first | assumption | norm_num <;> linarith)
  · have hb : 0 < b := by linarith
    by_cases h1 : k ≤ 15/16
    · apply analytic_box (B := 17/32) (G := 1/32) (K := 7/8) (J := 15/16) hk0 hb hg <;> first | assumption | norm_num
    · apply analytic_box (B := 17/32) (G := 1/32) (K := 15/16) (J := 1) hk0 hb hg <;> (first | assumption | norm_num <;> linarith)

end Nandakumar.Part3

namespace Nandakumar.Part4

open OMA.S_opg_convex_equipartitions_with_extreme_perimeter Nandakumar

private abbrev D {α : Type} [OfNat α 12288] : α := 12288

private structure Row where
  m : ℤ
  n : ℤ
  h : ℤ

private def Row.valid (r : Row) (x y : ℝ) := (r.h : ℝ) ≤ r.m * x + r.n * y

private def Row.bound (r : Row) (P Q l h : ℤ) : ℤ :=
  if 0 < r.m then
    (P * r.h + min ((Q * r.m - P * r.n) * l) ((Q * r.m - P * r.n) * h)) / r.m
  else 0

private theorem Row.sound {r : Row} {P Q l h : ℤ} {x y : ℝ} (hv : r.valid x y)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : (l : ℝ) ≤ y) (hh : y ≤ (h : ℝ)) :
    (r.bound P Q l h : ℝ) ≤ P * x + Q * y := by
  unfold Row.bound
  split
  next hm =>
    let t := Q * r.m - P * r.n
    have hd := Int.ediv_mul_le (P * r.h + min (t*l) (t*h)) (ne_of_gt hm)
    have hd' : (((P * r.h + min (t*l) (t*h)) / r.m : ℤ) : ℝ) * (r.m : ℝ) ≤
        (P : ℝ) * (r.h : ℝ) + min ((t : ℝ) * l) ((t : ℝ) * h) := by exact_mod_cast hd
    have hi : min ((t : ℝ) * l) ((t : ℝ) * h) ≤ (t : ℝ) * y := by
      rcases le_total 0 (t : ℝ) with ht|ht
      · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_left hl ht)
      · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_left hh ht)
    have he : (t : ℝ) = (Q : ℝ) * r.m - P * (r.n : ℝ) := by simp [t]
    have hi2 := hd'.trans (add_le_add_right hi ((P : ℝ) * r.h))
    rw [he] at hi2
    have hpr := mul_le_mul_of_nonneg_left hv (show 0 ≤ (P : ℝ) by exact_mod_cast hp)
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < r.m by exact_mod_cast hm)
    nlinarith only [hi2, hpr]
  next =>
    push_cast
    positivity

private def line0 : Row := ⟨1,1,D⟩
private def line1 (u W : ℤ) : Row := ⟨W*W,D*u,2*D*u*W-u*W*W⟩
private def line2 (v W : ℤ) : Row := ⟨(W+v)^2,D*v,D*v*(2*W+v)⟩

private lemma tangent1 {u w x y : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : D*u ≤ y*(x+u)) :
    2*D*u*w-u*w*w ≤ w*w*x+D*u*y := by
  rcases hy.eq_or_lt with he|hy
  · subst y
    norm_num at ha ⊢
    have : u = 0 := by linarith
    simp [this, mul_nonneg (mul_self_nonneg w) hx]
  · apply le_of_mul_le_mul_right _ hy
    nlinarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg w),
      mul_nonneg (show 0 ≤ (D : ℝ)*u by positivity) (sq_nonneg (w-y))]

private lemma tangent2 {v w x y : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : D*v ≤ x*(y+v)) :
    D*v*(2*w+v) ≤ (w+v)^2*x+D*v*y := by
  by_cases hz : 0 < y+v
  · apply le_of_mul_le_mul_right _ hz
    nlinarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg (w+v)),
      mul_nonneg (show 0 ≤ (D : ℝ)*v by positivity) (sq_nonneg (w-y))]
  · have : v = 0 := by linarith
    simp [this, mul_nonneg (sq_nonneg w) hx]

private def chosen (i : Nat) (u v W : ℤ) : Row :=
  if i = 0 then line0 else if i = 1 then line1 u W else line2 v W

private lemma chosen_sound (i : Nat) {u v W P Q l h : ℤ} {x y : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h0 : (D : ℝ) ≤ x+y) (h1 : D*(u : ℝ) ≤ y*(x+u)) (h2 : D*(v : ℝ) ≤ x*(y+v))
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hl : (l : ℝ) ≤ y) (hh : y ≤ (h : ℝ)) :
    ((chosen i u v W).bound P Q l h : ℝ) ≤ P*x+Q*y := by
  apply Row.sound _ hp hq hx hy hl hh
  unfold chosen
  split
  · simpa [Row.valid, line0] using h0
  · split
    · simpa [Row.valid,line1] using tangent1 (w := (W : ℝ)) (by exact_mod_cast hu) hx hy h1
    · simpa [Row.valid,line2] using tangent2 (w := (W : ℝ)) (by exact_mod_cast hv) hx hy h2

private def form (A C x y : ℤ) := A*x*x+D*D*x*y+C*y*y
private def cut (A C u U v : ℤ) (code : Nat) : ℤ :=
  let W : ℤ := code % 16384
  let Z : ℤ := (code >>> 14) % 32768
  let P := 2*A*Z+D*D*W
  let Q := D*D*Z+2*C*W
  let a := (chosen ((code >>> 29) % 4) u v W).bound P Q 0 W
  let b := (chosen ((code >>> 31) % 4) u v W).bound P Q W U
  let c : ℤ := code >>> 33
  if c*c+form A C Z W ≤ min a b then c else 0

private structure Box where
  b : ℤ
  B : ℤ
  g : ℤ
  G : ℤ
  k : ℤ
  K : ℤ

private def outside (j : Box) : Bool :=
  decide (D < j.b+j.g ∨ 5*(j.B+j.G) ≤ D ∨
    (32*j.B ≤ D ∧ D ≤ 6*j.g ∧ 32*j.G ≤ 17*D) ∨
    (32*j.G ≤ D ∧ D ≤ 6*j.b ∧ 32*j.B ≤ 17*D ∧ 7*D ≤ 8*j.k))

private def radicand (k x y : ℤ) := (x*x+x*y)*D*D+k*k*y*y

private def fitsN (c x y z : Nat) : Bool :=
  let cc := c*c
  let d := cc+z-(x+y)
  let t := 4*(x*y+cc*z)
  let e := d*d-t
  decide (z ≤ cc ∧ x+y ≤ cc+z ∧ t ≤ d*d ∧ 64*cc*x*y*z ≤ e*e)

private def fits3 (c x y z : ℤ) : Bool :=
  decide (0 ≤ c) && fitsN c.toNat x.toNat y.toNat z.toNat

private def cornerOK (k b g c : ℤ) : Bool :=
  fits3 c (radicand k b g) (radicand k (b-D) g) (radicand k b (g-D))

private def passes (j : Box) (w t : Nat) : Bool :=
  let s := max (D-j.B-j.G) (max j.b j.g)
  let c := cut (D*D) (j.k*j.k) j.g j.G (s+j.b) w +
           cut (j.k*j.k) (D*D) j.b j.B (s+j.g) t - 1
  decide (0 ≤ j.b ∧ 0 ≤ j.g ∧ D ≤ 2*j.k) &&
    cornerOK j.K j.b j.g c && cornerOK j.K j.B j.g c &&
    cornerOK j.K j.b j.G c && cornerOK j.K j.B j.G c

private def bisect (j : Box) (axis : Nat) : Box × Box :=
  match axis with
  | 0 => let m := (j.b+j.B)/2; ({ j with B := m }, { j with b := m })
  | 1 => let m := (j.g+j.G)/2; ({ j with G := m }, { j with g := m })
  | _ => let m := (j.k+j.K)/2; ({ j with K := m }, { j with k := m })

private inductive Tree where
  | skip
  | leaf (w t : Nat)
  | fork (axis : Nat) (left right : Tree)

/-- The low three bits select a node. Branches carry the bit length of the left child. -/
private def unpack : Nat → Nat → Tree
  | 0, _ => .skip
  | n+1, bits =>
    let tag := bits % 8
    if tag = 0 then .skip
    else if tag = 1 then .leaf ((bits >>> 3) % 4611686018427387904) (bits >>> 65)
    else
      let len := (bits >>> 3) % 1024
      let rest := bits >>> 13
      .fork (tag-2) (unpack n (rest % (2^len))) (unpack n (rest >>> len))

private def Tree.test (j : Box) : Tree → Bool
  | .skip => outside j
  | .leaf w t => passes j w t
  | .fork axis l r => let p := bisect j axis; l.test p.1 && r.test p.2


private lemma cut_sound {A C u U v : ℤ} {code : ℕ} {x y r : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hyU : y ≤ U)
    (h0 : (D : ℝ) ≤ x+y) (h1 : D*(u : ℝ) ≤ y*(x+u)) (h2 : D*(v : ℝ) ≤ x*(y+v))
    (hr : 0 ≤ r)
    (hf : A*x*x+D*D*x*y+C*y*y ≤ r^2)
    (hps : ∀ i j : ℝ, 0 ≤ A*i*i+D*D*i*j+C*j*j) :
    (cut A C u U v code : ℝ) ≤ r := by
  let W : ℤ := code % 16384
  let Z : ℤ := (code >>> 14) % 32768
  let i := (code >>> 29) % 4
  let j := (code >>> 31) % 4
  let c : ℤ := code >>> 33
  have hw : 0 ≤ W := Int.natCast_nonneg _

  let P := 2*A*Z+D*D*W
  let Q := D*D*Z+2*C*W
  have hz : 0 ≤ Z := Int.natCast_nonneg _ 
  have hp : 0 ≤ P := by dsimp [P]; positivity
  have hq : 0 ≤ Q := by dsimp [Q]; positivity
  let n := min ((chosen i u v W).bound P Q 0 W) ((chosen j u v W).bound P Q W U)
  have hn : (n : ℝ) ≤ P*x+Q*y := by
    rcases le_total y (W : ℝ) with h|h
    · exact (show (n : ℝ) ≤ ((chosen i u v W).bound P Q 0 W : ℝ) by exact_mod_cast min_le_left ..).trans
        (chosen_sound _ hu hv hx hy h0 h1 h2 hp hq (by simpa using hy) (by simpa using h))
    · exact (show (n : ℝ) ≤ ((chosen j u v W).bound P Q W U : ℝ) by exact_mod_cast min_le_right ..).trans
        (chosen_sound _ hu hv hx hy h0 h1 h2 hp hq (by simpa using h) hyU)
  change ((if c*c+form A C Z W ≤ n then c else 0 : ℤ) : ℝ) ≤ r
  split
  next hh =>
    have hh' : (c : ℝ)*(c : ℝ)+(form A C Z W : ℝ) ≤ (n : ℝ) := by exact_mod_cast hh
    have hpoly := hps (x-Z) (y-W)
    dsimp only [P,Q] at hn
    unfold form at hh'
    push_cast at hn hh'
    norm_num [D] at hpoly hf
    nlinarith only [hn,hpoly,hf,hh',hr]
  next => simpa using hr

private noncomputable def Y (k b g : ℝ) := normK k b g + normK k (b-1) g + normK k b (g-1)

private lemma norm_mix {k t s : ℝ} (hk : 1/2 ≤ k) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (x y X Y' : ℝ) : normK k (t*x+s*X) (t*y+s*Y') ≤ t*normK k x y+s*normK k X Y' := by
  let f (i j : ℝ) : ℂ := ⟨i+j/2, Real.sqrt (k^2-1/4)*j⟩
  have hh : 0 ≤ k^2-1/4 := by nlinarith
  have he (i j : ℝ) : normK k i j = ‖f i j‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    unfold normK normSqK
    congr 1
    dsimp [f]
    nlinarith only [congrArg (fun z : ℝ => z*j*j) (Real.sq_sqrt hh)]
  have heq : f (t*x+s*X) (t*y+s*Y') = t • f x y + s • f X Y' := by
    apply Complex.ext <;> simp [f] <;> ring
  simp only [he, heq]
  calc _ ≤ ‖t • f x y‖ + ‖s • f X Y'‖ := norm_add_le ..
       _ = _ := by simp [Real.norm_eq_abs,abs_of_nonneg ht,abs_of_nonneg hs]

private lemma Y_mix {k t s : ℝ} (hk : 1/2 ≤ k) (ht : 0 ≤ t) (hs : 0 ≤ s) (h : t+s=1)
    (x y X Y' : ℝ) : Y k (t*x+s*X) (t*y+s*Y') ≤ t*Y k x y+s*Y k X Y' := by
  unfold Y
  have h₁ := norm_mix hk ht hs x y X Y'
  have h₂ := norm_mix hk ht hs (x-1) y (X-1) Y'
  have h₃ := norm_mix hk ht hs x (y-1) X (Y'-1)
  rw [show t*(x-1)+s*(X-1)=t*x+s*X-1 by linarith] at h₂
  rw [show t*(y-1)+s*(Y'-1)=t*y+s*Y'-1 by linarith] at h₃
  linarith

private lemma Y_box {k b g l r d u : ℝ} (hk : 1/2 ≤ k)
    (hb : b ∈ Set.Icc l r) (hg : g ∈ Set.Icc d u) :
    Y k b g ≤ max (max (Y k l d) (Y k r d)) (max (Y k l u) (Y k r u)) := by
  have cx (y : ℝ) : ConvexOn ℝ Set.univ (fun x => Y k x y) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ X _ t s ht hs hh
    simpa [smul_eq_mul, ← add_mul,hh] using Y_mix hk ht hs hh x y X y
  have cy : ConvexOn ℝ Set.univ (Y k b) := by
    refine ⟨convex_univ, ?_⟩
    intro y _ Y' _ t s ht hs hh
    simpa [smul_eq_mul, ← add_mul,hh] using Y_mix hk ht hs hh b y b Y'
  exact (cy.le_max_of_mem_Icc (Set.mem_univ _) (Set.mem_univ _) hg).trans
    (max_le_max ((cx d).le_max_of_mem_Icc (Set.mem_univ _) (Set.mem_univ _) hb)
      ((cx u).le_max_of_mem_Icc (Set.mem_univ _) (Set.mem_univ _) hb))

private lemma norm_mono {k K : ℝ} (h : 0 ≤ k) (hh : k ≤ K) (x y : ℝ) :
    normK k x y ≤ normK K x y := by
  apply Real.sqrt_le_sqrt
  unfold normSqK
  nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h hh 2) (sq_nonneg y)]

private lemma Y_mono {k K : ℝ} (h : 0 ≤ k) (hh : k ≤ K) (b g : ℝ) : Y k b g ≤ Y K b g :=
  add_le_add (add_le_add (norm_mono h hh ..) (norm_mono h hh ..)) (norm_mono h hh ..)

private lemma sum3 {c x y z : ℝ} (hc : 0 ≤ c)
    (hz' : z^2 ≤ c*c) (hd : 0 ≤ c*c+z^2-x^2-y^2)
    (he : 0 ≤ (c*c+z^2-x^2-y^2)^2-4*x^2*y^2-4*c^2*z^2)
    (h : 64*c^2*x^2*y^2*z^2 ≤ ((c*c+z^2-x^2-y^2)^2-4*x^2*y^2-4*c^2*z^2)^2) :
    x+y+z ≤ c := by
  let d := c*c+z^2-x^2-y^2
  let e := d^2-4*x^2*y^2-4*c^2*z^2
  change 0 ≤ d at hd
  change 0 ≤ e at he
  change _ ≤ e^2 at h
  have aux {a b : ℝ} (hb : 0 ≤ b) (h : a^2 ≤ b^2) : a ≤ b := by nlinarith
  have h₁ : 8*c*x*y*z ≤ e := aux he (by nlinarith only [h])
  change 8*c*x*y*z ≤ d^2-4*x^2*y^2-4*c^2*z^2 at h₁
  have h₂ : 2*x*y+2*c*z ≤ d := aux hd (by nlinarith only [h₁])
  dsimp only [d] at h₂
  have h₃ : x+y ≤ c-z := aux (by nlinarith only [hz',hc]) (by nlinarith only [h₂])
  linarith

private lemma rad_sq {k x y : ℤ} (hk : (1/2 : ℝ) ≤ k / D) :
    (radicand k x y : ℝ) = (D*D*normK (k/D) (x/D) (y/D))^2 := by
  have hsq := normK_sq hk ((x : ℝ)/D) ((y : ℝ)/D)
  unfold normSqK at hsq
  unfold radicand
  push_cast
  norm_num [D] at hsq ⊢
  nlinarith only [hsq]

private lemma fits3_sound {c x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : fits3 c x y z = true) :
    let d := c*c+z-x-y
    let e := d*d-4*x*y-4*c*c*z
    0 ≤ c ∧ z ≤ c*c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 64*c*c*x*y*z ≤ e*e := by
  obtain ⟨hc,hn⟩ := Bool.and_eq_true_iff.mp h
  have hc' : 0 ≤ c := of_decide_eq_true hc
  lift c to ℕ using hc'
  lift x to ℕ using hx
  lift y to ℕ using hy
  lift z to ℕ using hz
  simp only [Int.toNat_natCast, fitsN,decide_eq_true_eq] at hn
  obtain ⟨h0,h1,h2,h3⟩ := hn
  zify [h1,h2] at h3
  zify [h1] at h2
  zify at h0 h1
  dsimp only
  constructor
  · positivity
  refine ⟨h0,by linarith only [h1],by nlinarith only [h2],?_⟩
  nlinarith only [h3]

private lemma corner_sound {k x y c : ℤ} (hk : (1/2 : ℝ) ≤ k / D)
    (h : cornerOK k x y c = true) : D*D*Y (k/D) (x/D) (y/D) ≤ (c : ℝ) := by
  let X := radicand k x y
  let Y' := radicand k (x-D) y
  let Z := radicand k x (y-D)
  let d := c*c+Z-X-Y'
  let e := d*d-4*X*Y'-4*c*c*Z
  have nn (a b : ℤ) : 0 ≤ radicand k a b := by
    exact_mod_cast (show (0 : ℝ) ≤ (radicand k a b : ℝ) by rw [rad_sq hk]; positivity)
  obtain ⟨hc,hz,hd,he,hf⟩ := fits3_sound (nn x y) (nn (x-D) y) (nn x (y-D)) h
  have HH : (0 : ℝ) ≤ c ∧ (Z : ℝ) ≤ c*c ∧ 0 ≤ (d : ℝ) ∧ 0 ≤ (e : ℝ) ∧
      64*(c : ℝ)*c*X*Y'*Z ≤ (e : ℝ)*e := by
    exact_mod_cast (show 0 ≤ c ∧ Z ≤ c*c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 64*c*c*X*Y'*Z ≤ e*e from ⟨hc,hz,hd,he,hf⟩)
  dsimp only [e,d,X,Y',Z] at HH
  push_cast at HH
  simp only [rad_sq hk] at HH
  have subD (a : ℤ) : ((a-D : ℤ) : ℝ)/D = (a : ℝ)/D-1 := by push_cast; ring
  simp only [subD] at HH
  obtain ⟨i,j,l,m,n⟩ := HH
  have hh := sum3 i
    j l (by nlinarith only [m]) (by nlinarith only [n])
  unfold Y
  linarith only [hh]

private lemma scaled_area {u z w : ℝ} {n : ℤ} (hn : 0 ≤ n) (hu : (n : ℝ) ≤ D*u)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (h : u ≤ w*(z+u)) :
    D*(n : ℝ) ≤ (D*w)*(D*z+n) := by
  rcases le_total w 1 with hh|hh
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hh), h]
  · have hn' : 0 ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [mul_nonneg hn' (sub_nonneg.mpr hh),mul_nonneg hw hz]

private lemma grid_ps {K : ℤ} (hk : D ≤ 2*K) (i j : ℝ) :
    0 ≤ ((D*D : ℤ) : ℝ)*i*i+D*D*i*j+((K*K : ℤ) : ℝ)*j*j := by
  have hh : (D : ℝ) ≤ 2*(K : ℝ) := by dsimp only [D] at *; exact_mod_cast hk
  have hnn : 0 ≤ (K : ℝ)^2-(D : ℝ)^2/4 := by norm_num [D] at hh ⊢; nlinarith
  push_cast
  nlinarith only [sq_nonneg ((D : ℝ)*i+D*j/2), mul_nonneg hnn (sq_nonneg j)]

private lemma grid_metric {k z w : ℝ} {K : ℤ} (hk : 1/2 ≤ k) (hK : D ≤ 2*K)
    (hKk : (K : ℝ) ≤ D*k) :
    ((D*D : ℤ) : ℝ)*(D*z)*(D*z)+D*D*(D*z)*(D*w)+((K*K : ℤ) : ℝ)*(D*w)*(D*w)
    ≤ (D*D*normK k z w)^2 := by
  have hnn : 0 ≤ (K : ℝ) := by exact_mod_cast (show 0 ≤ K by dsimp [D] at hK; omega)
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hKk 2) (sq_nonneg (D*w))
  have hs := normK_sq hk z w
  unfold normSqK at hs
  push_cast
  nlinarith only [he,hs]

private lemma cut_physical {k z w u v : ℝ} {K l U m : ℤ} {W : ℕ}
    (hk : 1/2 ≤ k) (hK : D ≤ 2*K) (hKk : (K : ℝ) ≤ D*k)
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hlu : (l : ℝ) ≤ D*u) (hmv : (m : ℝ) ≤ D*v)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hU : D*w ≤ U) (hs : 1 ≤ z+w)
    (hu : u ≤ w*(z+u)) (hv : v ≤ z*(w+v)) (sw : Bool) :
    ((if sw then cut (K*K) (D*D) l U m W else cut (D*D) (K*K) l U m W : ℤ) : ℝ)
      ≤ D*D*(if sw then normK k w z else normK k z w) := by
  have h1 := scaled_area hl hlu hz hw hu
  have h2 := scaled_area hm hmv hw hz hv
  have h0 : (D : ℝ) ≤ D*z+D*w := by linarith
  have hx : 0 ≤ (D : ℝ)*z := by positivity
  have hy : 0 ≤ (D : ℝ)*w := by positivity
  cases sw
  · apply cut_sound (by decide) (mul_self_nonneg K) hl hm hx hy hU h0 h1 h2
      (mul_nonneg (by norm_num [D]) (normK_nonneg ..)) (grid_metric hk hK hKk)
    exact grid_ps hK
  · apply cut_sound (mul_self_nonneg K) (by decide) hl hm hx hy hU h0 h1 h2
      (mul_nonneg (by norm_num [D]) (normK_nonneg ..))
    · have h := grid_metric (z:=w) (w:=z) hk hK hKk
      linarith only [h]
    · intro i j
      linarith only [grid_ps hK j i]

private structure Data where
  k : ℝ
  b : ℝ
  g : ℝ
  s : ℝ
  z : ℝ
  w : ℝ
  Z : ℝ
  W : ℝ
  hk : 1/2 < k
  hb : 0 < b
  hg : 0 < g
  hsum : b+g ≤ 1
  hsa : 1-b-g ≤ s
  hsb : b ≤ s
  hsg : g ≤ s
  hz : 0 ≤ z
  hw : 0 ≤ w
  hzw : 1 ≤ z+w
  hwg : w ≤ g
  h1 : g ≤ w*(z+g)
  h2 : s+b ≤ z*(w+s+b)
  hZ : 0 ≤ Z
  hW : 0 ≤ W
  hZW : 1 ≤ Z+W
  hZb : Z ≤ b
  h3 : b ≤ Z*(W+b)
  h4 : s+g ≤ W*(Z+s+g)
  h41 : ¬ InAnalytic41 b g
  h42 : ¬ InAnalytic42 b g k

private def Data.Good (p : Data) := Y p.k p.b p.g < normK p.k p.z p.w + normK p.k p.Z p.W

private structure Fits (p : Data) (q : Box) : Prop where
  b0 : (q.b : ℝ) ≤ D*p.b
  b1 : D*p.b ≤ q.B
  g0 : (q.g : ℝ) ≤ D*p.g
  g1 : D*p.g ≤ q.G
  k0 : (q.k : ℝ) ≤ D*p.k
  k1 : D*p.k ≤ q.K

private lemma outside_sound {p : Data} {q : Box} (f : Fits p q) (h : outside q = true) :
    p.Good := by
  unfold outside at h
  rw [decide_eq_true_eq] at h
  have ⟨hl,hr,hd,hu,hk,hK⟩ := f
  rcases h with h|h|⟨h,i,j⟩|⟨h,i,j,t⟩
  · have hh : (D : ℝ) < q.b+(q.g : ℝ) := by dsimp only [D] at *; exact_mod_cast h
    exfalso
    linarith [p.hsum]
  · have hh : 5*((q.B : ℝ)+q.G) ≤ D := by dsimp only [D] at *; exact_mod_cast h
    exact (p.h41 ⟨p.hb,p.hg,by linarith⟩).elim
  · have h' : 32*(q.B : ℝ) ≤ D := by dsimp only [D] at *; exact_mod_cast h
    have i' : (D : ℝ) ≤ 6*(q.g : ℝ) := by dsimp only [D] at *; exact_mod_cast i
    have j' : 32*(q.G : ℝ) ≤ 17*D := by dsimp only [D] at *; exact_mod_cast j
    exact (p.h42 (.inl ⟨p.hb,by linarith,by linarith,by linarith⟩)).elim
  · have h' : 32*(q.G : ℝ) ≤ D := by dsimp only [D] at *; exact_mod_cast h
    have i' : (D : ℝ) ≤ 6*(q.b : ℝ) := by dsimp only [D] at *; exact_mod_cast i
    have j' : 32*(q.B : ℝ) ≤ 17*D := by dsimp only [D] at *; exact_mod_cast j
    have t' : 7*(D : ℝ) ≤ 8*(q.k : ℝ) := by dsimp only [D] at *; exact_mod_cast t
    exact (p.h42 (.inr ⟨p.hg,by linarith,by linarith,by linarith,by linarith⟩)).elim

private lemma passes_sound {p : Data} {q : Box} {w t : Nat} (f : Fits p q)
    (h : passes q w t = true) : p.Good := by
  let s := max (D-q.B-q.G) (max q.b q.g)
  let c := cut (D*D) (q.k*q.k) q.g q.G (s+q.b) w + cut (q.k*q.k) (D*D) q.b q.B (s+q.g) t - 1
  change ((((decide (0 ≤ q.b ∧ 0 ≤ q.g ∧ D ≤ 2*q.k) && cornerOK q.K q.b q.g c) &&
    cornerOK q.K q.B q.g c) && cornerOK q.K q.b q.G c) && cornerOK q.K q.B q.G c) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hb,hg,hk⟩,h00⟩,h10⟩,h01⟩,h11⟩ := h
  have hs : (s : ℝ) ≤ D*p.s := by
    simp only [s,D,Int.cast_ofNat,Int.cast_max,Int.cast_sub,max_le_iff]
    exact ⟨by linarith [f.b1,f.g1,p.hsa],by linarith [f.b0,p.hsb],by linarith [f.g0,p.hsg]⟩
  have hs0 : 0 ≤ s := hb.trans ((le_max_left ..).trans (le_max_right ..))
  have c1 := cut_physical (W:=w) p.hk.le hk f.k0 hg (add_nonneg hs0 hb) f.g0
    (show ((s+q.b : ℤ) : ℝ) ≤ D*(p.s+p.b) by push_cast; linarith [f.b0])
    p.hz p.hw (show D*p.w ≤ (q.G : ℝ) by linarith [f.g1,p.hwg]) p.hzw p.h1
    (show p.s+p.b ≤ p.z*(p.w+(p.s+p.b)) by simpa [add_assoc] using p.h2) false
  have c2 := cut_physical (W:=t) p.hk.le hk f.k0 hb (add_nonneg hs0 hg) f.b0
    (show ((s+q.g : ℤ) : ℝ) ≤ D*(p.s+p.g) by push_cast; linarith [f.g0])
    p.hW p.hZ (show D*p.Z ≤ (q.B : ℝ) by linarith [f.b1,p.hZb])
    (show 1 ≤ p.W+p.Z by linarith [p.hZW]) p.h3
    (show p.s+p.g ≤ p.W*(p.Z+(p.s+p.g)) by simpa [add_assoc] using p.h4) true
  simp only [Bool.false_eq_true,if_false,if_true] at c1 c2
  have kK : p.k ≤ (q.K : ℝ)/D := by linarith [f.k1]
  have kH := p.hk.le.trans kK
  have bb : p.b ∈ Set.Icc ((q.b : ℝ)/D) ((q.B : ℝ)/D) := ⟨by linarith [f.b0],by linarith [f.b1]⟩
  have gg : p.g ∈ Set.Icc ((q.g : ℝ)/D) ((q.G : ℝ)/D) := ⟨by linarith [f.g0],by linarith [f.g1]⟩
  have yy := (Y_mono (by linarith [p.hk]) kK p.b p.g).trans (Y_box kH bb gg)
  have yu : D*D*Y p.k p.b p.g ≤ (c : ℝ) := by
    apply (mul_le_mul_of_nonneg_left yy (by norm_num [D] : 0 ≤ (D : ℝ)*D)).trans
    simp only [mul_max_of_nonneg _ _ (by norm_num [D] : 0 ≤ (D : ℝ)*D),max_le_iff]
    exact ⟨⟨corner_sound kH h00, corner_sound kH h10⟩, corner_sound kH h01, corner_sound kH h11⟩
  have hh' : (c : ℝ) < (cut (D*D) (q.k*q.k) q.g q.G (s+q.b) w : ℝ) +
    (cut (q.k*q.k) (D*D) q.b q.B (s+q.g) t : ℝ) := by dsimp [c]; push_cast; linarith
  unfold Data.Good
  linarith only [yu, hh', c1, c2]


private def Covered (q : Box) := ∀ p : Data, Fits p q → p.Good

private theorem join {q : Box} (axis : Nat) (l : Covered (bisect q axis).1)
    (r : Covered (bisect q axis).2) : Covered q := by
  intro p h
  rcases axis with _|_|a
  · rcases le_total (D*p.b) (((q.b+q.B)/2 : ℤ) : ℝ) with hh|hh
    · exact l p ⟨h.b0,hh,h.g0,h.g1,h.k0,h.k1⟩
    · exact r p ⟨hh,h.b1,h.g0,h.g1,h.k0,h.k1⟩
  · rcases le_total (D*p.g) (((q.g+q.G)/2 : ℤ) : ℝ) with hh|hh
    · exact l p ⟨h.b0,h.b1,h.g0,hh,h.k0,h.k1⟩
    · exact r p ⟨h.b0,h.b1,hh,h.g1,h.k0,h.k1⟩
  · rcases le_total (D*p.k) (((q.k+q.K)/2 : ℤ) : ℝ) with hh|hh
    · exact l p ⟨h.b0,h.b1,h.g0,h.g1,h.k0,hh⟩
    · exact r p ⟨h.b0,h.b1,h.g0,h.g1,hh,h.k1⟩

private theorem checked {q : Box} (t : Tree) (h : t.test q = true) : Covered q := by
  induction t generalizing q with
  | skip => exact fun _ f => outside_sound f h
  | leaf w t => exact fun _ f => passes_sound f h
  | fork i l r hl hr =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact join i (hl a) (hr b)

-- Finite certificate data
private theorem block0 : Covered ⟨0,768,0,1536,6144,12288⟩ :=
  checked (unpack 1 0x0) (by decide +kernel)

private theorem block1 : Covered ⟨0,768,1536,2304,6144,9216⟩ :=
  checked (.fork 0 (unpack 8 0x360006c13800360006c000d8270006c43849b00006c000d8270006c000d8001b04e000d887093651c001b) (.fork 1 (.fork 2 (unpack 4 0x162f31bc5740030084fb2d8051003c012b536758ae80060109e40840a20078023fc293f4c30ae80060109c0cca0a2007802527e98615d000c0217e81a414a00d8047f685c272e01a0ae800601099f7440a20078024a4000015d000c02130000014400f0047f84e5c03415d000c0217b287c14a00d80494800002ba0018042f0000029401b008ff10b711c) (.fork 2 (unpack 3 0x1847cda05740030085222d3051003c012f829480ae8006010a302600a20078023fc2e760368ae8006010a1c6a00a20078025ad3e0315d000c0214124c814400f0047f885c) (unpack 4 0x1a5e5db016800600854cedb051003c0133b927502e75062d0a83c760a20078023fc32aaec68ae8006010a6e2b20a2007802633a20615d000c0214b20d814400f0047f885c33ba98d8adc009010c90bbc0a5006c02636063415b80120218dcbdc14a00d8047f800348db))) (.fork 2 (unpack 4 0x162f31bc5740030082d6a5f04e0048012b536758ae80060105927a209c0090023fc293f4c30ae800601055ee5e09c009002527e98615d000c020f1e23413e0108047f685c272e01a0ae800601052e12009c0090024a4000015d000c020a000001380120047f84e5c03415d000c020eccc4013e01080494800002ba0018041d0000027c021008ff10b711c) (.fork 2 (unpack 3 0x1847cda057400300830fb5d04e0048012f829480ae8006010601dd409c0090023fc2e760368ae80060105e4fdc09c0090025ad3e0315d000c020b919a41380120047f885c) (unpack 4 0x1a5e5db016800600834e3a404e00480133b927502e75062d067c2d409c0090023fc34bcbb602d000c010897cc609f00840267724ea05cea0c5a10f9c2813e0108047f885b32aaec68ae800601065c93e09c0090026555d8d15d000c0210c50f413e0108047f6633a20615d000c020c7b5101380120047f8cbc))))) (by decide +kernel)

private theorem block2 : Covered ⟨0,384,1536,2304,9216,12288⟩ :=
  checked (unpack 8 0x360006c13800360006c000d8270006c43849b00006c000d8270006c000d8001b04e000d887093651c001b) (by decide +kernel)

private theorem block3 : Covered ⟨384,768,1536,1920,9216,12288⟩ :=
  checked (.fork 2 (.fork 0 (unpack 6 0x1e80013816e0048085ada2c051003c013bf6c8c02dc009010b417780a20078023fc3aede4082dc009010b282060a200780273cab1905b801202161e80814400f0047f885c001a38dd2bf02dc009010af6d700a20078026faac5705b80120215bdca414400f0047f86d9c05705b801202158ed4c14400f004d71c47e0b70024042ac19c828801e008ff10b8003519c001b) (.fork 2 (unpack 3 0x1c5c473c16800600857b6b8051003c0137b8c5202d000c010adee520a20078023fc36b984502d000c010ac76a60a20078026b75a7605a0018021560ce414400f0047f885c) (unpack 4 0x1e5e41481680060085ada2c051003c013bbad9582d000c010b417780a20078023fc3cbc82902d000c010d3e0140a5006c027775b2b05a0018021a5280414a00d8047f885b3ab99f002d000c010b282060a200780275733e005a0018021a29be014a00d8047f67371b2a05a001802161e80814400f0047f8cbc))) (.fork 0 (.fork 1 (unpack 1 0x0) (.fork 2 (unpack 6 0x2093f4c016e0048085e38f2051003c01401d83f02dc009010bab7680a20078023fc001a3f1363e02dc009010b904520a20078027c1319a05b80120216eb14014400f0047f885c001b001a) (unpack 7 0x22ecdd8816e004808624a21051003c014553f7f02dc009010c3a5860a20078023fc44ce42982dc009010c2b8a20a2007802889136905b8012021839b2814400f0047f885c433d78282dc009010bffcfc0a2007802846522805b80120217c678014400f0047f80036003495c001b001a))) (.fork 1 (unpack 7 0x226b8d301680060086f8be805280360143d2a3c82d000c010dd9bfa0a5006c023fc001a42ce78f02d000c010dc26180a5006c0283953aa05a0018021b56c5414a00d8047f885c001b001a40c714a02d000c010d94c340a5006c027f87c5c05a0018021afd06814a00d8047f87d8218805a0018021ad145c14a00d804f6fa54e0b4003004354c89029401b008ff10b8003519c) (.fork 2 (unpack 4 0x20a4672c1680060085ea8f3051003c0140c714a02d000c010bc71e40a20078023fc3fc3e2e02d000c010bab7680a20078027fe07be05ac015021756ed014400f0047f485c3ec10c402d000c010b904520a20078027dd385a05ac0150217208a414400f0047f47b7d2a705a00180216eb14014400f0047f8cbc) (.fork 2 (unpack 3 0x21a8425816800600860722e051003c0142ce78f02d000c010bffcfc0a20078023fc424c81002d000c010bf17720a200780283953aa05a00180217c678014400f0047f885c) (unpack 4 0x22acb884168006008624a21051003c0144d71a602d000c010c3a5860a20078023fc43d2a3c82d000c010c1cd940a200780287a547905a00180219f2cb414700e4047f685c459920f02d600a810c494420a20078028a2a27f05ac015021874b0c14400f0047f889222dc05ac01502185714414400f0051034a880b5802a04307365028801e008ff10b911a)))))) (by decide +kernel)

private theorem block4 : Covered ⟨384,768,1920,2304,9216,10752⟩ :=
  checked (.fork 2 (.fork 2 (unpack 3 0x1b5cc22816800600836f85d04e00480135bad3b02d000c0106bd69609c0090023fc36b984502d000c0108cf56a09f0084026b75a7605a001802116691c13e0108047f885b) (unpack 5 0x1c5c473c1680060083922b904e00480137b8c5202d000c0107015b009c0090023fc396136402dc00901073615e09c00900272eda6205c400f020e6c2bc1380120047f471ba57e05b8012020e48ae41380120047f86faac5705b8012020e02b60138012004df558ae0b700240423afd5027c021008fed0b957a)) (.fork 1 (.fork 2 (unpack 3 0x1d9d16f81680060084aa4a104f8042013ab99f002d000c01094535c09f0084023fc3a392d302d000c010935fb609f0084027371b2a05a001802124dca013e0108047f885c) (unpack 4 0x1e5e41481680060084c1c3d04f8042013bbad9582d000c01096416a09f0084023fc3d84bdc82dc00901099376009f0084027a0004e05b80120213070f413e0108047f878f6b6805b80120212e77a413e010804efdb2300b700240425905a827c021008ff10b911a)) (.fork 2 (unpack 3 0x1d9d16f81680060083bf5ff04e0048013ab99f002d000c01076c54e09c0090023fc3a392d302d000c01075a14c09c0090027371b2a05a0018020e8fffc1380120047f885c) (unpack 4 0x1e5e41481680060083db81504e0048013bbad9582d000c01079155e09c0090023fc3d84bdc82dc0090107ca19409c0090027a0004e05b8012020f6e0541380120047f878f6b6805b8012020f482d8138012004efdb2300b70024041e45578270024008ff10b911a)))) (by decide +kernel)

private theorem block5 : Covered ⟨384,576,1920,2304,10752,12288⟩ :=
  checked (.fork 1 (.fork 2 (.fork 2 (unpack 4 0x1f89b1f016e0048084e20c704f8042013f1363e02dc009010aa8a4c0a0807e023fb3fc4c8d02e20078109d497009f0084027e7bdb405c400f02138831c13e0108047f885a3e8e6f002dc0090109b3bec09f0084027c1319a05b801202134710c13e0108047f885c) (unpack 4 0x20f7f0a416e00480851044a04f80420141ad35482dc009010a17f5409f0084023fc4127e9802dc009010a06e8009f00840282b365405c400f02140dd0013e0108047f485c40a2ae402dc0090109f5fe809f008402803b07e05b80120213ca71c13e0108047f881a557505c400f0213ebfd013e010805012ecbc0b8801e042794e3827c021008ff10b511c)) (.fork 2 (.fork 2 (unpack 4 0x215bfe8016e00480851d3d804f80420142ef19882e2007810a3a7b009f0084028615fcf05ca00d821474f6013e0108047f485a427545282dc009010a31cc209f008402846522805b80120214524c813e0108047f885c) (unpack 4 0x21e1813016e00480852ec7a04f804201433d78282dc009010a4bf3409f0084023fc43fd9f582e2007810a5d8f409f00840286ecac405c400f021497e6813e0108047f887fb3eb05c400f02166809c14100fc050dd95880b8801e042c9019028201f808ff10b711a)) (.fork 0 (.fork 2 (unpack 3 0x22a805e0171003c0854518904f804201450c56802e2007810a8132209f0084023fc4484f4e82e2007810a6f4ee09f0084028909e9d05c400f02168847c14100fc047f685c) (unpack 4 0x232f7ebc171003c0855742e04f804201468081682e5006c10aae85c09f0084023fa461b3cd02e2007810aa563409f0084023fc45d77ef02e2007810a9c49a09f0084028b2787d05c400f02152672013e0108047f885c)) (unpack 4 0x22ecdd8816e004808552b1a04f8042014553f7f02dc009010a9339009f0084023fc45fa5f202df008410aa563409f0084028ae782305be01082152672013e0108047f885a44ce42982dc009010a8132209f00840289da5f605be01082150264413e0108047f4889136905b80120214de9dc13e0108047f8cbc)))) (.fork 2 (.fork 2 (unpack 4 0x1f89b1f016e0048084022f104e0048013f1363e02dc0090108e2a9609d808a023fb3fc4c8d02e20078108181fe09c0090027e7bdb405c400f021008bc41380120047f885a3e8e6f002dc0090107f0c7009c0090027c1319a05b8012020fbab581380120047f885c) (unpack 4 0x20f7f0a416e0048084398ba04e00480141ad35482dc009010868d1409c0090023fc4127e9802dc00901085465009c00900282b365405c400f0210a8ca01380120047f485c401d83f02dc00901082c0c409c009002803b07e05b801202120df8813b0114047f681a557505c400f02108046c138012005012ecbc0b8801e0420b0310270024008ff10b511c)) (.fork 2 (.fork 2 (unpack 4 0x215bfe8016e00480844914a04e00480142ef19882e200781089229409c0090028615fcf05ca00d8211245281380120047f485a427545282dc009010887c3409c009002846522805b80120210fad001380120047f885c) (unpack 4 0x21e1813016e00480845e15804e004801433d78282dc0090108a714e09c0090023fc43fd9f582e20078108bc2b009c00900286ecac405c400f02114e29c1380120047f887fb3eb05c400f021315dc813b0114050dd95880b8801e0425de7f8276022808ff10b711a)) (.fork 0 (unpack 4 0x232f7ebc171003c0848e8d004e004801461b3cd02e20078109122aa09c0090023fc45d77ef02e200781090745a09c0090028b2787d05c400f0211f8d681380120047f885c450c56802e20078108e6d6409c0090028909e9d05c400f0211a2d6c1380120047f88a18ad005c400f02136400013b0114051213d3a0b8801e0426798f0276022808ff10b711c) (unpack 4 0x22ecdd8816e00480848915504e0048014553f7f02dc0090108fc6b409c0090023fc45fa5f202df0084109122aa09c0090028ae782305be0108211f8d681380120047f885a44ce42982dc0090108e6d6409c009002889136905b80120211a2d6c1380120047f885c))))) (by decide +kernel)

private theorem block6 : Covered ⟨576,768,1920,2304,10752,12288⟩ :=
  checked (.fork 2 (.fork 2 (unpack 3 0x1fa135f416800600840c0ff04e0048013ec10c402d000c0108045e209c0090023fc3dbe95382d000c0107dd5ac09c0090027b7d2a705a001802134710c13e0108047f685c) (unpack 4 0x20638a5016800600842a32804e00480140c714a02d000c010a06e8009f0084023fb417a8c382d600a810868d1409c00900281ee12f05ac0150210a8ca01380120047f885a404570a02d000c01084023609c00900280e733d05ac01502108046c1380120047f47f87c5c05a00180210581881380120047f8cbc)) (.fork 1 (.fork 2 (unpack 3 0x21a8425816800600852ec7a04f80420142ce78f02d000c010a4bf3409f0084023fc424c81002d000c010a3a7b009f00840283953aa05a00180214524c813e0108047f885c) (unpack 4 0x22acb884168006008552b1a04f80420144d71a602d000c010a9339009f0084023fc459920f02d600a810aa563409f0084028a2a27f05ac01502152672013e0108047f885a4454d5d82d000c010a8132209f00840289222dc05ac01502150264413e0108047f487a547905a00180214de9dc13e0108047f8cbc)) (.fork 2 (unpack 3 0x21a8425816800600845e15804e00480142ce78f02d000c0108a714e09c0090023fc424c81002d000c01089229409c00900283953aa05a00180210fad001380120047f885c) (unpack 4 0x22acb88416800600848915504e00480144d71a602d000c0108fc6b409c0090023fc459920f02d600a8109122aa09c0090028a2a27f05ac0150211f8d681380120047f885a4454d5d82d000c0108e6d6409c00900289222dc05ac0150211cdac81380120047f487a547905a00180211a2d6c1380120047f8cbc)))) (by decide +kernel)

private theorem block7 : Covered ⟨0,768,2304,3072,6144,9216⟩ :=
  checked (.fork 0 (unpack 1 0x0) (.fork 1 (.fork 2 (unpack 4 0x162f31bc5740030080b7f1904b0054012b536758ae800601014ac7609600a8023fc293f4c30ae800601010365009600a802527e98615d000c020660a701320138047f685c272e01a0ae80060100bfcc409600a8024a4000015d000c02010000012c0150047f84e5c03415d000c0205ed12013201380494800002ba0018040b00000264027008ff10b711c) (.fork 2 (unpack 3 0x1847cda0574003008106dcf04b0054012f829480ae80060101e4dbe09600a8023fc2e760368ae80060101bcede09600a8025ad3e0315d000c02032be0412c0150047f885c) (unpack 4 0x1a5e5db016800600815d44004b00540133b927502e75062d028deee09600a8023fc34bcbb602d000c0104a7fb2099009c0267724ea05cea0c5a0903a001320138047f885b32aaec68ae800601026243e09600a8026555d8d15d000c0208b8e381320138047f6633a20615d000c02046f0ec12c0150047f8cbc))) (.fork 2 (unpack 4 0x162f31bc574003007e9f5b30480060012b536758ae800600fd0d6fe09000c0023fc293f4c30ae800600fcae9ee09000c002527e98615d000c01fdb04a41260168047f685c272e01a0ae800600fc54cd209000c0024a4000015d000c01f8000001200180047f84e5c03415d000c01fd13c2412601680494800002ba001803f90000024c02d008ff10b711c) (.fork 2 (unpack 3 0x1847cda0574003007f0818f0480060012f829480ae800600fdd9f9009000c0023fc2e760368ae800600fda4fbc09000c0025ad3e0315d000c01fae27541200180047f885c) (unpack 4 0x1a5e5db0168006007f7aab804800600133b927502e75062cfeba38a09000c0023fc34bcbb602d000c0100d443a09300b40267724ea05cea0c5a01415f01260168047f885b32aaec68ae800600fe8052609000c002633a20615d000c01fc8f4a81200180047f885c))))) (by decide +kernel)

private theorem block8 : Covered ⟨0,384,2304,3072,9216,12288⟩ :=
  checked (unpack 1 0x0) (by decide +kernel)

private theorem block9 : Covered ⟨384,768,2304,2688,9216,10752⟩ :=
  checked (.fork 2 (.fork 2 (unpack 3 0x1b5cc22816800600818b41404b00540135bad3b02d000c0102e80ea09600a8023fc36b984502d000c0104f6b5e099009c026b75a7605a001802099de501320138047f885b) (unpack 4 0x1c5c473c1680060081bb17b04b00540137b8c5202d000c010345e2e09600a8023fc396136402dc00901038eae009600a80271ba57e05b80120206ec5ec12c0150047f86faac5705b801202068bc5c12c015004df558ae0b7002404147d140264027008fed0b911a)) (.fork 2 (unpack 4 0x1d9d16f81680060081f97a204b0054013ab99f002d000c0103d98aa09600a8023fc3a392d302d000c0103c05bc09600a8027371b2a05a001802074ecf012c0150047f885c3b3a2df02d000c0105b377e099009c0275733e005a0018020b3b6881320138047f874725a605a0018020b10464132013804e6e36540b400300415cb120264027008ff10b911b) (.fork 2 (unpack 4 0x1e1dd0381680060082133b804b0054013c7b5b402dc00901042677009600a80278f6b6805b8012020bbf2d41320138047f685a3bbad9582d000c01040c98609600a8027775b2b05a0018020b92dc41320138047f685c) (unpack 4 0x1e5e414816800600822048104b0054013cbc82902d000c0105f5f1a099009c023fb3d84bdc82dc00901045ae3809600a8027a0004e05b801202088120412c0150047f87b097b905b8012020c18fe0132013804f40009c0b700240417d7c68264027008ff10b711a)))) (by decide +kernel)

private theorem block10 : Covered ⟨384,576,2304,2688,10752,12288⟩ :=
  checked (.fork 2 (.fork 2 (.fork 2 (unpack 3 0x1f47378016e0048082481c904b0054013e098cd02dc00901047571409600a8023fc3e8e6f002dc00901063a306099009c027c1319a05b8012020c467d01320138047f885b) (unpack 4 0x1fcc358016e0048082633bc04b0054013fc4c8d02e20078104c677809600a8027f8991a05c400f020cd15501320138047f685a3f1363e02dc0090104ab3b409600a8027e26c7c05b8012020ca2a8c1320138047f685c)) (.fork 0 (unpack 4 0x20f063bc171003c0829ad5d04b0054014159b2a02e200781051987c09600a8023fc40d2aba82e20078104fd9dc09600a802809765e05c400f0209c3db412c0150047f885c41e0c7782e20078106c7f72099009c0282b365405c400f020d5fb241320138047f881a557505c400f020d2fd9c132013805012ecbc0b8801e041a00ca8264027008ff10b911b) (unpack 4 0x20d69aa416e00480829ad5d04b0054014127e9802dc00901051987c09600a8023fc401d83f02dc0090104e1eda09600a802803b07e05b8012020b5eb3012f0144047f685c41ad35482dc0090106c7f72099009c02824fd3005b8012020d5fb241320138047f8803b07e05b8012020d0065413201380500760fc0b70024041d51c4026a025808fed0b911b))) (.fork 1 (.fork 2 (.fork 2 (unpack 3 0x217d5c5416e0048083828e404c804e0142b7fd002dc0090106f8c8e099009c023fc427545282dc0090106ec81e099009c02846522805b8012020dc08e41320138047f885c) (unpack 4 0x21e1813016e00480839530d04c804e01433d78282dc0090107117c8099009c023fc43fd9f582e200781072a61a099009c0286ecac405c400f020e22f901320138047f887fb3eb05c400f020fe29cc135012c050dd95880b8801e041f696e026a025808ff10b711a)) (.fork 0 (unpack 4 0x232f7ebc171003c083ce67604c804e01461b3cd02e200781078fe66099009c023fc45d77ef02e20078107830a8099009c028b2787d05c400f020eec7601320138047f885c450c56802e200781075cc10099009c028909e9d05c400f020e86f101320138047f88a18ad005c400f02103f7c4135012c051213d3a0b8801e042021bd826a025808ff10b711c) (unpack 4 0x22ecdd8816e0048083c7f3304c804e0145fa5f202df00841078fe66099009c023fa4553f7f02dc0090107763b0099009c023fc44ce42982dc00901075cc10099009c02889136905b8012020e86f101320138047f885c))) (.fork 2 (.fork 2 (unpack 3 0x217d5c5416e0048082be80c04b00540142b7fd002dc00901056ea0409600a8023fc427545282dc0090105604d809600a802846522805b8012020aa412412c0150047f885c) (unpack 4 0x21e1813016e0048082d43da04b005401433d78282dc00901058b71009600a8023fc43fd9f582e20078105a87b409600a80286ecac405c400f020b16e2012c0150047f8883688b05ca00d820b50f6812c0150050e4c6ee0b9401b04162dc4025802a008ff10b511a)) (.fork 0 (unpack 4 0x232f7ebc171003c08316f7804b005401461b3cd02e200781061ee1c09600a8023fc45d77ef02e200781060fe2e09600a8028b2787d05c400f020c01e4812c0150047f885c450c56802e20078105e33c009600a8028909e9d05c400f020b8b7e012c0150047f88a18ad005c400f020d3bcfc12f0144051213d3a0b8801e041a0a40825e028808ff10b711c) (unpack 4 0x22ecdd8816e00480830f70e04b00540145fa5f202df00841061ee1c09600a8023fa4553f7f02dc009010600f2409600a8023fc44ce42982dc0090105e33c009600a802889136905b8012020b8b7e012c0150047f885c))))) (by decide +kernel)

private theorem block11 : Covered ⟨576,768,2304,2688,10752,12288⟩ :=
  checked (.fork 2 (.fork 2 (unpack 3 0x1f6086201680060082559da04b0054013dbe95382d000c01047571409600a8023fc3ec10c402d000c010651546099009c027b7d2a705a0018020c467d01320138047f885b) (unpack 4 0x20638a5016800600828cc3e04b00540140c714a02d000c0106afd92099009c023fb417a8c382d600a810535aba09600a80281ee12f05ac015020a330f812c0150047f885a404570a02d000c0104fd9dc09600a8027f87c5c05a00180209c3db412c0150047f885c)) (.fork 2 (unpack 4 0x21a842581680060082d43da04b00540142ce78f02d000c01058b71009600a8023fc424c81002d000c01056ea0409600a80283953aa05a0018020aa412412c0150047f885c435084b02d000c01072a61a099009c02859cf1e05a0018020e22f901320138047f8849902005a0018020df191c132013805072a7540b40030041b811c8264027008ff10b911b) (.fork 2 (unpack 3 0x222a6aec1680060082f19e004b00540143d2a3c82d000c0105c5bf009600a8023fc4454d5d82d000c01075cc10099009c0287a547905a0018020e86f101320138047f885b) (unpack 4 0x22acb88416800600830f70e04b00540145792b902d300b41061ee1c09600a8023fa44d71a602d000c010600f2409600a8023fc459920f02d600a81061ee1c09600a8028a2a27f05ac015020c01e4812c0150047f88b3241e05ac015020f1fccc13201380514544fe0b5802a041dd8ec0264027008ff10b711a)))) (by decide +kernel)

private theorem block12 : Covered ⟨384,768,2688,3072,9216,10752⟩ :=
  checked (.fork 2 (.fork 2 (unpack 3 0x1b5cc228168006007fb79c804800600135bad3b02d000c00ff31acc09000c0023fc36b984502d000c01013e9ec09300b4026b75a7605a0018020211d1c1260168047f885b) (unpack 4 0x1c5c473c168006007ff6f8a048006001396136402dc00901000e60009000c00271ba57e05b801201ffdbe281200180047f885a383899302d000c00ffcdcf809000c0026f718a405a001801ff5bf581200180047f885c)) (.fork 2 (unpack 4 0x1d9d16f81680060080498d10480060013ab99f002d000c01007178c09000c0023fc3a392d302d000c01005023e09000c0027371b2a05a001802005e3741200180047f885c3b3a2df02d000c01023d6ce09300b40275733e005a00180204401e41260168047f874725a605a0018020405e94126016804e6e36540b4003004079876024c02d008ff10b911b) (.fork 2 (unpack 4 0x1e1dd03816800600806ba100480060013c7b5b402dc0090100d742009000c00278f6b6805b80120204f1e401260168047f685a3bbad9582d000c0100b507e09000c0027775b2b05a00180204b61bc1260168047f685c) (unpack 4 0x1e5e414816800600807ce410480060013cbc82902d000c01029719209300b4023fb3d84bdc82dc00901011c9a409000c0027a0004e05b80120201f39041200180047f87b097b905b801202056b068126016804f40009c0b70024040a5c64824c02d008ff10b711a)))) (by decide +kernel)

private theorem block13 : Covered ⟨384,576,2688,3072,10752,12288⟩ :=
  checked (.fork 2 (.fork 2 (.fork 2 (unpack 3 0x1f47378016e0048080b19110480060013e098cd02dc00901013fb8409000c0023fc3e8e6f002dc0090102f31fc09300b4027c1319a05b80120205a86041260168047f885b) (unpack 4 0x1fcc358016e0048080d56c50480060013fc4c8d02e20078101aad8a09000c0027f8991a05c400f0206638e01260168047f685a3f1363e02dc009010186d7a09000c0027e26c7c05b8012020624a441260168047f685c)) (.fork 0 (unpack 4 0x20f063bc171003c0811ee6b0480060014159b2a02e20078102189f809000c0023fc40d2aba82e20078101f3bca09000c002809765e05c400f02039e4a01200180047f885c41e0c7782e20078103b232209300b40282b365405c400f02072367c1260168047f881a557505c400f0206e2f00126016805012ecbc0b8801e040d45f9024c02d008ff10b911b) (unpack 4 0x20d69aa416e00480811ee6b0480060014127e9802dc0090102189f809000c0023fc41c6e1602df00841023dcd609000c002828162105be0108204313f01200180047f885a40a2ae402dc0090101f3bca09000c002803b07e05b801202039e4a01200180047f885c))) (.fork 1 (.fork 2 (.fork 2 (unpack 3 0x217d5c5416e004808202473049805a0142b7fd002dc0090103f3f4809300b4023fc427545282dc0090103e36b209300b402846522805b80120207a5e481260168047f885c) (unpack 4 0x21e1813016e00480821b5f4049805a01433d78282dc00901041538a09300b4023fc43fd9f582e2007810436be809300b40286ecac405c400f02082a7141260168047f8883688b05ca00d82086d7d01260168050e4c6ee0b9401b041054e2824c02d008ff10b511a)) (.fork 0 (unpack 4 0x232f7ebc171003c08268623049805a01461b3cd02e20078104bf65e09300b4023fc45d77ef02e20078104ae17c09300b4028b2787d05c400f020939b3c1260168047f885c450c56802e200781047a8f409300b4028909e9d05c400f0208b10c41260168047f88a18ad005c400f020a598c4129015c051213d3a0b8801e04143438025202b808ff10b711c) (unpack 4 0x22ecdd8816e00480825fb2f049805a0145fa5f202df0084104bf65e09300b4023fa4553f7f02dc00901049cd9e09300b4023fc44ce42982dc00901047a8f409300b402889136905b80120208b10c41260168047f885c))) (.fork 2 (.fork 2 (unpack 3 0x217d5c5416e00480814e03c04800600142b7fd002dc00901028909a09000c0023fc423291402dc00901026346209000c00284cfd3c05c400f0204c68c41200180047f485c) (unpack 4 0x21e1813016e00480816ab8504800600143fd9f582e20078102d570a09000c002883688b05ca00d8205aae141200180047f485a43803b682dc0090102c23ae09000c002867af0505b801202055e2fc1200180047f885c)) (.fork 0 (unpack 4 0x232f7ebc171003c081c2cb4048006001461b3cd02e2007810371ba009000c0023fc45d77ef02e200781035df0009000c0028b2787d05c400f0206947101200180047f885c450c56802e200781032301009000c0028909e9d05c400f0205f82741200180047f88a18ad005c400f0207994001230174051213d3a0b8801e040ea0bf024602e808ff10b711c) (unpack 3 0x22ecdd8816e0048081b8dd00480060014553f7f02dc00901034a38809000c0023fc44ce42982dc00901032301009000c002889136905b80120205f82741200180047f885c))))) (by decide +kernel)

private theorem block14 : Covered ⟨576,768,2688,3072,10752,12288⟩ :=
  checked (.fork 2 (.fork 2 (unpack 3 0x1f6086201680060080c36bd0480060013dbe95382d000c01013fb8409000c0023fc3ec10c402d000c01031252209300b4027b7d2a705a00180205a86041260168047f885b) (unpack 4 0x20a4672c16800600811ee6b048006001417a8c382d600a81023dcd609000c0023fa40c714a02d000c0102189f809000c0023fc404570a02d000c0101f3bca09000c0027f87c5c05a001802039e4a01200180047f885c)) (.fork 2 (unpack 4 0x21673c781680060081578bf04800600141ca9d502d000c01026346209000c0023fc42ce78f02d000c01041538a09300b40283953aa05a00180207a5e481260168047f885b43894e082d600a8102d570a09000c002860b06005ac01502055e2fc1200180047f8850392d05ac01502051213412001800507f886a0b5802a04098d188240030008ff10b911a) (.fork 2 (unpack 3 0x222a6aec16800600819180804800600143d2a3c82d000c0102fc13a09000c0023fc4454d5d82d000c01047a8f409300b40287a547905a00180208b10c41260168047f885b) (unpack 4 0x22acb8841680060081b8dd0048006001459920f02d600a810371ba009000c0028b72a1c05b20138206e37401200180047f485a44d71a602d000c01034a38809000c00289ae34c05a0018020939b3c1260168047f685c)))) (by decide +kernel)

private theorem block15 : Covered ⟨0,384,3072,6144,6144,9216⟩ :=
  checked (unpack 1 0x0) (by decide +kernel)

private theorem block16 : Covered ⟨384,768,3072,4608,6144,9216⟩ :=
  checked (.fork 1 (.fork 1 (.fork 2 (unpack 4 0x162f31bc574003007c8d31f045006c012b536758ae800600f8dafb408a00d8023fc293f4c30ae800600f860ed808a00d802527e98615d000c01f50dbb811a0198047f685c272e01a0ae800600f7ed41608a00d8024a4000015d000c01ef0000011401b0047f84e5c03415d000c01f4412bc11a01980494800002ba001803e700000234033008ff10b711c) (.fork 2 (unpack 3 0x1847cda0574003007d13e53045006c012f829480ae800600f9e215e08a00d8023fc2e760368ae800600f99df2608a00d8025ad3e0315d000c01f2b6c2811401b0047f885c) (unpack 4 0x1a5e5db0168006007da7167045006c0133b927502e75062cfb0241608a00d8023fc34bcbb602d000c00fd1dec208d00cc0267724ea05cea0c59f9b562c11a0198047f885b32aaec68ae800600fab7e1808a00d802633a20615d000c01f4de1d811401b0047f885c))) (.fork 2 (unpack 4 0x162f31bc574003007a81c930420078012b536758ae800600f4b3f8e08400f0023fc2a490650ae800600f46657c08400f002527e98615d000c01e83561c10801e0047f885c272e01a0ae800600f38959208400f0024a4000015d000c01e60000010801e0047f84e5c03415d000c01eb75ab810e01c80494800002ba001803d50000021c039008ff10b711c) (.fork 2 (unpack 3 0x1847cda0574003007b2ac280420078012f829480ae800600f5fe1da08400f0023fc2e760368ae800600f5a8a6a08400f0025ad3e0315d000c01eaaa44810801e0047f885c) (unpack 4 0x1a5e5db0168006007be32ec04200780133b927502e75062cf76749208400f0023fc34bcbb602d000c00f98644408700e40267724ea05cea0c59f26222010e01c8047f885b32aaec68ae800600f70a1ce08400f002633a20615d000c01ed5db5810801e0047f885c)))) (.fork 1 (.fork 2 (unpack 4 0x162f31bc57400300787d78f03f0084012b536758ae800600f09900607e0108023fc2a490650ae800600f03973c07e010802527e98615d000c01dfb89dc0fc0210047f885c272e01a0ae800600ef2947807e0108024a4000015d000c01dd000000fc0210047f84e5c03415d000c01e2b1a4410201f80494800002ba001803c30000020403f008ff10b711c) (.fork 2 (unpack 3 0x1847cda057400300794d36b03f0084012f829480ae800600f22f06207e0108023fc2e760368ae800600f1c5f7c07e0108025ad3e0315d000c01e2be8a80fc0210047f885c) (unpack 4 0x1a5e5db0168006007a2fa2603f00840133b927502e75062cf3ea99607e0108023fc34bcbb602d000c00f60ea4408100fc0267724ea05cea0c59eb4a26c10201f8047f885b32aaec68ae800600f3783a407e010802633a20615d000c01e6105500fc0210047f885c))) (.fork 2 (unpack 4 0x162f31bc5740030076809df03c0090012b536758ae800600ec8ab240780120023fc2a490650ae800600ec1703c078012002527e98615d000c01d74c6880f00240047f885c272e01a0ae800600eacd4380780120024a4000015d000c01d4000000f00240047f84e5c03415d000c01d9f58040f602280494800002ba001803b1000001ec045008ff10b711c) (.fork 2 (unpack 3 0x1847cda057400300777bccc03c0090012f829480ae800600ee75cf60780120023fc2e760368ae800600edf6cee0780120025ad3e0315d000c01daf53840f00240047f885c) (unpack 4 0x1a5e5db016800600788d22903c00900133b927502e75062cf08d8300780120023fc34bcbb602d000c00f2b86b607b01140267724ea05cea0c59e4700b40f60228047f885b32aaec68ae800600f00377e078012002633a20615d000c01def85100f00240047f885c))))) (by decide +kernel)

private theorem block17 : Covered ⟨384,768,4608,6144,6144,9216⟩ :=
  checked (.fork 1 (.fork 1 (.fork 2 (unpack 4 0x162f31bc57400300748b99f039009c012b536758ae800600e889b840720138023fc2a490650ae800600e7ff96a072013802527e98615d000c01cef1a980e40270047f885c272e01a0ae800600e67587e0720138024a4000015d000c01cb000000e40270047f84e5c03415d000c01d141b180ea02580494800002ba0018039f000001d404b008ff10b711c) (.fork 2 (unpack 3 0x1847cda05740030075b7149039009c012f829480ae800600ead38400720138023fc2e760368ae800600ea3c1fe0720138025ad3e0315d000c01d3500640e40270047f885c) (unpack 4 0x1a5e5db01680060076fc635039009c0133b927502e75062ced515e20720138023fc34bcbb602d000c00ef84ff2075012c0267724ea05cea0c59ddd67940ea0258047f885b32aaec68ae800600ecad1ca072013802633a20615d000c01d81811c0e40270047f885c))) (.fork 2 (unpack 4 0x162f31bc57400300729ed3a03600a8012b536758ae800600e496c5a06c0150023fc2a490650ae800600e3f3c4406c015002527e98615d000c01c6a956c0d802a0047f885c272e01a0ae800600e22254006c0150024a4000015d000c01c2000000d802a0047f84e5c03415d000c01c896b1c0de02880494800002ba0018038d000001bc051008ff10b711c) (.fork 2 (unpack 3 0x1847cda05740030073ffa2d03600a8012f829480ae800600e74938806c0150023fc2e760368ae800600e696e9406c0150025ad3e0315d000c01cbd0c140d802a0047f885c) (unpack 4 0x1a5e5db016800600757e1a303600a80133b927502e75062cea3788206c0150023fc34bcbb602d000c00ec75c9206f01440267724ea05cea0c59d7802680de0288047f885b32aaec68ae800600e97676406c015002633a20615d000c01d1720f80d802a0047f885c)))) (.fork 1 (.fork 2 (unpack 4 0x162f31bc5740030070bab7303300b4012b536758ae800600e0b297c0660168023fc2a490650ae800600dff42da066016802527e98615d000c01be747700cc02d0047f885c283645e0ae800600de84cc60660168024e5c03415d000c01bba7d700cc02d0047f84a4000015d000c01b9000000cc02d00494800002ba0018037b000001a4057008fed0b911c) (.fork 2 (unpack 3 0x1847cda057400300725610803300b4012f829480ae800600e3d80b20660168023fc2e760368ae800600e30833c0660168025ad3e0315d000c01c4794c80cc02d0047f885c) (unpack 4 0x1a5e5db0168006007412fda03300b40133b927502e75062ce7416260660168023fc34bcbb602d000c00e98c35e069015c0267724ea05cea0c59d16fd200d202b8047f885b32aaec68ae800600e660d86066016802633a20615d000c01cb08d280cc02d0047f885c))) (.fork 2 (unpack 4 0x162f31bc574003006edfb6183000c0012b536758ae800600dcddf670600180023fc2a490650ae800600dc017db060018002527e98615d000c01b6542220c00300047f885c283645e0ae800600da57bf50600180024e5c03415d000c01b3152f20c00300047f84a4000095d000c01b46b7568c2faffe494800002ba001803690000018c05d008fed0b911c) (.fork 2 (unpack 3 0x1847cda05740030070bafac83000c0012f829480ae800600e08123f0600180023fc2e760368ae800600df911230600180025ad3e0315d000c01bd4b9fe0c00300047f885c) (unpack 4 0x1a63c072972a83587364d9093180ba0133b929a4ae800600e5d42092630174023fc34bcbb642d000c00e6c9b2006301740267724ea05cea0c59cba84100c602e8047f885b32aaec68ae800600e36d9b1060018002633a20615d000c01c4deefa0c00300047f885c))))) (by decide +kernel)

private theorem block18 : Covered ⟨0,384,3072,6144,9216,12288⟩ :=
  checked (unpack 1 0x0) (by decide +kernel)

private theorem block19 : Covered ⟨384,768,3072,3456,9216,10752⟩ :=
  checked (.fork 2 (.fork 2 (unpack 3 0x1b5cc228168006007df550d045006c0135bad3b02d000c00fb9ba2c08a00d8023fc36b984502d000c00fda87fa08d00cc026b75a7605a001801fac50d011a0198047f885b) (unpack 4 0x1c5c473c168006007e469a1045006c01396136402dc00900fcb6cc008a00d80271ba57e05b801201f91a68411401b0047f885a383899302d000c00fc63fd608a00d8026f718a405a001801f8764fc11401b0047f885c)) (.fork 2 (unpack 4 0x1d9d16f8168006007eb0799045006c013ab99f002d000c00fd35d8a08a00d8023fc3b3a2df02d000c00fef434408d00cc0275733e005a001801fd9bfdc11a0198047f885b39b8d9502d000c00fce0c4e08a00d80274d325d05b801201fa163cc11401b004e7956320b7002403f383138228036008ff10b4cbc) (.fork 0 (unpack 4 0x1ec25ee416e004807f088e9045006c013d0002702dc00900fde483008a00d8023fc3c7b5b402dc00900fdb848808a00d80277ed91805b801201fb18dbc11401b0047f885c3d84bdc82dc00900ff9064608d00cc027a0004e05b801201fed1afc11a0198047f878f6b6805b801201fe8341c11a019804efdb2300b7002403fc6afe8234033008ff10b911b) (unpack 3 0x1e5e4148168006007ef2418045006c013cddce102d600a80fde483008a00d8023fa3bbad9582d000c00fd8c6de08a00d8023fc)))) (by decide +kernel)

private theorem block20 : Covered ⟨384,768,3072,3456,10752,12288⟩ :=
  checked (.fork 0 (.fork 2 (.fork 2 (unpack 4 0x1fcc358016e004807f639ec045006c013f1363e02dc00900fe9927008a00d8023fc3e8e6f002dc00900fe6b6f408a00d8027c1319a05b801201fc7c2d411401b0047f885c3f986b002dc009010031eb608d00cc027e26c7c05b801202001214011a0198047f87d1cde005b801201ffc0fb411a019804f8263340b7002403fee1198234033008ff10b911b) (.fork 0 (unpack 4 0x20f063bc171003c07fc1a3c045006c014159b2a02e200780ff53b7c08a00d8023fc40d2aba82e200780ff2486008a00d802809765e05c400f01fdeb65011401b0047f885c41e0c7782e20078100d8bf008d00cc0282b365405c400f02015d17011a0198047f881a557505c400f02010958811a019805012ecbc0b8801e04016c860234033008ff10b911b) (unpack 4 0x20d69aa416e004807fc1a3c045006c0141c6e1602df00840ff8347808a00d8023fa4127e9802dc00900ff53b7c08a00d8023fc40a2ae402dc00900ff2486008a00d802803b07e05b801201fdeb65011401b0047f885c))) (.fork 1 (.fork 2 (.fork 2 (unpack 3 0x217d5c5416e0048080a1d7e04680660142b7fd002dc00901012e22808d00cc023fc423291402dc00901010346c08d00cc0284cfd3c05c400f0202068d811a0198047f485c) (unpack 4 0x21e1813016e0048080c26a904680660143fd9f582e2007810184d5208d00cc02883688b05ca00d820309aa411a0198047f485a43803b682dc00901016f09208d00cc02867af0505b80120202b2a4011a0198047f885c)) (.fork 0 (unpack 4 0x232f7ebc171003c08126552046806601461b3cd02e200781023623208d00cc023fc45d77ef02e200781021fb0c08d00cc028b2787d05c400f020412a6011a0198047f885c450c56802e20078101dcd5e08d00cc028909e9d05c400f02036157c11a0198047f88a18ad005c400f0204fb75c11d018c051213d3a0b8801e040950e9023a031808ff10b711c) (unpack 3 0x22ecdd8816e00480811b1190468066014553f7f02dc00901020953008d00cc023fc44ce42982dc0090101dcd5e08d00cc02889136905b801202036157c11a0198047f885c))) (.fork 2 (.fork 2 (unpack 3 0x217d5c5416e004807ffde44045006c0142b7fd002dc00900ffe380008a00d8023fc423291402dc00900ffb334e08a00d80284cfd3c05c400f01ff6669c11401b0047f485c) (unpack 4 0x21e1813016e004808022970045006c0143fd9f582e20078100452e008a00d802883688b05ca00d82008a5c011401b0047f485a43803b682dc00901002c9fa08a00d802867af0505b801202002850c11401b0047f885c)) (.fork 0 (unpack 4 0x232f7ebc171003c08093215045006c01461b3cd02e200781010ce4008a00d8023fc45d77ef02e20078100f39c608a00d8028b2787d05c400f0201b4d7811401b0047f885c450c56802e20078100a84fe08a00d8028909e9d05c400f0200ed21411401b0047f88a18ad005c400f020280b4411701a4051213d3a0b8801e040445c2822e034808ff10b711c) (unpack 3 0x22ecdd8816e004808086720045006c014553f7f02dc0090100da6bc08a00d8023fc44ce42982dc0090100a84fe08a00d802889136905b80120200ed21411401b0047f885c))))) (.fork 2 (unpack 4 0x20a4672c168006007fc1a3c045006c0140c714a02d000c00ff53b7c08a00d8023fc404570a02d000c00ff2486008a00d8027f87c5c05a001801fdeb65011401b0047f885c3ec10c402d000c00fe9927008a00d8027b7d2a705a001801fc7c2d411401b0047f87d8218805a001802001214011a019804f6fa54e0b4003003fee1198234033008ff10b711c) (.fork 2 (unpack 4 0x21673c7816800600800a143045006c0142ce78f02d000c01015952008d00cc023fb43894e082d600a8100452e008a00d802860b06005ac01502002850c11401b0047f885a424c81002d000c00ffe380008a00d802850392d05ac01501ffc700011401b0047f483953aa05a001801ff6669c11401b0047f8cbc) (.fork 2 (unpack 3 0x222a6aec16800600805427f045006c0143d2a3c82d000c01007690a08a00d8023fc449116e02d600a8100a84fe08a00d802881a54405ac0150200ed21411401b0047f885a) (unpack 4 0x22acb884168006008086720045006c01459920f02d600a81010ce4008a00d8028b72a1c05b2013820219c8011401b0047f485a44d71a602d000c0100da6bc08a00d80289ae34c05a0018020412a6011a0198047f685c))))) (by decide +kernel)

private theorem block21 : Covered ⟨384,768,3456,3840,9216,10752⟩ :=
  checked (.fork 2 (.fork 2 (unpack 3 0x1b5cc228168006007c451ab04200780135bad3b02d000c00f82757a08400f0023fc36b984502d000c00fa35ce608700e4026b75a7605a001801f3ba5d410e01c8047f885b) (unpack 4 0x1c5c473c168006007caac96042007801396136402dc00900f98994e08400f00271ba57e05b801201f2ab25810801e0047f885a383899302d000c00f92207e08400f0026f718a405a001801f1dde9010801e0047f885c)) (.fork 2 (unpack 5 0x1d5ccf80168006007d1431a04200780139b8d9502d000c00f9be0dc08400f0023fc3b724b802dc00900fa5e3f208400f002771f66c05c400f01f4bc7e410801e0047f475dbc8105b801201f450c6810801e0047f874d325d05b801201f3e5fac10801e004e7956320b7002403e6f837021003c008ff10b957a) (.fork 1 (unpack 4 0x1e5e4148168006007e3681f0438072013d84bdc82dc00900fc9eff408700e4027a0004e05b801201f8da07c10e01c8047f885a3c3ba0702d000c00fc3b72808700e4027775b2b05a001801f81497010e01c8047f885c) (unpack 4 0x1e5e4148168006007d814a00420078013d84bdc82dc00900fb3a44e08400f0027a0004e05b801201f60528010801e0047f885a3c3ba0702d000c00facb57c08400f0027775b2b05a001801f52921810801e0047f885c)))) (by decide +kernel)

private theorem block22 : Covered ⟨384,768,3456,3840,10752,12288⟩ :=
  checked (.fork 0 (.fork 2 (.fork 2 (unpack 4 0x1fcc358016e004807e0ec980420078013f1363e02dc00900fbe411e08400f0023fc3e8e6f002dc00900fbab04208400f0027c1319a05b801201f6e4d5010801e0047f885c3f986b002dc00900fd6b0c008700e4027e26c7c05b801201fa6ed6010e01c8047f87d1cde005b801201fa0866010e01c804f8263340b7002403f34591821c039008ff10b911b) (.fork 0 (unpack 4 0x20f063bc171003c07e840af0420078014159b2a02e200780fcccc9408400f0023fc40d2aba82e200780fc91ef208400f002809765e05c400f01f8af0f410801e0047f885c41e0c7782e200780fe3da5608700e40282b365405c400f01fc10c5810e01c8047f881a557505c400f01fba710410e01c805012ecbc0b8801e03f67c57021c039008ff10b911b) (unpack 3 0x20d69aa416e004807e840af0420078014127e9802dc00900fcccc9408400f0023fc40a2ae402dc00900fc91ef208400f002803b07e05b801201f8af0f410801e0047f885c))) (.fork 1 (.fork 2 (.fork 2 (unpack 3 0x217d5c5416e004807f6248a04380720142b7fd002dc00900fea961a08700e4023fc423291402dc00900fe734fc08700e40284cfd3c05c400f01fce69f810e01c8047f485c) (unpack 4 0x21e1813016e004807f8b5d804380720143fd9f582e200780ff16bb008700e402883688b05ca00d81fe2d76010e01c8047f485a43803b682dc00900fefb3e008700e402867af0505b801201fdbfb5810e01c8047f885c)) (.fork 0 (unpack 4 0x232f7ebc171003c080094fa043807201461b3cd02e200780fff63c608700e4023fc45d77ef02e200780ffd9f2e08700e4028b2787d05c400f01ff7b85c10e01c8047f885c450c56802e200780ff85af408700e4028909e9d05c400f01fe9c03c10e01c8047f88a576d905ca00d81ff0b5e810e01c805128de080b9401b03fd3807821c039008ff10b511c) (unpack 3 0x22ecdd8816e004807ffb1e30438072014553f7f02dc00900ffbdc2e08700e4023fc44ce42982dc00900ff85af408700e402889136905b801201fe9c03c10e01c8047f885c))) (.fork 2 (unpack 4 0x2202e68016e004807f0c36904200780143c302602dc00900fdf9b9608400f0023fc43803b682dc00900fddb21c08400f002867af0505b801201fb794d010801e0047f885c42b7fd002dc00900fd8004c08400f002846522805b801201fa87a9010801e0047f885de33105c400f01fb0009810801e005099fa780b8801e03f50f52021003c008ff10b511c) (.fork 0 (unpack 4 0x232f7ebc171003c07f88fe9042007801461b3cd02e200780fef269408400f0023fc45d77ef02e200780fed2f1408400f0028b2787d05c400f01fd672a810801e0047f885c450c56802e200780fe7531008400f0028909e9d05c400f01fc6e7a010801e0047f88a576d905ca00d81fcea62010801e005128de080b9401b03f8dcf4021003c008ff10b511c) (unpack 3 0x22ecdd8816e004807f7934a0420078014553f7f02dc00900feb395408400f0023fc44ce42982dc00900fe7531008400f002889136905b801201fc6e7a010801e0047f885c))))) (.fork 2 (unpack 4 0x20a4672c168006007e840af04200780140c714a02d000c00fcccc9408400f0023fc404570a02d000c00fc91ef208400f0027f87c5c05a001801f8af0f410801e0047f885c3ec10c402d000c00fbe411e08400f0027b7d2a705a001801f6e4d5010801e0047f87d8218805a001801fa6ed6010e01c804f6fa54e0b4003003f34591821c039008ff10b711c) (.fork 2 (unpack 4 0x21673c78168006007ede53404200780142ce78f02d000c00fedfdac08700e4023fb43894e082d600a80fdf9b9608400f002860b06005ac01501fb794d010801e0047f885a424c81002d000c00fd8004c08400f00283953aa05a001801fa87a9010801e0047f885c) (unpack 4 0x22cd5184168006007f88fe9042007801455971082d000c00fef269408400f0023fc44d71a602d000c00feb395408400f0028a2a27f05ac01501fd672a810801e0047f485c4454d5d82d000c00fe7531008400f00287a547905a001801fc6e7a010801e0047f889222dc05ac01501fcea62010801e0051034a880b5802a03f8dcf4021003c008ff10b511c)))) (by decide +kernel)

private theorem block23 : Covered ⟨384,768,3840,4224,9216,10752⟩ :=
  checked (.fork 2 (.fork 2 (unpack 3 0x1b5cc228168006007aa7b9703f00840135bad3b02d000c00f4d639007e0108023fc36b984502d000c00f6e806e08100fc026b75a7605a001801ecf497410201f8047f885b) (unpack 4 0x1c5c473c168006007b2454e03f008401396136402dc00900f6885dc07e01080271ba57e05b801201ec915380fc0210047f885a383899302d000c00f60984c07e0108026f718a405a001801eb95ddc0fc0210047f885c)) (.fork 2 (unpack 5 0x1d5ccf80168006007ba567203f00840139b8d9502d000c00f6c8a0207e0108023fc3b724b802dc00900f78cb9407e010802771f66c05c400f01ef197280fc0210047f475dbc8105b801201ee959c80fc0210047f874d325d05b801201ee12e0c0fc021004e7956320b7002403db228081f8042008ff10b957a) (.fork 1 (unpack 4 0x1e5e4148168006007cd2b61040807e013d84bdc82dc00900f9e327a08100fc027a0004e05b801201f34ad8410201f8047f885a3c3ba0702d000c00f96830a08100fc027775b2b05a001801f256eb010201f8047f885c) (unpack 4 0x1e5e4148168006007c2ae2403f0084013d84bdc82dc00900f899df807e0108027a0004e05b801201f0ab8900fc0210047f885a3c3ba0702d000c00f81234e07e0108027775b2b05a001801ef9e6200fc0210047f885c)))) (by decide +kernel)

private theorem block24 : Covered ⟨384,768,3840,4224,10752,12288⟩ :=
  checked (.fork 0 (.fork 2 (.fork 2 (unpack 4 0x1fcc358016e004807cd7da003f0084013f1363e02dc00900f96970207e0108023fc3e8e6f002dc00900f923b5c07e0108027c1319a05b801201f1bd0ac0fc0210047f885c3f986b002dc00900fadf0d408100fc027e26c7c05b801201f53eab810201f8047f87d1cde005b801201f4c039810201f804f8263340b7002403e8858a820403f008ff10b911b) (.fork 0 (unpack 4 0x20f063bc171003c07d670ce03f0084014159b2a02e200780fa85b4407e0108023fc40d2aba82e200780fa3dd6807e010802809765e05c400f01f3ed01c0fc0210047f885c41e0c7782e200780fbe2d4408100fc0282b365405c400f01f7424d810201f8047f881a557505c400f01f6bfec410201f805012ecbc0b8801e03ec7d0b820403f008ff10b911b) (unpack 3 0x20d69aa416e004807d670ce03f0084014127e9802dc00900fa85b4407e0108023fc40a2ae402dc00900fa3dd6807e010802803b07e05b801201f3ed01c0fc0210047f885c))) (.fork 0 (.fork 2 (unpack 4 0x2220a44c171003c07e0d32e03f00840143fd9f582e200780fbf4f3c07e0108023fc43b9f9302e200780fbcfa3207e01080286ecac405c400f01f754e800fc0210047f885c42ef19882e200780fb607a207e01080284cfd3c05c400f01f62e0d00fc0210047f885de33105c400f01f8cf49410201f805099fa780b8801e03f093f9820403f008ff10b711c) (.fork 0 (unpack 4 0x234040b4172803607ea54f903f008401463c53c02e5006c0fd2424607e0108023fc45f828a02e5006c0fcfdcaa07e0108028b6800205ca00d81f9af2380fc0210047f885c452bb6c82e5006c0fc8b83207e0108028946f0405ca00d81f87ff200fc0210047f88a576d905ca00d81faee1fc10201f805128de080b9401b03f4c9f3020403f008ff10b711c) (unpack 4 0x230d9e68171003c07e9212303f0084014593c3e82e200780fcd791c07e0108023fc450c56802e200780fc8b83207e0108028909e9d05c400f01f87ff200fc0210047f885c461b3cd02e200780fe01a4808100fc028b2787d05c400f01fb783a810201f8047f88a18ad005c400f01faee1fc10201f8051213d3a0b8801e03f4c9f3020403f008ff10b911b))) (.fork 2 (unpack 4 0x21e1813016e004807dfa79e03f008401433d78282dc00900fbaa74007e0108023fc43e033e82df00840fbf4f3c07e01080286b394605be01081f754e800fc0210047f885a42b7fd002dc00900fb607a207e010802846522805b801201f62e0d00fc0210047f885c) (unpack 4 0x22ecdd8816e004807e9212303f0084014553f7f02dc00900fcd791c07e0108023fc44ce42982dc00900fc8b83207e010802889136905b801201f87ff200fc0210047f885c45d9bb102dc00900fe01a4808100fc028aa7efe05b801201fb783a810201f8047f8899c85305b801201faee1fc10201f80511226d20b7002403f4c9f3020403f008ff10b911b)))) (.fork 2 (unpack 4 0x20a4672c168006007d670ce03f00840140c714a02d000c00fa85b4407e0108023fc404570a02d000c00fa3dd6807e0108027f87c5c05a001801f3ed01c0fc0210047f885c3ec10c402d000c00f96970207e0108027b7d2a705a001801f1bd0ac0fc0210047f87d8218805a001801f53eab810201f804f6fa54e0b4003003e8858a820403f008ff10b711c) (.fork 2 (unpack 4 0x21673c78168006007dd53a003f00840142ce78f02d000c00fcaac6c08100fc023fb43894e082d600a80fbf4f3c07e010802860b06005ac01501f754e800fc0210047f885a424c81002d000c00fb607a207e01080283953aa05a001801f62e0d00fc0210047f885c) (unpack 4 0x22acb884168006007e9212303f00840144d71a602d000c00fcd791c07e0108023fc4454d5d82d000c00fc8b83207e01080287a547905a001801f87ff200fc0210047f885c459920f02d600a80fd2424607e0108028a2a27f05ac01501f9af2380fc0210047f889222dc05ac01501f9170640fc0210051034a880b5802a03f0ffe401f8042008ff10b911a)))) (by decide +kernel)

private theorem block25 : Covered ⟨384,768,4224,4608,9216,10752⟩ :=
  checked (.fork 2 (unpack 4 0x1c9c52101680060079da63b03c00900138b88e782d000c00f3681460780120023fc383899302d000c00f31c0900780120026f718a405a001801e5a14c00f00240047f885c36b984502d000c00f23bdb80780120026b75a7605a001801e3537300f00240047f86d7308a05a001801e7815300f6022804d6eb4ec0b4003003cced3801ec045008ff10b711c) (.fork 2 (unpack 4 0x1d5ccf80168006007a4f64503c00900139b8d9502d000c00f4022180780120023fc3b724b802dc00900f4ee14407801200275dbc8105b801201e93d9140f00240047f874d325d05b801201e8a04440f0024004e7956320b7002403d0088601e0048008ff10b911a) (.fork 1 (unpack 4 0x1e5e4148168006007b89ea003d808a013d84bdc82dc00900f75ea4007b0114027a0004e05b801201ee27a800f60228047f885a3c3ba0702d000c00f6c99b007b0114027775b2b05a001801ecfff300f60228047f885c) (unpack 4 0x1e5e4148168006007aefe8503c0090013d84bdc82dc00900f631aae0780120027a0004e05b801201ebbfa140f00240047f885a3c3ba0702d000c00f58e98e0780120027775b2b05a001801ea7c0940f00240047f885c)))) (by decide +kernel)

private theorem block26 : Covered ⟨384,768,4224,4608,10752,12288⟩ :=
  checked (.fork 0 (.fork 2 (.fork 2 (unpack 4 0x1fcc358016e004807bbfb1703c0090013f1363e02dc00900f72b0400780120023fc3e8e6f002dc00900f6d74540780120027c1319a05b801201ed084ec0f00240047f885c3f986b002dc00900f88fbe807b0114027e26c7c05b801201f0853040f60228047f87d1cde005b801201efec0d40f6022804f8263340b7002403dea82981ec045008ff10b911b) (.fork 2 (unpack 4 0x2051572016e004807c14ff503c00900140d2aba82e200780f829fea07801200281a557505c400f01f2578f40f60228047f685a406016f02dc00900f7ff1c2078012002803b07e05b801201efa8c280f00240047f885c) (unpack 4 0x20d69aa416e004807c6b89b03c0090014127e9802dc00900f8803a20780120023fc41e0c7782e200780f8d713607801200282b365405c400f01f1007440f00240047f883c18ef05c400f01f3943a80f60228050566ca80b8801e03e5eaa481ec045008ff10b711a))) (.fork 0 (.fork 2 (unpack 4 0x2220a44c171003c07d32b8e03c00900143fd9f582e200780fa389340780120023fc43b9f9302e200780fa0bdb607801200286ecac405c400f01f3be9440f00240047f885c42ef19882e200780f9869c007801200284cfd3c05c400f01f25d1300f00240047f885de33105c400f01f4d576c0f6022805099fa780b8801e03e8688e81ec045008ff10b711c) (.fork 2 (unpack 3 0x22a805e0171003c07d8d36203c009001450c56802e200780faecf420780120023fc44c8a4382e200780fabfa240780120028909e9d05c400f01f524edc0f00240047f885c) (unpack 4 0x230d9e68171003c07dd1dcb03c0090014593c3e82e200780fb480a80780120023fc461b3cd02e200780fc5a1bc07b0114028b2787d05c400f01f80c4c80f60228047f885b468081682e5006c0fbd1c9c0780120028c78a7805ca00d81f74772c0f00240047f88bf051405ca00d81f6eb9dc0f002400516d00040b9401b03ed202a01e0048008ff10b911a))) (.fork 2 (unpack 4 0x21e1813016e004807d1c49a03c00900143e033e82df00840fa389340780120023fa433d78282dc00900f9df4a20780120023fc42b7fd002dc00900f9869c0078012002846522805b801201f25d1300f00240047f885c) (unpack 4 0x22ecdd8816e004807dd1dcb03c0090014553f7f02dc00900fb480a80780120023fc44ce42982dc00900faecf42078012002889136905b801201f524edc0f00240047f885c45d9bb102dc00900fc5a1bc07b0114028aa7efe05b801201f80c4c80f60228047f8899c85305b801201f7657e00f602280511226d20b7002403ed7f9a01ec045008ff10b911b)))) (.fork 2 (unpack 4 0x20a4672c168006007c6b89b03c00900140c714a02d000c00f8803a20780120023fc404570a02d000c00f829fea0780120027f87c5c05a001801efa8c280f00240047f885c3ec10c402d000c00f72b0400780120027b7d2a705a001801ed084ec0f00240047f87d8218805a001801f0853040f6022804f6fa54e0b4003003dea82981ec045008ff10b711c) (.fork 2 (unpack 4 0x21a84258168006007d1c49a03c00900143894e082d600a80fa389340780120023fa42ce78f02d000c00f9df4a20780120023fc424c81002d000c00f9869c007801200283953aa05a001801f25d1300f00240047f885c) (unpack 4 0x22acb884168006007dd1dcb03c00900144d71a602d000c00fb480a80780120023fc4454d5d82d000c00faecf4207801200287a547905a001801f524edc0f00240047f885c459920f02d600a80fba3b960780120028a2a27f05ac01501f6901500f00240047f889222dc05ac01501f5d9e840f00240051034a880b5802a03ea49db81e0048008ff10b911a)))) (by decide +kernel)

private theorem block27 : Covered ⟨384,768,4608,5376,9216,10752⟩ :=
  checked (.fork 2 (.fork 1 (unpack 4 0x1c9c5210168006007888365039009c0138b88e782d000c00f0b56940720138023fc383899302d000c00f05b2740720138026f718a405a001801e0034f00e40270047f885c36b984502d000c00ef50f200720138026b75a7605a001801dd469ec0e40270047f86d7308a05a001801e18271c0ea025804d6eb4ec0b4003003c086a981d404b008ff10b711c) (unpack 4 0x1c9c521016800600774e6f903600a80138b88e782d000c00ee3238206c0150023fc383899302d000c00edc86c406c0150026f718a405a001801dabef9c0d802a0047f885c373913302d000c00ecf76b006c0150026d7308a05a001801d9206f80d802a0047f86b75a7605a001801d788e3c0d802a004d6eb4ec0b4003003b4bb5e81bc051008fed0b911c)) (.fork 2 (.fork 0 (unpack 4 0x1db925c016e004807827fa403600a8013aede4082dc00900efe1ec006c0150023fc3a6992e82dc00900ef74ba406c01500273cab1905b801201de10c080d802a0047f885c3b724b802dc00900f283f6407201380275dbc8105b801201e44bec40e40270047f874d325d05b801201e39167c0e4027004e7956320b7002403c5b0c181c804e008ff10b911b) (unpack 3 0x1d5ccf801680060077f0f6003600a80139b8d9502d000c00ef0860406c0150023fc3ab99f002d000c00f225f620720138027371b2a05a001801e2d860c0e40270047f885b)) (.fork 2 (unpack 4 0x1e3e07141680060078b356a03600a8013c3ba0702d000c00f12e84c06c0150023fc3c3ba0702d000c00f3422ce072013802787740e05a001801e8c2c640ea0258047f685b3bbad9582d000c00f0bed2806c01500277ed91805b801201e17da500d802a004efdb2300b7002403cb8ace01c804e008fed0b4cbc) (.fork 0 (unpack 4 0x1ec25ee416e00480790830e03600a8013d0002702dc00900f19f0a406c0150023fc3d0002702dc00900f3a261a0720138027a0004e05b801201e973dd80ea0258047f685b3da9b9a02e200780f21061c06c0150027a463c505c400f01e33e1480d802a0047f87b5373405c400f01e806a1c0e4027004f48c78a0b8801e03ce898681c804e008ff10b711a) (unpack 2 0x1e9ebf8416800600790830e03600a8013cbc82902d000c00f19f0a406c0150023fc))))) (by decide +kernel)

private theorem block28 : Covered ⟨384,576,4608,5376,10752,12288⟩ :=
  checked (.fork 1 (.fork 2 (.fork 2 (unpack 4 0x1fcc358016e004807ac7229039009c013f1363e02dc00900f52a74c0720138023fc3e8e6f002dc00900f4c75b40720138027c1319a05b801201e8c9f380e40270047f885c3f986b002dc00900f67ed48075012c027e26c7c05b801201ec45cf00ea0258047f87d1cde005b801201eb8f4c00ea025804f8263340b7002403d5b44381d404b008ff10b911b) (.fork 2 (unpack 3 0x2072a4e416e004807b45749039009c0140a2ae402dc00900f6580780720138023fc406016f02dc00900f625530072013802803b07e05b801201ebe59740e40270047f885c) (unpack 4 0x20d69aa416e004807b924db039009c0141e0c7782e200780f7249b607201380283c18ef05c400f01efea5b40ea0258047f685a416a8d582dc00900f6f1332072013802824fd3005b801201ed7bef40e40270047f885c))) (.fork 0 (.fork 2 (unpack 4 0x2220a44c171003c07c7d890039009c0143fd9f582e200780f8c61bc0720138023fc43b9f9302e200780f89151607201380286ecac405c400f01f0b96580e40270047f885c42ef19882e200780f7f3f9c07201380284cfd3c05c400f01ef17e340e40270047f885de33105c400f01f1689880ea025805099fa780b8801e03e151a601d404b008ff10b711c) (unpack 4 0x232f7ebc171003c07d546fa039009c01461b3cd02e200780fa728ea0720138023fc45d77ef02e200780fa3c68e0720138028b2787d05c400f01f40cdc80e40270047f885c45500bc02e200780f9d09ea0720138028a18ad005c400f01f335f4c0e40270047f8899148705c400f01f2cb02c0e40270051213d3a0b8801e03e4c0d001c804e008ff10b911c)) (.fork 2 (unpack 3 0x21e1813016e004807c630de039009c01433d78282dc00900f85cb2c0720138023fc42b7fd002dc00900f7f3f9c072013802846522805b801201ef17e340e40270047f885c) (unpack 4 0x22ecdd8816e004807d39475039009c014553f7f02dc00900fa066e40720138023fc44ce42982dc00900f99afa6072013802889136905b801201f2606800e40270047f885c45fa5f202df00840fa728ea0720138028ae782305be01081f40cdc80e40270047f889da5f605be01081f335f4c0e4027005119aacc0b7c02103e4c0d001c804e008ff10b911a)))) (.fork 2 (.fork 2 (unpack 4 0x1fcc358016e0048079eeeeb03600a8013f1363e02dc00900f36949206c0150023fc3e8e6f002dc00900f2f582606c0150027c1319a05b801201e5051480d802a0047f885c3f986b002dc00900f4ade3e06f0144027e26c7c05b801201e883b700de0288047f87d1cde005b801201e7ad2ac0de028804f8263340b7002403cdb04a81bc051008ff10b911b) (unpack 4 0x20f7f0a416e004807afa23e03600a80141ad35482dc00900f5b81d806c0150023fc416a8d582dc00900f57c25406c015002824fd3005b801201ea80be00d802a0047f885c40e549c82dc00900f504cb206c01500281455c805b801201e992d2c0d802a0047f880c02de05b801201e91c7480d802a00500760fc0b7002403d14cf701b0054008ff10b911c)) (.fork 0 (.fork 2 (unpack 4 0x2220a44c171003c07bee46c03600a80143fd9f582e200780f79ed9206c0150023fc43b9f9302e200780f76155606c01500286ecac405c400f01ee480540d802a0047f885c4332b6402e200780f6e6e0e06c01500285de33105c400f01ed53e100d802a0047f884cfd3c05c400f01ec614780d802a005099fa780b8801e03db553501bc051008fed0b911c) (unpack 4 0x232f7ebc171003c07ce87e403600a801461b3cd02e200780f991c6e06c0150023fc45d77ef02e200780f952c0e06c0150028b2787d05c400f01f227d580d802a0047f885c45500bc02e200780f8d544806c0150028a18ad005c400f01f12d9c80d802a0047f8899148705c400f01f0b11080d802a0051213d3a0b8801e03e069ca81b0054008ff10b911c)) (.fork 2 (unpack 3 0x21e1813016e004807bcf6c903600a801433d78282dc00900f72402a06c0150023fc42b7fd002dc00900f6a9f0806c015002846522805b801201ec614780d802a0047f885c) (unpack 4 0x22ecdd8816e004807cc8e3703600a8014553f7f02dc00900f913eac06c0150023fc45fa5f202df00840f991c6e06c0150028ae782305be01081f227d580d802a0047f885a44ce42982dc00900f896ce406c01500289da5f605be01081f12d9c80d802a0047f4889136905b801201f034e540d802a0047f8cbc))))) (by decide +kernel)

private theorem block29 : Covered ⟨576,768,4608,5376,10752,12288⟩ :=
  checked (.fork 2 (.fork 2 (unpack 4 0x1f6086201680060079b4a4903600a8013ec10c402d000c00f52a74c0720138023fb3f6cf6182d600a80f3dddd606c0150027dd385a05ac01501e6d29240d802a0047f885a3e3fc4802d000c00f2f582606c0150027b7d2a705a001801e5051480d802a0047f885c) (unpack 4 0x20638a50168006007aa02f803600a8013fc3e2e02d000c00f4533dc06c0150023fc40c714a02d000c00f6bdf7a0720138027f87c5c05a001801ebe59740e40270047f885b417a8c382d600a80f5b81d806c01500281ee12f05ac01501ea80be00d802a0047f880e733d05ac01501e992d2c0d802a004ffc0f7c0b5802a03d14cf701b0054008ff10b911a)) (.fork 2 (unpack 4 0x21a84258168006007bcf6c903600a80142ce78f02d000c00f72402a06c0150023fc424c81002d000c00f6a9f0806c01500283953aa05a001801ec614780d802a0047f885c435084b02d000c00f8c61bc072013802859cf1e05a001801f0b96580e40270047f8849902005a001801efe7f380e4027005072a7540b4003003de2fc681c804e008ff10b911b) (.fork 0 (unpack 4 0x22cc907816b005407cc8e3703600a801451513f82d600a80f913eac06c0150023fc449116e02d600a80f896ce406c015002881a54405ac01501f034e540d802a0047f885c459920f02d600a80fa728ea0720138028a2a27f05ac01501f40cdc80e40270047f889222dc05ac01501f335f4c0e40270051034a880b5802a03e4c0d001c804e008ff10b911b) (unpack 3 0x22acb884168006007cc8e3703600a80144d71a602d000c00f913eac06c0150023fc4454d5d82d000c00f896ce406c01500287a547905a001801f034e540d802a0047f885c)))) (by decide +kernel)

private theorem block30 : Covered ⟨384,768,5376,6144,9216,10752⟩ :=
  checked (.fork 2 (.fork 1 (unpack 4 0x1c9c521016800600762dd1d03300b40138b88e782d000c00ebe00520660168023fc383899302d000c00eb655b80660168026f718a405a001801d5d75000cc02d0047f885c373913302d000c00ea72ec60660168026d7308a05a001801d3f65400cc02d0047f86b75a7605a001801d21d2e40cc02d004d6eb4ec0b4003003a9913381a4057008fed0b911c) (unpack 4 0x1c9c521296800600752717083000c00138b88e7d2d000c00e9c04610600180023fc383899352d000c00e9336b70600180026f718a4a5a001801d14f4060c00300047f885c373913352d000c00e81ce5f0600180026d7308aa5a001801cf267da0c00300047f86ba1f52a5b721281cf86fd64c602e804d6eb4ed0b40030039f0dfa818c05d008fed0b911c)) (.fork 2 (.fork 2 (unpack 4 0x1d1c96981680060075b68f103000c0013a6992e82dc00900eb6d1e306001800274d325d05b801201daab71c0cc02d0047f685a39b8d9552d000c00eadd2150600180027371b2a05a001801d9b06a80cc02d0047f685c) (unpack 4 0x1d5ccf829680060076710da83180ba013ab99f002d000c00edd42ca0660168023fb3b724b802dc00900ec902cf06001800275dbc8105b801201d7fc4560c00300047f876e497005b801201dca71e80cc02d004ebb79020b7002403b750b2819805a008ff10b711a)) (.fork 0 (.fork 2 (unpack 3 0x1e3dada016e0048076dba5783000c0013bf6c8c02dc00900ed233af0600180023fc3c7b5b402dc00900ef551ac06601680277ed91805b801201dda7be40cc02d0047f885b) (unpack 4 0x1ec25ee416e00480777134a03000c0013d0002702dc00900ee4c5b00600180023fc3da9b9a02e200780eee26950600180027a463c505c400f01dc98b620c00300047f87b5373405c400f01e0b49f40cc02d004f48c78a0b8801e03bf5d03019805a008ff10b711a)) (unpack 3 0x1e9ebf8416800600777134a03000c0013cbc82902d000c00ee4c5b00600180023fc3bbad95d2d000c00edf42e50630174027775b2b05a001801dda7be40cc02d0047f685c)))) (by decide +kernel)

private theorem block31 : Covered ⟨384,576,5376,6144,10752,12288⟩ :=
  checked (.fork 2 (.fork 2 (.fork 0 (unpack 4 0x1fe26468171003c078a235983000c0013f3deda02e200780f0aa76b0600180023fc3eb721c82e200780f01178f0600180027c60cb505c400f01def2e7e0c00300047f885c3fc4c8d02e200780f26f85a0660168027e7bdb405c400f01e3d1c480cc02d0047f87d6e43905c400f01e2c643c0cc02d004f8c196a0b8801e03c37917019805a008ff10b911b) (unpack 4 0x1fcc358016e0048078c46ab830c0bd013f986b002dc00900f26f85a0660168023fb3f1363e02dc00900f0aa76a0600180023fc3e8e6f002dc00900f01178e0600180027c1319a05b801201def2e7c0c00300047f885c)) (.fork 1 (unpack 4 0x20f7f0a416e004807a6c1aa03300b40141ad35482dc00900f492d2c0660168023fc416a8d582dc00900f44da70066016802824fd3005b801201e8116500cc02d0047f885c40e549c82dc00900f3c3f5206601680281455c805b801201e6fede80cc02d0047f880c02de05b801201e67641c0cc02d00500760fc0b7002403cbdc2a019805a008ff10b911c) (unpack 4 0x20f7f0a416e004807a0279f83000c00141ad35482dc00900f3b5bc10600180023fc416a8d582dc00900f366bf9060018002824fd3005b801201e62ffda0c00300047f885c40e549c82dc00900f2c979f06001800281455c805b801201e4f66220c00300047f880c02de05b801201e45a4920c003000500760fc0b7002403c77d524180060008ff10b911c))) (.fork 1 (.fork 2 (.fork 2 (unpack 4 0x215bfe8016e004807ad4d2403300b4014332b6402e200780f5efe0e06601680285de33105c400f01eb534900cc02d0047f885a427545282dc00900f5639e6066016802846522805b801201ea3b9d40cc02d0047f885c) (unpack 4 0x21e1813016e004807b61ec903300b401433d78282dc00900f6365340660168023fc444148982e200780f70aec406601680287fb3eb05c400f01ed87b240cc02d0047f88773f2605c400f01ecf9f6c0cc02d0050dd95880b8801e03d8d94d019805a008ff10b911a)) (.fork 0 (unpack 4 0x232f7ebc171003c07ca57a203300b401461b3cd02e200780f9023c00660168023fc45d77ef02e200780f8b9b7a0660168028b2787d05c400f01f0e2cf40cc02d0047f885c45500bc02e200780f8294be0660168028a18ad005c400f01efc2c980cc02d0047f8899148705c400f01ef336480cc02d0051213d3a0b8801e03dd48d3019805a008ff10b911c) (unpack 4 0x22ecdd8816e004807c811e003300b4014553f7f02dc00900f87167a0660168023fc45fa5f202df00840f9023c00660168028ae782305be01081f0e2cf40cc02d0047f885a44ce42982dc00900f7e164c06601680289da5f605be01081efc2c980cc02d0047f4889136905b801201eea46980cc02d0047f8cbc))) (.fork 2 (.fork 2 (unpack 3 0x217d5c5416e004807aa210683000c00142b7fd002dc00900f4f3fd90600180023fc427545282dc00900f4a414f060018002846522805b801201e8a8cde0c00300047f885c) (unpack 4 0x21e1813016e004807b2910f830c0bd01433d78282dc00900f5b5cdb061817a023fc444148982e200780f686f2706001800287fb3eb05c400f01ec6bcea0c00300047f88773f2605c400f01ebca2be0c00300050dd95880b8801e03d651f94180060008ff10b911a)) (.fork 0 (unpack 4 0x232f7ebc171003c07c8ba5383000c001461b3cd02e200780f8c47a70600180023fc45d77ef02e200780f871e230600180028b2787d05c400f01f03f0460c00300047f885c45500bc02e200780f7cd5a50600180028a18ad005c400f01eef6d620c00300047f8899148705c400f01ee5368e0c00300051213d3a0b8801e03db60db4180060008ff10b911c) (unpack 4 0x22ecdd8816e004807c6903e83120bb814553f7f02dc00900f834bef0624177023fc45fa5f202df00840f8cc3b3061817a028ae782305be01081f058ce20c302f4047f885a44ce42982dc00900f78d705061817a02889136905b801201eddeb160c302f4047f885c))))) (by decide +kernel)

private theorem block32 : Covered ⟨576,768,5376,6144,10752,12288⟩ :=
  checked (.fork 2 (.fork 2 (unpack 3 0x1fa135f41680060078a235903000c0013ec10c402d000c00f0aa76a0600180023fc3e3fc4802d000c00f01178e0600180027b7d2a705a001801def2e7c0c00300047f885c) (unpack 4 0x20a4672c1680060079dade003000c001417a8c382d600a80f3b5bc00600180023fa40c714a02d000c00f317fec0600180023fc404570a02d000c00f27b3100600180027f87c5c05a001801e3bea900c00300047f885c)) (.fork 0 (unpack 4 0x22cc907816b005407c623d303000c001451513f82d600a80f81f8220600180023fc449116e02d600a80f77b6b0060018002881a54405ac01501edb06d80c00300047f885c43894e082d600a80f635e74060018002860b06005ac01501eb28fc80c00300047f8850392d05ac01501e9e7fb00c003000507f886a0b5802a03d1519b8180060008ff10b911c) (unpack 4 0x22acb884168006007c623d303000c00144d71a602d000c00f81f8220600180023fc4454d5d82d000c00f77b6b006001800287a547905a001801edb06d80c00300047f885c435084b02d000c00f635e74060018002859cf1e05a001801eb28fc80c00300047f8849902005a001801e9e7fb00c0030005072a7540b4003003d1519b8180060008ff10b911c))) (by decide +kernel)

private theorem block33 : Covered ⟨768,1536,0,768,6144,12288⟩ :=
  checked (unpack 1 0x0) (by decide +kernel)

private theorem block34 : Covered ⟨768,1536,768,1536,6144,9216⟩ :=
  checked (.fork 2 (unpack 3 0x15f7a39456800600871f7c50540030012a04f440ad000c010e28c9a0a80060023fc26400000ad000c010e000000a80060024c8000015a001802250000015c0090047f685c) (unpack 4 0x19dfa214568006008751cd905400300131c65f68ad000c010e88aa20a80060023fc33bf4428ad000c0112da9180ae004802638cbed15a00180225974b815c0090047f885b2fd079f8ad000c010e6ee920a80060025fa0f3f15a001802257ac6015c0090047f65bbbec615a0018021cacb1015000c0047f8cbc)) (by decide +kernel)

private theorem block35 : Covered ⟨768,1536,768,1536,9216,12288⟩ :=
  checked (.fork 1 (.fork 0 (unpack 1 0x0) (.fork 2 (unpack 4 0x1d77f45015000c00898e6c30570024013aefe8a02a001801152c12a0b1003c023fb392af6882a001801130b49c0ae0048023fc376976382a00180112fa63a0ae0048026b54caf055562aaa25d44c415c0090047f885c) (.fork 1 (unpack 7 0x2184b72015000c008ab4133058801e01422093982a00180115610560b1003c023fc413847402a001801155a0160b1003c0280a11e90540030022aa634c1620078047f885c001b001a3e82f6302a0018011545a3a0b1003c02796ffef0540030022a714201620078047f800368dc001a) (.fork 2 (unpack 3 0x1fb4b90415000c0089a5ced0570024013e82f6302a0018011341eee0ae0048023fc3cb7ff782a001801132f0f80ae004802796ffef05400300228650f015f0084047f685c) (.fork 0 (unpack 4 0x21bb836015600a8089b9fe5057002401428746582ac015011369a600ae0048023fc419804a02ac01501135f7920ae00480281528e5055802a0226aaecc15c0090047f885c001b) (unpack 4 0x2184b72015000c0089b9fe5057002401433fbb702a6016811373fca0ae0048023fa422093982a0018011369a600ae0048023fc413847402a001801135f7920ae00480280a11e905400300226aaecc15c0090047f885c)))))) (.fork 2 (.fork 2 (unpack 3 0x1bb4bb1c15000c00876e85f054003001376976382a00180110e7e7e0ab0054023fb35aa65782aab15550ebfbbe0a80060023fc) (unpack 5 0x1d77f45015000c00878d9c20540030013b1d0c082ac015010f1b3840a80060023fa392af6882a0018010efb8ac0a80060023fc3c408af02b8012010f2b8040a800600278f9586058801e021e5700815000c0047f4769be1c0570024021e3670815000c0047f874b7eb20570024021e1677815000c004e5aa8380ae0048043bee2b02a0018008ff10b957a)) (.fork 0 (.fork 0 (unpack 7 0x222ef83c1620078087dc2c7054003001436061302c400f010fa5b6a0a80060023fc42632f402c400f010f935f60a800600282ccbdd058801e021f02a6c15000c0047f885c001b001a4069f4a82c400f010f6f9280a80060027edbea8058801e021ebc3a015000c0047f87ce4cb7058801e021e99e5415000c004f5dd2de0b1003c043cf04f02a0018008ff10b911c001b) (.fork 2 (unpack 4 0x20084cdc15c0090087b7c94054003001403ccd902be010810f6f9280a80060023fa3f1bca282b8012010f5e1d00a80060023fc3e277e502b8012010f4cf2a0a80060027a6778d0570024021e7827815000c0047f885c) (.fork 2 (unpack 3 0x213b5dd815c0090087ce40d05400300141fbad302b8012010f935f60a80060023fc4105e7382b8012010f815360a8006002820bce705700240222c98e015600a8047f685c) (unpack 4 0x223204e015c0090087e0e3105400300143e88e002b8012010fb858e0a80060023fc42f1e6682b8012010fa5b6a0a800600285e3ccd0570024022300e4415600a8047f685c4422c5102be010810fb858e0a80060028651534057c021021f4b6d415000c0047f800368da)))) (.fork 2 (unpack 4 0x1fb4b90415000c0087b7c940540030013fbb13a82ac015010f6f9280a80060023fa3e82f6302a0018010f5e1d00a80060023fc3d9d22d82a0018010f4cf2a0a8006002796ffef0540030021e7827815000c0047f885c) (.fork 1 (unpack 5 0x2184b72015000c0088c74ee055802a01422093982a00180111807220ab0054023fc437706c02ac01501118e9dc0ab005402875e9b8056402702231d3b815600a8047f4850e8cb055802a022300e4415600a8047f8cba413847402a00180111727fe0ab0054028330094055802a0222e4ffc15600a8047f480a11e905400300222c98e015600a8047f8cbc) (unpack 4 0x21bf079415000c0087e0e3105400300143096e402a0018010fb858e0a80060023fc422093982a0018010fa5b6a0a8006002850e8cb055802a021f4b6d415000c0047f485c413847402a0018010f935f60a800600280a11e90540030021f02a6c15000c0047f885c)))))) (by decide +kernel)

private theorem block36 : Covered ⟨768,1536,1536,2304,6144,9216⟩ :=
  checked (.fork 2 (unpack 3 0x15f7a3945680060082c93d104e0048012a04f440ad000c01055ee5e09c0090023fc26400000ad000c01050000009c0090024c8000015a001802130000014400f0047f685c) (unpack 4 0x19dfa21456800600833e16a04e00480131c65f68ad000c01063da8809c0090023fc33bf4428ad000c010a83c760a2007802638cbed15a00180214b20d814400f0047f885b2fd079f8ad000c010601dd409c0090025bbbec615a0018020b919a41380120047f885c)) (by decide +kernel)

private theorem block37 : Covered ⟨768,1536,1536,1920,9216,12288⟩ :=
  checked (.fork 2 (.fork 2 (unpack 3 0x1bb4bb1c15000c00856f729051003c01376976382a0018010cd9fbe0a5006c023fb35aa65782aab15550ab06720a20078023fc) (unpack 5 0x1d77f45015000c0085a0bbc051003c013c408af02b8012010b5b4580a200780278f9586058801e0216b68b014400f0047f4769be1c0570024021682ef014400f0047f8cba3a0d06602a0018010b282060a20078027255ed1054003002161e80814400f0047f885c)) (.fork 0 (.fork 2 (.fork 2 (unpack 3 0x1f13bf2815c0090085c8229051003c013d33bc682b8012010b758a00a20078023fc3e277e502b8012010d68a2e0a5006c027a6778d0570024021aa644814a00d8047f885b) (unpack 4 0x20084cdc15c0090085e38f2051003c013f1bca282b8012010bab7680a20078023fc4069f4a82c400f010bc71e40a20078027edbea8058801e021756ed014400f0047f880d3e95058801e021b2986814a00d804fdb7d500b1003c0435fa0d029401b008ff10b711a)) (.fork 2 (.fork 1 (unpack 4 0x20fdd69815c0090086e130c05280360142632f402c400f010dc26180a5006c028530b88059401b021b84c3014a00d8047f485a4180bb782b8012010db6d620a5006c02820bce70570024021b56c5414a00d8047f885c) (unpack 3 0x213b5dd815c00900860722e051003c0141fbad302b8012010bffcfc0a20078023fc4105e7382b8012010be33c00a200780282ccbdd058801e0217c678014400f0047f485c)) (.fork 0 (unpack 4 0x226e6cf0162007808624a21051003c01445df0782c400f010c3a5860a20078023fc43df1d682c400f010c2b8a20a200780286c0c26058801e021839b2814400f0047f885c44dcd9e02c400f010dfd7f40a5006c0288bbe0f058801e021be2fa014a00d8047f887be3ad058801e021bcb24c14a00d8050d8184c0b1003c043766fe829401b008ff10b911b) (unpack 4 0x223204e015c009008624a21051003c01449ff7a82be010810c494420a20078023fa43e88e002b8012010c3a5860a20078023fc42f1e6682b8012010c1cd940a200780285e3ccd0570024021bb37f414a00d8047f685c)))) (.fork 2 (unpack 3 0x1fb4b90415000c0085e38f2051003c013e82f6302a0018010bab7680a20078023fc3cb7ff782a0018010b758a00a2007802796ffef0540030021aa644814a00d8047f685c) (.fork 0 (unpack 4 0x21bb836015600a80861d2c3051003c01428746582ac015010c1cd940a20078023fc437706c02ac015010df17d00a5006c02850e8cb055802a021bb37f414a00d8047f885b419804a02ac015010bffcfc0a200780281528e5055802a0217c678014400f0047f885c) (unpack 4 0x2184b72015000c00861d2c3051003c01433fbb702a6016810c3a5860a20078023fa422093982a0018010c1cd940a20078023fc413847402a0018010bffcfc0a200780280a11e905400300217c678014400f0047f885c))))) (by decide +kernel)

private theorem block38 : Covered ⟨768,1536,1920,2304,9216,12288⟩ :=
  checked (.fork 2 (unpack 5 0x1d77f45015000c0083c8aaf04e0048013c408af02b80120107b702a09c009002769be1c0570024020f22abc1380120047f885a3a0d06602a001801076c54e09c0090027255ed10540030020e8fffc1380120047f885c376976382a00180107015b009c0090026ed2ec705400300211d7ea813e0108047f66b54caf055562aaa0d7ad2c1380120047f8cbc) (.fork 0 (.fork 2 (.fork 2 (unpack 3 0x1e99de3415c0090083eead604e0048013d33bc682b80120109a388609f0084023fb3e7265b82c400f0108045e209c0090027aee96f058801e020fbab581380120047f885a) (unpack 4 0x20084cdc15c00900842a32804e0048014069f4a82c400f01085465009c00900280d3e95058801e02140dd0013e0108047f685a3f1bca282b801201082c0c409c0090027e3794505700240213ca71c13e0108047f685c)) (.fork 0 (.fork 2 (unpack 3 0x2170de2416200780845e15804e00480142632f402c400f0108a714e09c0090023fc41665ee82c400f01087d68009c00900282ccbdd058801e0214524c813e0108047f685c) (unpack 4 0x222ef83c16200780847e35a04e004801436061302c400f0108d16b609c0090023fc445df0782c400f010a9339009f00840286c0c26058801e0214de9dc13e0108047f885b451aadd82ca00d8109122aa09c00900289341b7059401b0211f8d681380120047f88732156059401b0211a2d6c1380120050e642ac0b280360429bd3b827c021008fed0b911a)) (unpack 4 0x21f4470015c00900847e35a04e00480142f1e6682b80120108d16b609c0090023fc43e88e002b8012010a9339009f00840285e3ccd05700240214de9dc13e0108047f885b41fbad302b80120108a714e09c009002845de84057c02102114e29c1380120047f4820bce705700240210fad001380120047f8cbc))) (.fork 2 (unpack 3 0x1fb4b90415000c00842a32804e0048013e82f6302a001801082c0c409c0090023fc3cb7ff782a00180107dd5ac09c00900279e7e8e055802a020fbab581380120047f485c) (unpack 5 0x2184b72015000c00847e35a04e004801422093982a00180108d16b609c0090023fc437706c02ac0150108fc6b409c009002875e9b805640270211f8d681380120047f4850e8cb055802a0211a2d6c1380120047f8cba413847402a00180108a714e09c0090028330094055802a02114e29c1380120047f480a11e905400300210fad001380120047f8cbc)))) (by decide +kernel)

private theorem block39 : Covered ⟨768,1536,2304,3072,6144,12288⟩ :=
  checked (.fork 2 (.fork 2 (unpack 3 0x15f7a394568006007e86b7f0480060012a04f440ad000c00fcae9ee09000c0023fc26400000ad000c00fc0000009000c0024c8000015a001802010000012c0150047f685c) (unpack 4 0x19dfa214568006007f5d1c504800600131c65f68ad000c00fe47a5409000c0023fc33bf4428ad000c01028deee09600a802638cbed15a001802046f0ec12c0150047f885b2fd079f8ad000c00fdd9f9009000c0025bbbec615a001801fae27541200180047f885c)) (.fork 2 (.fork 2 (unpack 4 0x1bb4bb1c15000c007fd6fd60480060013879fb282b801200ffedf1409000c0026f141a8057002401ff5bf581200180047f885a35aa65782aab1554ff31acc09000c0026b54caf055562aaa05d01d412c0150047f685c) (.fork 1 (unpack 4 0x1d77f45015000c0082064c304b0054013c408af02b801201044090209600a802769be1c057002402081930c12c0150047f885a3a0d06602a00180103d98aa09600a8027255ed1054003002074ecf012c0150047f885c) (unpack 4 0x1d77f45015000c00805a83f0480060013c408af02b80120100f9c8209000c002769be1c057002402016a0fc1200180047f885a3a0d06602a001801007178c09000c0027255ed1054003002005e3741200180047f885c))) (.fork 0 (.fork 1 (.fork 2 (unpack 4 0x2045988815c00900829ad5d04b005401401099b82b801201051987c09600a8023fc3f1bca282b80120104e1eda09600a8027edbea8058801e0209c3db412c0150047f485c3e277e502b80120104ab3b409600a8027ce4cb7058801e02095676812c0150047f47a6778d05700240208eae2812c0150047f8cbc) (.fork 0 (.fork 2 (unpack 3 0x213197a01620078082c5b8804b00540141665ee82c400f01055209209600a8023fc42632f402c400f0107117c8099009c0282ccbdd058801e020dc08e41320138047f885b) (unpack 4 0x222ef83c16200780830079204b005401445df0782c400f0107763b0099009c023fb451aadd82ca00d81061ee1c09600a80289341b7059401b020c01e4812c0150047f885a43df1d682c400f0105e33c009600a80286c0c26058801e020b8b7e012c0150047f885c)) (unpack 4 0x21f4470015c00900830079204b00540142f1e6682b80120105c5bf009600a8023fc43e88e002b80120107763b0099009c0285e3ccd0570024020e86f101320138047f885b41fbad302b801201058b71009600a802820bce70570024020aa412412c0150047f885c))) (.fork 2 (unpack 4 0x2045988815c00900811ee6b048006001401099b82b80120102189f809000c0023fc3f1bca282b80120101cf25009000c0027edbea8058801e02039e4a01200180047f485c3e277e502b8012010186d7a09000c0027ce4cb7058801e02030daf41200180047f47a6778d057002402027f7081200180047f8cbc) (.fork 0 (unpack 4 0x226e6cf01620078081b8dd0048006001445df0782c400f01034a38809000c0023fc43df1d682c400f01032301009000c00286c0c26058801e0205f82741200180047f885c42632f402c400f0102af17e09000c00282ccbdd058801e0204c68c41200180047f884c65e8058801e02082a71412601680505997ba0b1003c040f4bc9024c02d008ff10b711c) (unpack 4 0x21f4470015c0090081a51c404800600142f1e6682b80120102fc13a09000c0023fc4422c5102be01081034a38809000c0028651534057c0210205f82741200180047f885a41fbad302b80120102af17e09000c002820bce705700240204c68c41200180047f885c)))) (.fork 2 (unpack 4 0x1fb4b90415000c00810c4fc0480060013e82f6302a00180101cf25009000c0023fc3f6972082a001801051987c09600a8027d05ec605400300209c3db412c0150047f885b3d9d22d82a0018010186d7a09000c002796ffef054003002027f7081200180047f885c) (.fork 1 (unpack 4 0x2184b72015000c00830079204b005401422093982a00180105c5bf009600a8023fc437706c02ac015010600f2409600a802850e8cb055802a020b8b7e012c0150047f885a413847402a001801058b71009600a8028330094055802a020b16e2012c0150047f480a11e90540030020aa412412c0150047f8cbc) (unpack 4 0x2184b72015000c0081a51c4048006001422093982a00180102fc13a09000c0023fc437706c02ac01501034a38809000c002850e8cb055802a0205f82741200180047f885a413847402a00180102af17e09000c00280a11e905400300204c68c41200180047f885c)))))) (by decide +kernel)

private theorem block40 : Covered ⟨768,1536,3072,3840,6144,12288⟩ :=
  checked (.fork 2 (.fork 2 (unpack 3 0x15f7a394568006007a59fc70420078012a04f440ad000c00f41ab0e08400f0023fc26400000ad000c00f30000008400f0024c8000015a001801ef0000011401b0047f685c) (unpack 4 0x19dfa214568006007bb3a4904200780131c65f68ad000c00f6aedac08400f0023fc33bf4428ad000c00fb0241608a00d802638cbed15a001801f4de1d811401b0047f885b2fd079f8ad000c00f5fe1da08400f0025bbbec615a001801eaaa44810801e0047f885c)) (.fork 2 (.fork 2 (unpack 4 0x1bb4bb1c15000c007c777a40420078013879fb282b801200f95592c08400f0026f141a8057002401f1dde9010801e0047f885a35aa65782aab1554f82757a08400f0026b54caf055562aa9f73745811401b0047f685c) (.fork 2 (unpack 4 0x1c957b4415000c007cdf06e0420078013a5bf5902b801200fa2863408400f0027511ee5058801e01f450c6810801e0047f472d541c057002401f37c1b810801e0047f8cba) (unpack 4 0x1de9c9f815000c007d814a00420078013c408af02b801200fb0294008400f002788115e057002401fbc906011401b0047f685a3aefe8a02a001800fa9490c08400f00275dfd14054003001fb18dbc11401b0047f685c))) (.fork 0 (.fork 1 (.fork 2 (unpack 4 0x20084cdc15c009007fa9dbe045006c013f1bca282b801200fef5b2808a00d8023fc4069f4a82c400f00ff53b7c08a00d8027edbea8058801e01fdeb65011401b0047f885a3e277e502b801200fe9927008a00d8027ce4cb7058801e01fd324e011401b0047f47a6778d057002401fc7c2d411401b0047f8cbc) (.fork 2 (unpack 4 0x20fdd69815c00900800a143045006c0142632f402c400f01001428608a00d80284c65e8058801e0202b2a4011a0198047f685a4180bb782b801200ffe380008a00d802820bce7057002401ff6669c11401b0047f885c) (unpack 4 0x21f4470015c00900806d35e045006c014422c5102be0108100da6bc08a00d8023fa42f1e6682b801201007690a08a00d8023fc44dcd9e02c400f01010ce4008a00d80288bbe0f058801e0201b4d7811401b0047f887be3ad058801e0201509fc11401b0050d8184c0b1003c0401da428228036008ff10b911a))) (.fork 2 (unpack 4 0x20084cdc15c009007e6664a0420078013f1bca282b801200fc5787a08400f0023fc4069f4a82c400f00fcccc9408400f0027edbea8058801e01f8af0f410801e0047f885a3e277e502b801200fbe411e08400f0027a6778d057002401f6e4d5010801e0047f885c) (.fork 2 (unpack 4 0x20fdd69815c009007ede53404200780142632f402c400f00fdbca6808400f0028530b88059401b01fb794d010801e0047f485a4180bb782b801200fd8004c08400f002820bce7057002401fa87a9010801e0047f885c) (unpack 4 0x21f4470015c009007f59caa0420078014422c5102be01080feb395408400f0023fa42f1e6682b801200fe373d008400f0023fc44dcd9e02c400f00fef269408400f00288bbe0f058801e01fd672a810801e0047f887be3ad058801e01fcea62010801e0050d8184c0b1003c03f8dcf4021003c008ff10b911a)))) (.fork 2 (unpack 4 0x1fb4b90415000c007e6664a0420078013fbb13a82ac01500fcccc9408400f0023fa3e82f6302a001800fc5787a08400f0023fc3cb7ff782a001800fb726a808400f002796ffef054003001fc7c2d411401b0047f685c) (.fork 1 (unpack 4 0x2184b72015000c00806d35e045006c01422093982a001801007690a08a00d8023fc437706c02ac0150100da6bc08a00d802850e8cb055802a0200ed21411401b0047f885a413847402a001801001428608a00d80280a11e9054003001ff6669c11401b0047f885c) (unpack 4 0x2184b72015000c007f59caa042007801437706c02ac01500feb395408400f0023fa422093982a001800fe373d008400f0023fc413847402a001800fdbca6808400f00280a11e9054003001fa87a9010801e0047f885c)))))) (by decide +kernel)

private theorem block41 : Covered ⟨768,1536,3840,4608,6144,12288⟩ :=
  checked (.fork 2 (.fork 2 (unpack 3 0x15f7a39456800600764559203c0090012a04f440ad000c00eba63440780120023fc26400000ad000c00ea000000780120024c8000015a001801dd000000fc0210047f685c) (unpack 4 0x19dfa214568006007846c1803c00900133bf4428ad000c00f3ea99607e0108023fb31c65f68ad000c00ef7c2880780120023fc2fd079f8ad000c00ee75cf60780120025bbbec615a001801daf53840f00240047f885c)) (.fork 2 (.fork 2 (unpack 3 0x1c24e17c15000c0079b40a303c009001376976382a001800f2d0a600780120023fc35aa65782aab1554f1a9b980780120026b54caf055562aa9e9ac7200fc0210047f685c) (unpack 5 0x1de9c9f815000c007aefe8503c0090013c408af02b801200f5dfd0a078012002788115e057002401f0ab8900fc0210047f685a3aefe8a02a001800f53e04a07801200275dfd14054003001ef9e6200fc0210047f685c392af6882a001800f40221807801200274b7eb2057002401e93d9140f0024004e5aa8380ae004803d0088601e0048008ff10b4cbc)) (.fork 0 (.fork 2 (.fork 2 (unpack 3 0x1f13bf2815c009007b9582003c0090013d33bc682b801200f6842760780120023fc3e277e502b801200f96970207e0108027a6778d057002401f1bd0ac0fc0210047f885b) (unpack 4 0x20084cdc15c009007c401d103c0090013f1bca282b801200f7d46140780120023fc4069f4a82c400f00f8803a20780120027edbea8058801e01efa8c280f00240047f880d3e95058801e01f50b6880fc021004fdb7d500b1003c03e7da0381f8042008ff10b711a)) (.fork 2 (.fork 2 (unpack 3 0x2082f39c15c009007c9744c03c0090014135a9282be01080f92e8980780120023fa41e4ba982c400f00f9869c007801200282ccbdd058801e01f25d1300f00240047f885a) (unpack 4 0x213b5dd815c009007d1c49a03c00900142e1bc482c400f00fa389340780120028631515059401b01f4712680f00240047f485a41fbad302b801200f9df4a207801200283f75a6057002401f754e800fc0210047f685c)) (.fork 0 (unpack 4 0x226e6cf0162007807dd1dcb03c009001445df0782c400f00fb480a80780120023fc436061302c400f00fa9276e07801200286c0c26058801e01f87ff200fc0210047f685c451aadd82ca00d80fba3b9607801200289341b7059401b01f6901500f00240047f8883303c059401b01f5d9e840f00240050e642ac0b2803603ea49db81e0048008ff10b911a) (unpack 3 0x223204e015c009007dd1dcb03c00900143e88e002b801200fb480a80780120023fc42f1e6682b801200fa9276e07801200285e3ccd057002401f87ff200fc0210047f685c)))) (.fork 2 (unpack 3 0x1fb4b90415000c007c401d103c0090013e82f6302a001800f7d46140780120023fc3cb7ff782a001800f684276078012002796ffef054003001f1bd0ac0fc0210047f685c) (.fork 0 (unpack 4 0x21bb836015600a807da405403c00900143af4dc02b201380fb480a80780120023fa428746582ac01500fa9276e0780120023fc419804a02ac01500f9df4a207801200281528e5055802a01f25d1300f00240047f885c) (unpack 3 0x2184b72015000c007da405403c009001422093982a001800fa9276e0780120023fc413847402a001800f9df4a207801200280a11e9054003001f25d1300f00240047f885c)))))) (by decide +kernel)

private theorem block42 : Covered ⟨768,1536,4608,6144,6144,9216⟩ :=
  checked (.fork 1 (.fork 2 (unpack 3 0x15f7a39456800600724b62d03600a8012a04f440ad000c00e354ab606c0150023fc26400000ad000c00e10000006c0150024c8000015a001801cb000000e40270047f685c) (unpack 4 0x19dfa21456800600751bc4103600a80133bf4428ad000c00ed515e20720138023fb31c65f68ad000c00e8b907c06c0150023fc2fd079f8ad000c00e74938806c0150025bbbec615a001801cbd0c140d802a0047f885c)) (.fork 2 (unpack 3 0x15f7a394568006006e6efb383000c0012a04f440ad000c00db2a1110600180023fc26400004ad000c00dc5d151462f57fa24c8000015a001801b9000000cc02d0047f685c) (unpack 4 0x19dfa2165680060073a0b1393300b40131c65f6cad000c00e5846952660168023fc33bf4428ad000c00e741626066016802638cbed15a001801cb08d280cc02d0047f885b2fd079f8ad000c00e08123f0600180025bbbec615a001801bd4b9fe0c00300047f885c))) (by decide +kernel)

private theorem block43 : Covered ⟨768,1536,4608,6144,9216,12288⟩ :=
  checked (.fork 2 (.fork 1 (.fork 2 (unpack 3 0x1c24e17c15000c0077191c103600a801376976382a001800ed5f7ce06c0150023fc35aa65782aab1554ebc471e06c0150026b54caf055562aa9dd469ec0e40270047f685c) (unpack 5 0x1de9c9f815000c0078cf85203600a8013c408af02b801200f19f0a406c01500278f9586058801e01e33e1480d802a0047f485a3aefe8a02a001800f0bed2806c01500275dfd14054003001e5c56700e40270047f685c392af6882a001800ef0860406c01500274b7eb2057002401dfc3d800d802a004e5aa8380ae004803bc218101b0054008ff10b4cbc)) (.fork 2 (unpack 3 0x1c24e17e15000c0074e023083000c0013769763c2a001800e8a7a030600180023fc35bad3b4ad000c00e90e9732660168026b54caf055562aa9d21d2e40cc02d0047f685c) (unpack 5 0x1d77f45295000c007769ef983300b401392af68c2a001800ecd83550660168023fc3c408af02b801200ef0a1d906301740278f9586058801e01dc98b620c00300047f4769be1c057002401da4675e0c00300047f874b7eb2057002401d7fc4560c0030004e5aa8380ae004803ab74854180060008ff10b957a))) (.fork 0 (.fork 1 (.fork 2 (.fork 2 (unpack 3 0x1f13bf2815c0090079b4a4903600a8013d33bc682b801200f2828a406c0150023fc3e277e502b801200f52a74c0720138027a6778d057002401e8c9f380e40270047f885b) (unpack 4 0x20084cdc15c009007aa02f803600a8014069f4a82c400f00f5405f006c01500280d3e95058801e01ed7bef40e40270047f685a3f9621d82b801200f4c969606c0150027e37945057002401e8a67b80d802a0047f885c)) (.fork 0 (.fork 2 (unpack 3 0x2170de24162007807bcf6c903600a80142632f402c400f00f72402a06c0150023fc41e4ba982c400f00f6a9f0806c01500282ccbdd058801e01ec614780d802a0047f885c) (unpack 4 0x226e6cf0162007807cc8e3703600a801451aadd82ca00d80f991c6e06c0150023fa445df0782c400f00f913eac06c0150023fc43df1d682c400f00f896ce406c01500286c0c26058801e01f034e540d802a0047f885c)) (unpack 4 0x223204e015c009007cc8e3703600a80143e88e002b801200f913eac06c0150023fc42f1e6682b801200f81a72a06c0150028651534057c02101f034e540d802a0047f485c41fbad302b801200f72402a06c015002845de84057c02101ee480540d802a0047f4820bce7057002401ec614780d802a0047f8cbc))) (.fork 2 (unpack 4 0x2045988815c0090079dade083000c001401099b82b801200f317fed0600180023fc3f9621d82b801200f27b3110600180027e37945057002401e3bea920c00300047f885c3ea193602b801200f1446b30600180027c4efca057002401e154ed60c00300047f87a6778d057002401e047b760c602e804f5dd2de0b1003c03bde5cfc180060008fe90b911c) (.fork 0 (unpack 4 0x226e6cf0162007807c623d383000c001445df0782c400f00f81f8230600180023fc43df1d682c400f00f77b6b106001800286c0c26058801e01edb06da0c00300047f885c42e1bc482c400f00f635e7506001800284c65e8058801e01eb28fca0c00300047f883c9753058801e01e9e7fb20c003000505997ba0b1003c03d1519bc180060008ff10b911c) (unpack 4 0x223204e015c009007c6c8e283180ba0143e88e002b801200f83e5a50630174023fc42f1e6682b801200f72c599064816e028651534057c02101ee16c9a0c602e8047f485c41fbad302b801200f5dbe27063017402820bce7057002401e95fc060c602e8047f885c)))) (.fork 2 (unpack 4 0x1fb4b90415000c00798bff603000c0013e82f6302a001800f1df5480600180023fc3fbb13a82ac01500f317fec0600180027d9ae0b055802a01e3bea900c00300047f885a3d9d22d82a001800f0aa76a0600180027bc0c74055802a01e154ed40c00300047f4796ffef054003001def2e7c0c00300047f8cbc) (.fork 2 (unpack 4 0x209c23a295000c007b1b29a83300b40140508f4d2a001800f51dceb0660168023fc413847402a001800f72402a06c0150028330094055802a01ee480540d802a0047f480a11e9054003001ec614780d802a0047f8cbb) (unpack 4 0x2184b72295000c007c5c4ec83480ae01437706c02ac01500f87167b0660168023fa437e0f282a001800f991c6e06c0150028612dc8054003001f227d580d802a0047f885b422093982a001800f6d836c060018002850e8cb055802a01eea469a0cc02d0050a1d1960ab005403e069ca81b0054008fed0b4cbc))))) (by decide +kernel)

private theorem block44 : Covered ⟨1536,3072,0,768,6144,9216⟩ :=
  checked (unpack 4 0x191e9c9c55000c008b908b605a001801323d3938aa0018011b882460ba0018023fb2ee31250aa0018011714e660b40030023fc28800000aa00180117000000b40030023fc) (by decide +kernel)

private theorem block45 : Covered ⟨1536,3072,0,384,9216,12288⟩ :=
  checked (.fork 0 (unpack 9 0x340006813800347d18f8804f804202372bde4174003004f6ed38c09f0084046e538f02e8006008ff0f06e05209f0084046e4b6b02e8006008ff19780036fba3a618cf8270024011b90e400ba00180274feb5104f8042023721c801740030047f471b009004e004802371dff01740030047f86b71218151003c023716dac1740030047f911c001a) (unpack 4 0x3a1183f8240030011b90e400ba0018027181328048b65d2a371dff01740030047f86ba5da614e0048023716dac1740030047f8cbc)) (by decide +kernel)

private theorem block46 : Covered ⟨1536,3072,384,768,9216,10752⟩ :=
  checked (unpack 4 0x1d5dcbe4120018008ba44a305a0018013a1183f8240030011744a0c0b40030023fc38c09940245b2e95173cf100b40030023fc35abbe40aa001801172e6fa0b40030026b577c815400300232b3d4816e0048047f685c) (by decide +kernel)

private theorem block47 : Covered ⟨1536,2304,384,768,10752,12288⟩ :=
  checked (.fork 0 (.fork 1 (unpack 8 0x211d2b8014400f008cbdce405b801201415f3f6828801e0119791500b70024023fc001b4084d30828801e01197697e0b70024027f56319051003c0232e84a416e0048047f885c001b001a3df9d7f828801e01196f5e80b7002402789776c051003c0232d582816e0048047f800368dc001a) (.fork 2 (unpack 3 0x1f690bf414400f008bac8e005a0018013df9d7f828801e011754de60b40030023fc3c4bbb6028801e01174c9aa0b40030023fc) (.fork 0 (unpack 5 0x214febf814a00d808bb565c05a00180141bde09029401b01176643e0b40030023fc40dc866029401b011761cec0b40030027ff79fc0528036022ebad841680060047f885c001b001a) (unpack 5 0x2154107814400f008bb68b205a00180142dc12b828e01c81176d1640b40030023fa423a570028801e01176acb80b40030023fc415f3f6828801e01176643e0b400300282be7ed051003c0230dbfdc16b0054047f685c4084d30828801e011761cec0b40030027f56319051003c022ebad841680060047f885c)))) (.fork 2 (unpack 4 0x1f257f44138012008bac8e005a0018013e8c7c4027c0210117591c00b40030023fa3d80d890270024011754de60b40030023fc3bef441027002401174c9aa0b4003002783702904f8042022e993541680060047f485c) (.fork 1 (.fork 1 (.fork 2 (unpack 3 0x1ff0eb74138012008d42e1f05c400f0140313dd027c021011a85c3e0b8801e023fa3f1600b8270024011a841240b8801e023fc) (.fork 2 (unpack 3 0x208a8a58138012008d442df05c400f01416ec97827c021011a885be0b8801e023fa40ae7948270024011a877cc0b8801e023fc) (unpack 4 0x20f16db8138012008d450fb05c400f01421294a0276022811a8a1f60b8801e023fa417be060270024011a893ca0b8801e023fc42435f8027c021011a8a1f60b8801e0284ea738050403f0235143ec171003c047f483b1fc904f8042023512794171003c047f8cba))) (unpack 5 0x20f16db8138012008cbe72105b801201417be06027002401197b9c80b70024023fc42435f8027c02101197ce420b700240283b1fc904f80420232f739016e0048047f885a411514b027002401197a5780b7002402815cf2904e00480232f22a016e0048047f885c3fe1d6e827002401197697e0b70024027e2c01704e00480232e84a416e0048047f885c)) (.fork 2 (unpack 3 0x1ff0eb74138012008bb0e7605a00180140313dd027c021011761cec0b40030023fa3f1600b827002401175d6c20b40030023fc) (unpack 5 0x20f16db8138012008bb68b205a001801417be06027002401176acb80b40030023fc42435f8027c02101176d1640b400300284ea738050403f022eda2c81680060047f483b1fc904f8042022ed59701680060047f8cba411514b02700240117688560b400300282dd92f04f8042022ed10ac1680060047f4815cf2904e0048022ecc87c1680060047f8cbc))))) (by decide +kernel)

private theorem block48 : Covered ⟨2304,3072,384,768,10752,12288⟩ :=
  checked (.fork 2 (unpack 4 0x1e605554120018008baa6f305a0018013cc0aaa824003001196f5e80b70024027a30af804b00540232debd016e0048047f485b3b66d61824003001174c9aa0b40030023fc) (.fork 0 (.fork 1 (.fork 2 (unpack 3 0x1fa7e90812c015008cbb4bf05b8012013f96adf026402701197697e0b70024023fa3e91bc1025802a0119742520b70024023fc) (.fork 0 (unpack 5 0x20c353bc132013808cbe72105b80120141230f6026402701197b9c80b70024023fc4186a778264027011a8a1f60b8801e0283686c904d404b0235143ec171003c047f482461ec04c804e023512794171003c047f8cbb40bfa97826402701197a5780b700240280b8ed404c804e0232f22a016e0048047f885c) (unpack 5 0x20976af012c015008cbe72105b80120140ce9cf825802a01197b9c80b70024023fc400eca5025802a0119791500b70024023fc412ed5e025802a011a8a1f60b8801e0282b462804bc0510235143ec171003c047f4819d39f04b0054023512794171003c047f8801d94a04b005402350ef98171003c047f911b))) (unpack 5 0x20976af012c015008bb68b205a00180140ce9cf825802a01176acb80b40030023fc400eca5025802a01176643e0b40030023fc4186a77826402701176d1640b400300282461ec04c804e022ed59701680060047f880b8ed404c804e022ecc87c1680060047f8cba3f4fd21025802a011761cec0b40030027d2378204b0054022ebad841680060047f885c)) (.fork 2 (unpack 3 0x1f679d68120018008bb0e7605a0018013ecf3ad024003001197697e0b70024023fb3e1eb65024003001175d6c20b40030023fc) (.fork 1 (.fork 1 (unpack 5 0x2046504c120018008d450fb05c400f0140331818240030011a893ca0b8801e023fc3f80b360240030011a877cc0b8801e023fc40db788024c02d011a8a1f60b8801e0282092f304a40570235143ec171003c047f480fd34b049805a023512794171003c047f87f8b085049805a02350ef98171003c047f911a) (unpack 4 0x2046504c120018008cbe72105b80120140db788024c02d01197ce420b70024023fa4033181824003001197b9c80b70024023fc3f80b3602400300119791500b70024023fc)) (unpack 4 0x2046504c120018008bb68b205a00180140db788024c02d01176d1640b40030023fa4033181824003001176acb80b40030023fc3f80b36024003001176643e0b40030027f8b085049805a022ecc87c1680060047f485c))))) (by decide +kernel)

private theorem block49 : Covered ⟨1536,3072,768,1536,6144,12288⟩ :=
  checked (.fork 2 (unpack 3 0x191e9c9c55000c0087445510540030012ee31250aa0018010e565880a80060023fc28800000aa0018010e000000a80060023fc) (.fork 2 (unpack 5 0x1d08c1fc12001800878d9c205400300138c09940245b2e950efb8ac0a80060023fc35abbe40aa0018010ebfbbe0a80060023fc38c09940245b2e95130b49c0ae00480274c319f04e0048022639b0c15c009004e36012009c0090044c2d2702b8012008ff10b46b577c815400300225d44c415c0090047f911b) (.fork 2 (.fork 2 (unpack 4 0x1e099a741200180087a67950540030013cb79768270024010f4cf2a0a8006002796f2ed04e0048022670d4415c0090047f685a3b66d618240030010f3c13c0a800600276cdac3048006002265e1f015c0090047f685c) (.fork 0 (unpack 4 0x1ec06c481380120087af0e80540030013d80d890270024011341eee0ae0048027b01b1204e0048022a8b4741620078047f685b3df9d7f828801e010f5e1d00a80060027bf3aff051003c02229402c15600a8047f67da42fd051003c0226973b415c009004f7e75fe0a20078044d07bb82b8012008ff10b711a) (unpack 3 0x1e6055541200180087af0e80540030013cc0aaa8240030011341eee0ae0048027a30af804b0054022683ddc15c0090047f485b))) (.fork 0 (.fork 0 (.fork 1 (.fork 1 (.fork 2 (unpack 3 0x2042698414400f008aad00b058801e0140dc866029401b01155a0160b1003c023fa3fab18c828801e0115531a60b1003c023fc) (unpack 4 0x211d2b8014400f008ab4133058801e01423a570028801e011667ae80b28036023fb43110ca029401b01156bc1c0b1003c02853fafe0528036022ad04cc1620078047f885a41ccb63828801e0115649240b1003c0282be7ed051003c022ac20ac1620078047f885c)) (unpack 5 0x211d2b8014400f0089b9fe5057002401415f3f6828801e011369a600ae0048023fc429fd7f029401b011373fca0ae00480285a843405340330226e7f9415c0090047f4837bc1205280360226d34c015c0090047f8cba4084d30828801e01135f7920ae0048027f56319051003c0226aaecc15c0090047f885c)) (.fork 2 (unpack 3 0x2042698414400f0087c9afb05400300140dc866029401b010f935f60a80060023fa3fab18c828801e010f815360a80060023fc) (unpack 4 0x211d2b8014400f0087dc2c7054003001429fd7f029401b010fb858e0a80060023fa415f3f6828801e010fa5b6a0a80060023fc423a570028801e01118e9dc0ab005402853fafe052803602231d3b815600a8047f482be7ed051003c022300e4415600a8047f8cbb))) (.fork 1 (.fork 2 (unpack 3 0x1ff0eb741380120089afbc905700240140313dd027c02101135f7920ae0048023fa3f1600b82700240113557660ae0048023fc) (unpack 5 0x20bdf0301380120089b9fe505700240141d8fe4827c021011373fca0ae0048023fa40ae7948270024011369a600ae0048023fc41e2db7027002401156bc1c0b1003c028486bf004f8042022ad78381620078047f482f7c0c04e0048022ad04cc1620078047f8815cf2904e0048022ac20ac162007805041307609f00840455841582c400f008fe90b957b)) (unpack 4 0x20bdf0301380120087dc2c705400300140ae7948270024010fa5b6a0a80060023fc417be06027002401118e9dc0ab005402815cf2904e0048022300e4415600a8047f885b3fe1d6e8270024010f935f60a80060027e2c01704e0048021f02a6c15000c0047f885c))) (.fork 1 (.fork 2 (unpack 3 0x1f679d681200180089afbc90570024013f4fd21025802a01135f7920ae0048023fa3e1eb6502400300113557660ae0048023fc) (.fork 0 (unpack 4 0x20674e7c12c0150089b9fe505700240141230f60264027011373fca0ae0048023fa400eca5025802a011369a600ae0048023fc40ce9cf825802a0115682660b1003c0282461ec04c804e022ad04cc1620078047f4801d94a04b0054022ac20ac1620078047f8cbb) (unpack 4 0x20198c0c1200180089b9fe50570024013f80b360240030011369a600ae0048023fc403318182400300115682660b1003c0280fd34b049805a022ad04cc1620078047f47f0166c0480060022ac20ac1620078047f8cbb))) (unpack 5 0x20198c0c1200180087dc2c7054003001407e9a5824c02d010fb858e0a80060023fa3f80b360240030010fa5b6a0a80060023fc40ce9cf825802a010fb858e0a800600282461ec04c804e021f70b1c15000c0047f4801d94a04b0054021f4b6d415000c0047f8cba3ecf3ad0240030010f935f60a80060027c3d6ca0480060021f02a6c15000c0047f885c)))))) (by decide +kernel)

private theorem block50 : Covered ⟨1536,3072,1536,3072,6144,12288⟩ :=
  checked (.fork 2 (unpack 4 0x191e9c9c55000c007f23d2a048006001323d3938aa001801063da8809c0090023fb2ee31250aa001800fd713aa09000c0023fc28800000aa001800fc0000009000c00251000001540030020a000001380120047f685c) (.fork 1 (.fork 2 (unpack 4 0x1d08c1fc1200180083c8aaf04e0048013a1183f8240030010b417780a20078023fb38c09940245b2e950747ffe09c0090023fc35abbe40aa00180106bd69609c0090026b577c81540030021560ce414400f0047f685c) (.fork 0 (.fork 1 (.fork 2 (unpack 3 0x1f257f441380120085e38f2051003c013d80d890270024010bab7680a20078023fc3bef4410270024010b758a00a20078023fc) (.fork 0 (unpack 4 0x211d2b8014400f00861d2c3051003c01415f3f6828801e010c1cd940a20078023fc429fd7f029401b010c3a5860a2007802837bc120528036021839b2814400f0047f885a4084d30828801e010bffcfc0a20078027f56319051003c0217c678014400f0047f885c) (unpack 4 0x20bdf03013801200861d2c3051003c0141d8fe4827c021010c3a5860a20078023fa40ae7948270024010c1cd940a20078023fc3f1600b8270024010be33c00a20078027ebcf2e04f80420217c678014400f0047f485c))) (.fork 2 (unpack 3 0x1ec06c4813801200841606204e0048013df9d7f828801e01082c0c409c0090023fa3bef44102700240107dd5ac09c0090023fc) (unpack 5 0x20bdf03013801200847e35a04e00480140ae79482700240108d16b609c0090023fc3f1600b827002401087d68009c0090023fc423a570028801e0108fc6b409c009002853fafe05280360211f8d681380120047f482be7ed051003c0211a2d6c1380120047f88109a61051003c02114e29c138012004feac6320a200780421f5a00270024008ff10b957a))) (.fork 2 (unpack 3 0x1e60555412001800841606204e0048013d1857c025802a01082c0c409c0090023fa3b66d6182400300107dd5ac09c0090023fc) (.fork 1 (unpack 4 0x20198c0c12001800861d2c3051003c0140ce9cf825802a010c3a5860a20078023fa3f80b360240030010c1cd940a20078023fc3e1eb650240030010be33c00a20078027d2378204b00540217c678014400f0047f485c) (unpack 4 0x1fc059b0120018008468b5b04e004801400eca5025802a0108d16b609c00900280b8ed404c804e0211a2d6c1380120047f485a3e1eb65024003001087d68009c0090023fc))))) (.fork 2 (unpack 3 0x1d08c1fc12001800805a83f04800600138c09940245b2e95002f1ba09000c0023fc35abbe40aa001800ff31acc09000c0023fc) (.fork 0 (.fork 0 (.fork 2 (unpack 3 0x1efcebfc14400f0080e79280480060013df9d7f828801e0104e1eda09600a8023fb3c4bbb6028801e01013fb8409000c0023fc) (unpack 4 0x211d2b8014400f0081a51c4048006001415f3f6828801e0102fc13a09000c0023fc423a570028801e010600f2409600a80282be7ed051003c020b8b7e012c0150047f885b4084d30828801e0102af17e09000c00281b90cc052803602055e2fc1200180047f47f56319051003c0204c68c41200180047f8cbc)) (unpack 5 0x20bdf0301380120081a51c404800600141d8fe4827c02101034a38809000c0023fa40ae79482700240102fc13a09000c0023fc3f1600b827002401026346209000c0027e2c01704e0048020aa412412c0150047f685c3d80d8902700240101cf25009000c00277de88204e004802027f7081200180047f885c)) (unpack 5 0x1fc059b012001800817e09d0480060013f80b3602400300105c5bf009600a8023fb3e1eb65024003001026346209000c0023fc400eca5025802a0102fc13a09000c002801d94a04b0054020b8b7e012c0150047f67d2378204b00540204c68c41200180047f8cba3cc0aaa82400300101cf25009000c00276cdac3048006002027f7081200180047f885c))))) (by decide +kernel)

private theorem block51 : Covered ⟨1536,3072,3072,6144,6144,12288⟩ :=
  checked (.fork 1 (.fork 2 (unpack 4 0x191e9c9c55000c0077be14403c009001323d3938aa001800f6aedac08400f0023fb2ee31250aa001800ed7a9c20780120023fc28800000aa001800ea000000780120025100000154003001e60000010801e0047f685c) (.fork 1 (.fork 2 (unpack 3 0x1d08c1fc120018007d4a48604200780138c09940245b2e94f9be0dc08400f0023fc35abbe40aa001800f82757a08400f0023fc) (.fork 2 (unpack 4 0x1e605554120018007e2bc3d0420078013e4afe8827002400fcccc9408400f0027b01b1204e004801f8af0f410801e0047f885a3b66d61824003000fb726a808400f00276cdac3048006001fc7c2d411401b0047f685c) (.fork 0 (.fork 0 (unpack 4 0x211d2b8014400f007f59caa042007801429fd7f029401b00feb395408400f0023fa415f3f6828801e00fe373d008400f0023fc4084d30828801e00fdbca6808400f0027f56319051003c01fa87a9010801e0047f885c) (unpack 3 0x20bdf030138012007f59caa04200780140ae794827002400fe373d008400f0023fc3f1600b827002400fd43d4808400f0027ebcf2e04f804201fa87a9010801e0047f485c)) (unpack 4 0x20198c0c120018007f59caa04200780140ce9cf825802a00feb395408400f0023fa3f80b36024003000fe373d008400f0023fc3e1eb65024003000fd43d4808400f0027d2378204b005401fa87a9010801e0047f485c)))) (.fork 2 (unpack 3 0x1d08c1fc120018007a9f02503c00900138c09940245b2e94f4022180780120023fc35abbe40aa001800f1a9b980780120023fc) (.fork 0 (.fork 2 (unpack 3 0x1f257f44138012007c401d103c0090013d80d89027002400f7d46140780120023fc3bef441027002400f6842760780120023fc) (unpack 5 0x20bdf030138012007da405403c00900140ae794827002400fa9276e0780120023fc3f1600b827002400f92e8980780120023fc423a570028801e00fb480a8078012002853fafe052803601f6901500f00240047f482be7ed051003c01f524edc0f00240047f88109a61051003c01f3be9440f0024004feac6320a2007803e4ba2601e0048008ff10b957a)) (unpack 4 0x20198c0c120018007da405403c0090013f80b36024003000fa9276e0780120023fc3e1eb65024003000f92e8980780120023fc3cc0aaa824003000f7d461407801200276cdac3048006001ed084ec0f00240047f885c))))) (.fork 2 (unpack 4 0x191e9c9e55000c00745c83e93600a801323d3938aa001800e8b907c06c0150023fb2ee31250aa001800dea5cff0600180023fc2ba1fb88aa001800db2a1110600180025100000154003001b0000028c00300047f885c) (.fork 2 (unpack 4 0x1d73a6ba94948df4785f69493600a8013a1183fc24003000f0bed2806c0150023fb38c09940245b2e94eadd2150600180023fc37529d80275222b8e8a7a030600180026b577c8154003001cd0662e0c00300047f885c) (.fork 0 (.fork 2 (unpack 4 0x1f1afc3293c991e07a299ee93600a8013c95339528561fe8f2828a526c0150023fc3e4afe8827002400f5405f006c0150027b01b1204e004801e8a67b80d802a0047f877de88204e004801e5051480d802a0047f8cbb) (.fork 0 (unpack 4 0x211d2b8014400f007c1f2d283180ba01415f3f6828801e00f70b64d0630174023fc429fd7f029401b00f81f823060018002837bc12052803601edb06da0c00300047f885a4084d30828801e00f5947e50600180027f56319051003c01e8a8cde0c00300047f885c) (unpack 3 0x20bdf030138012007c38b3d83300b40140ae794827002400f75234d0660168023fc3fe1d6e827002400f6365350660168027e2c01704e004801ea3b9d60cc02d0047f885c))) (unpack 5 0x20aac09a931a95867ed682a9393ca2894033181d24003000f913ead06c0150027f0166c848006001f034e560d802a0047f885b3e1eb65424003000f78bf1b0720138027d2378204b005401ec6147a0d802a0047f485c3cc0aaac24003000f4533dd06c01500276cdac3848006001e50514a0d802a0047f885c))))) (by decide +kernel)

private theorem block52 : Covered ⟨0,768,6144,6912,6144,12288⟩ :=
  checked (.fork 2 (.fork 0 (.fork 1 (unpack 1 0x0) (.fork 2 (unpack 4 0x15f0000298000000711d4c0930f8c3e92ac0000530000000e154841261f187d23fc29a0000530000000e073873261f187d25100000a60000001bf2f61a4c3e30fa47f885c2760000530000000dec1103261f187d24c80000a60000001bbdf68e4c3e30fa47f84a40000a60000001ba475924c3e30fa490000014c000000371741d4987c61f48ff10b911c) (unpack 4 0x1a6fc16297e2007e750d952930f8c3e933c0000530000000e90e8f7261f187d23fc32a0000530000000e8068e7261f187d26300000a60000001ce066de4c3e30fa47f885c3060000530000000e60498d261f187d25e80000a60000001ca1587a4c3e30fa47f85c40000a60000001c82b8ee4c3e30fa4b4000014c00000038c96cec987c61f48ff10b911c))) (unpack 4 0x19dc942257458300740df73931eebc39319d0ee4ae8b0600e637077263dd78723fc2f82934cae8b0600e463ebb263dd78725ad3ddd95d160c01c5461264c7baf0e47f885c2b53663cae8b0600e0f4cd1263dd7872527e96595d160c01beb34624c7baf0e47f84e5c01495d160c01bba3eaa4c7baf0e4947ffc52ba2c1803717411518bd5fe88ff10b911c)) (.fork 0 (.fork 1 (unpack 1 0x0) (.fork 2 (.fork 2 (unpack 3 0x1c96505e97500300773d2e3930f8c3e9381c080d2ea00600ed5bf7f261f187d23fc370bb75d2ea00600ec41ee3261f187d26bf220ba5e480769d6589e24c3e30fa47f885c) (unpack 4 0x1efd33a29750030079dbb24930f8c3e93d71889d2ea00600f31e445261f187d23fc3ce8b79d2ea00600f286275261f187d278bfe96a5d400c01e3de1f64c3e30fa47f885c3bd7403d2ea00600f158ff3261f187d2769d353a5d400c01e187efa4c3e30fa47f8747afafa5d400c01e26602e4c78b0884e967a634bd340c03be74314987c61f48fe90b911c)) (.fork 2 (.fork 2 (unpack 3 0x200f3216975003007b12f0e930f8c3e93f9552152ea00600f588c6f261f187d23fc3f0c4c5d2ea00600f4eca7d261f187d27d06a69a5d400c01e8a30ce4c3e30fa47f885c) (unpack 4 0x20dcf0ce975003007cb2a48931e2c221429445bd2f4d0300f8a3fdf261f187d2840f593a5e9a0601f0060d24c3e30fa47f885a4130ac3d2ea00600f763037261f187d2814f04aa5d400c01ed87ed64c3e30fa47f885c)) (.fork 0 (.fork 2 (unpack 3 0x2263701a97a681807d98a0e930f8c3e9443a31bd2f4d0300fa8c8b9261f187d23fc43ad886d2f4d0300f9e8c23261f187d28641c8ca5e9a0601f28bcf64c3e30fa47f885c) (unpack 4 0x237ce58a97a681807f3703a9316ec301466d093d2f4d0300fdc7a73262dd86023fc473380952fa60180fdcd389261f187d28d4a42ba5f4c0301fa49c0e4c3e30fa47f885a45e04c0d2f4d0300fc7d6e1261f187d28aa7275a5e9a0601f7adc664c3e30fa47f885c)) (unpack 3 0x23028512975003007f34493931e2c22144f203e52ea00600fd22485263c584423fc43df24752ea00600fbdf9a1263c584428598db6a5d400c01f5412b64c78b08847f885c))))) (.fork 2 (unpack 4 0x1e7b51e69696860078b94d5931eebc393bf3eba52d2d0c00f058d5f263dd78723fc3af1a2652d2d0c00ef42f9f263dd787273df9baa5a5a1801dc6228a4c7baf0e47f885c38ee742d2d2d0c00ed23331263dd78726fdb381a5a5a1801d832c764c7baf0e47f86dd6204a5b4413e9d6276824c7baf0e4d78af3f4b8dc1da3a848c8498f75e1c8ff10b911c) (.fork 2 (unpack 4 0x2082b8fa969686007bb7ce1932d8ba79400131252d2d0c00f64df11265b174f23fc414b8ae52dd90900f5ffb65263dd78728081152a5bb21201e9adabe4c7baf0e47f885a3efd4b7d2d2d0c00f3b1a83263dd78727bf38aea5a5a1801e5207564c7baf0e47f885c) (.fork 2 (unpack 3 0x21c8c3de969686007c7adef931eebc39430ef46d2d2d0c00f85c5a1263dd78723fc428c74ed2d2d0c00f7c3d8d263dd78728414136a5a5a1801ee587824c7baf0e47f885c) (unpack 4 0x228cda0e969686007e0ce43932d8ba7944142e652d2d0c00faea037265b174f23fc460014e52dd90900fb64089263dd78728af408da5bb21201f58e53e4c7baf0e47f889e8035a5bb21201f4564f24c7baf0e511b833f4b7642403e6400bc98f75e1c8ff10b911a)))))) (by decide +kernel)

private theorem block53 : Covered ⟨0,768,6912,7680,6144,12288⟩ :=
  checked (.fork 2 (unpack 4 0x19e000029800000076b9eff931e4c7993180000530000000eb5eb2f263c98f323fc2f40000530000000e95cc61263c98f325a00000a60000001cedd3324c7931e647f885c2ac0000530000000e594ad5263c98f325100000a60000001c79efea4c7931e647f84c80000a60000001c43f1924c7931e6490000014c000000382153d498f263cc8ff10b911c) (.fork 2 (unpack 4 0x1eac45b696bc86007bd9fbe931e4c7993c540aed2d790c00f67f10d263c98f323fc3b4ff9652d790c00f54e5a9263c98f3274966fba5b9214e1e843c964c7931e647f885c38320b2d2ed50560f1d5f8f263c98f326c00000a60000001df3799a4c7931e647f885c) (.fork 2 (unpack 3 0x20b73dae96bc86007e5821b931e4c7994068720d2d790c00fb6b34f263c98f323fc3f62c3e52d790c00fa2a195263c98f327cbaeada5af21801f1d9ffa4c7931e647f885c) (.fork 0 (unpack 4 0x23556b7e97598300814b278931e4c79946210ced2eb3060101eacd1263c98f323fc450d94cd2eb3060101cf7472657d8bf28ac382ca5eae0602012d12e4c7931e647f485c43fa43852eb30600ff45fcb263c98f3285ce35ca5d660c01fbf26ba4c7931e647f885c) (unpack 3 0x224148c696bc8600821c6dd9345ec2f144c341e52e1409010305d5f2672588d23fa4274dbad2d790c010083f912672588d23fc))))) (by decide +kernel)

private theorem block54 : Covered ⟨768,1536,6144,7680,6144,12288⟩ :=
  checked (.fork 2 (unpack 3 0x18fa133e569805fa74eb507933bcb8d12e06fa2cad300bf4e6719f92677971a23fc2a292b9cad300bf4e3543332677971a24cbec0795a6017e9c0f024a8cba2fd247f885c) (.fork 2 (unpack 3 0x1de1c6fe95910ad479bc07d933bcb8d139e20a2d2c101128f16b0f52677971a23fc37ed6ed52d160c68ef6d9ff2677971a26bdaaae95a6017e9db004b24cef2e3447f885c) (unpack 5 0x21ee016a95998c0082b3f7693524c1894403c3a52aaa1800fd68cd52677971a2862dd1fa55543001f87fee24cef2e3447f885b422a9ce52aaa1800fb1a8a52677971a2827dcb0a55543001f3f125a4cef2e3447f885c3e404b052bf513dcfe585a126a4983127ed29d2a55543001ef7e68a4cef2e344f6596eb4aaa86003d650f4499de5c688ff10b6cbc))) (by decide +kernel)

private theorem block55 : Covered ⟨1536,3072,6144,7680,6144,12288⟩ :=
  checked (unpack 5 0x215a7d7e940992fa80b633f936fcb2f9410b7a7528c2221cff5490126df965f23fc3d94350d2a4719fcfb4d45126df965f23fc39f483acaabc17a4f77e03126df965f26cc496a955782f49e7d2d4a4dbf2cbe47f885c2f734944aabc17a4ed7aa6526df965f251d3321955782f49cffc4028d6aaf5447f885c) (by decide +kernel)

private theorem block56 : Covered ⟨0,3072,7680,9216,6144,12288⟩ :=
  checked (.fork 2 (unpack 3 0x18c000029800000079ba8909339ace712d00000530000000ef627ad267359ce23fc2880000530000000eba3a87267359ce24800000a60000001d07951a4ce6b39c47f885c) (.fork 2 (unpack 3 0x1e4eaf46972604687f7b7439339ace713a79d0fd2f4303bcfc85067267359ce23fc3600000530000000f7d74d3267359ce23fc) (.fork 2 (unpack 2 0x20555ce6964c092882071689339ace713eacdf2d2d690dad017a205267359ce23fc) (unpack 5 0x223ca3be95910d8a88e8bbb93904c4e9429912ecabc817250f6f7db2720989d23fc45014add2c621585116987326a55a9628adff09a57443002158d6ba4ce6b39c511f53054ae886004259b32499cd67388ff10b687165dca57443002101575e4ce6b39c50a640974af5c5b141aca40c99cd67388ff10b957a)))) (by decide +kernel)

private theorem block57 : Covered ⟨0,3072,9216,12288,6144,12288⟩ :=
  checked (.fork 0 (.fork 1 (.fork 2 (unpack 2 0x16800002980000007e9e0ba93698da692400000530000000f5abf4326d31b4d23fc) (unpack 5 0x22cbe29e973705448fc65c7937eadfa9455dc85d2d790ffd18c349126d31b4d23fb434e94252e2e0b5515e6d8b26d31b4d23fc3f0000053000000116f6ed926fd5bf527dfe4dba5f8002fa20c193e4da6369a47f685c3a800005300000010b21f9326d31b4d26c00000a600000020c5d5a64da6369a47f885c)) (.fork 2 (unpack 4 0x198dc152573505d488c5af893b04e18931800005300000010d8851727249c9123fa2d0000053000000109063ad27249c9123fc2400000530000001011664b27245c9223fc) (.fork 1 (.fork 2 (unpack 3 0x1daa109a573505d48d9717d93b04e1893a80000530000001179062727249c9123fa3600000530000001126291127249c9123fc) (unpack 6 0x2375871656d6889c95e85b993be6e02945e6cf74adad11392a5f969277cdc0523fc45c49a5cae6a0ba928e863b27609c3123fa45b69e252f44053925d2ddd27249c9123fa449d46c52f9a02cd245191d27249c91286ffc79a5fe800aa45a92f24e49392247f885c41400005300000011fe7dcb27249c9127e00000a600000023a1a6f64e49392247f885c)) (.fork 0 (.fork 2 (unpack 3 0x1e600002980000008fefc7993a44e9193a800005300000011d1cd3527489d2323fc360000053000000117d461527489d2323fc) (.fork 2 (unpack 3 0x2130000298000000938d64e93a44e9194140000530000001259f2df27489d2323fc3f0000053000000122b5ddd27489d2323fc) (unpack 6 0x8ba858b95e860bd25faf4724eea3a7c50e9be692bd0c17a4b33cf249dd474f88ff10b68da46dffc752fff00052ffe90f2759dd6828b80000a600000025cdb0924eb3bad047f88700000a6000000256b13fe4eb3bad047f8cba45bffded2ffd00152ba898127489d2328700000a600000025135e0e4e913a4647f885b))) (unpack 7 0x1179699f2b9fc2e94ba1bb4c9dff7334a1e59e96573f85d295c94c193bfee6691fe1fcd2a22573f85d292efaca93bfee6691fe32ecedbe3932b9fc2e9481db4bc9dff73349ba62732573f85d28daea6493bfee6691fe2172bf767a))))) (.fork 1 (.fork 2 (unpack 3 0x196e31d65585909a85833bb93cd4d02930cdf5ccac7916d506d55d5275e9a6423fa29e899bcac7916d50009c8f275e9a6423fc) (.fork 0 (unpack 6 0x22fe2e6256070df893bfa2193cbed7e145caaf6cacbe16b5260107b277bdb2823fa43d79f34acbe16b5234d4ff277bdb2823fc437b9d5cac7916d51d2c705275e9a6423fb418e6d04ac7916d51aa11db275e9a6427f47907958f22daa304c8264ebd34c847f885c3bd71b64ac7916d51363aeb275e9a642702fb67958f22daa1dd092e4ebd34c847f885c) (unpack 7 0x111c928f2ada483e49950ff49ecc6b48a06bd6f255b4907c90a6c1d93d98d6911fe2168e7481fd2ada483e4602e0ac9eca6b4c8ff1a76dba45c9349cab0b213522f494f279a9a05287f7c3595616426a40e62fa4f35340a47f880d616495616426a373f27e4f35340a47f874665dd954cc4c3a292ce064f6d33b24e5e456d2ac2c84d44b0762c9e6a68148fe90b957b))) (unpack 9 0x230d6d02567e0b4c95e781593cbeded94424cd34acfc1699290543f2797dbdb23fc403fdbbcacfc169923a52812797dbdb23fc07132f13959f82d32337fdf64f2fb7b647f447c8cdc868c4d31492b3f05a64446324c9e5f6f6c951a2a72567e0b4c84e763393cbeded91fe21736b7bda))) (by decide +kernel)

private theorem block58 : Covered ⟨3072,6144,0,3072,6144,9216⟩ :=
  checked (unpack 3 0x18ac5544520018007eb89d50480060013158aa88a40030010e565880a80060023fb2d000000a4003000fc0000009000c0023fc) (by decide +kernel)

private theorem block59 : Covered ⟨3072,6144,0,1536,9216,10752⟩ :=
  checked (unpack 4 0x1c6082d052001800877dc5605400300138c105a0a4003001173cf100b400300271820b4148006002371dff01740030047f685b362feab8a40030010ebfbbe0a80060023fc) (by decide +kernel)

private theorem block60 : Covered ⟨3072,6144,0,1536,10752,12288⟩ :=
  checked (.fork 1 (.fork 1 (unpack 1 0x0) (.fork 0 (.fork 0 (.fork 2 (unpack 2 0x1e2271a010801e008baa6f305a0018013b2072b821003c01174c9aa0b40030023fc) (.fork 2 (unpack 4 0x1f01fc1410801e008bb0e7605a0018013e607cf8228036011761cec0b40030027d2b34e0468066022ec39d81680060047f485a3d6ddc8821003c01175d6c20b40030023fc) (.fork 0 (.fork 1 (unpack 5 0x1ffe618c11401b008cbe72105b80120140425ed023403301197ce420b70024023fa3fa9d3b822803601197b9c80b70024023fc3f04ab882280360119791500b70024023fc3ffcc318228036011a8a1f60b8801e028084bda04680660235143ec171003c047f47f53a77045006c023512794171003c047f87e09571045006c02350ef98171003c047f911b) (unpack 4 0x1fd4e9dc11401b008bb565c05a0018013fa9d3b82280360118717380b5802a027fd84c404680660230e2e7016b0054047f485b3f04ab8822803601176643e0b40030023fc)) (.fork 1 (unpack 5 0x1fbfdd0010801e008cbe72105b8012013f3346d821003c01197b9c80b70024023fc3e9b1e1021003c0119791500b70024023fc3f7fba0021003c011a8a1f60b8801e027f77b9604380720235143ec171003c047f47e668db0420078023512794171003c047f87d363c2042007802350ef98171003c047f911b) (unpack 3 0x1fbfdd0010801e008bb68b205a0018013f3346d821003c01176acb80b40030023fc3e9b1e1021003c01176643e0b40030023fc))))) (.fork 2 (unpack 1 0x1d8b1f980faca14e8ba64d505a001801) (.fork 1 (.fork 2 (unpack 1 0x1e82ebec0f0024008cba12905b801201) (.fork 0 (unpack 5 0x1f8afaa80fc021008cbe72105b8012013f15f5501f8042011a8a1f60b8801e027e90d15040807e0235143ec171003c047f485b3ecfdb601f804201197b9c80b70024023fc3e4469001f80420119791500b70024023fc) (unpack 4 0x1f5feb3c0f0024008cbe72105b8012013ebfd6781e0048011a8a1f60b8801e023fb3e7feca81e004801197b9c80b70024023fc3e00db581e00480119791500b70024023fc))) (unpack 5 0x1f5feb3c0f0024008bb68b205a0018013f15f5501f804201176d1640b40030023fa3e7feca81e004801176acb80b40030023fc3e00db581e004801176643e0b40030023fc3d05d7d81e004801175d6c20b40030023fc)))) (.fork 2 (unpack 1 0x1d8e82f04f0024008ba64d505a001801) (.fork 2 (unpack 1 0x1e73b1180da729648baeb6105a001801) (.fork 1 (unpack 6 0x1f029b380c62ae768cbdce405b8012013e05367018c55ced1a893ca0b8801e023fb3e4fbd801b005401197ce420b70024027c9f7b003600a80235143ec171003c04f9f6baa0720138046a287d82e2007808fe90b67c3740203600a80232f739016e0048047f911a3dab3228199359b519791500b70024023fc) (unpack 4 0x1f029b380c62ae768bb565c05a0018013e1ba0101b005401176acb80b40030027c3740203600a80230e2e7016b0054047f685a3dab3228199359b5176643e0b40030023fc)))))) (.fork 1 (.fork 2 (unpack 2 0x1e06622c0e9ca58e89a0f770570024013b1636f81f59429d132f0f80ae0048023fc) (.fork 0 (.fork 0 (.fork 1 (unpack 5 0x1f99a36c10801e008ab4133058801e013fa9d3b82280360115682660b1003c027fd84c40468066022ad04cc1620078047f485a3e9b1e1021003c0115610560b1003c023fc3d6ddc8821003c0115531a60b1003c023fc) (unpack 4 0x1f99a36c10801e0089b9fe50570024013fa9d3b8228036011373fca0ae0048023fa3e9b1e1021003c011369a600ae0048023fc3d6ddc8821003c0113557660ae0048023fc)) (unpack 5 0x1f3ff6540f00240089b9fe50570024013e7feca81e00480115682660b1003c027d9fb6c03f0084022ad04cc1620078047f485b3e00db581e0048011369a600ae0048023fc3d05d7d81e00480113557660ae0048023fc)) (unpack 4 0x1ed599140cc9acda89b4d300570024013e05367018c55ced15682660b1003c027b5664503326b36a2ac20ac1620078047f885b3ce762301b4e52c913557660ae0048023fc))) (.fork 2 (unpack 1 0x1d8b1b7c0faca14e879e09e054003001) (.fork 0 (unpack 5 0x1f3ff6540f00240087dc2c70540030013e00db581e0048010fa5b6a0a80060023fc3d05d7d81e0048010f815360a80060023fc3f3346d821003c010fb858e0a80060027f53a77045006c021f70b1c15000c0047f47d363c20420078021f4b6d415000c0047f87adbb910420078021f02a6c15000c0047f911a) (unpack 3 0x1ed599140cc9acda87d2db50540030013dab3228199359b511807220ab0054023fb3ce762301b4e52c90f815360a80060023fc))))) (by decide +kernel)

private theorem block61 : Covered ⟨3072,6144,1536,3072,9216,12288⟩ :=
  checked (.fork 2 (unpack 2 0x1c6082d05200180080178dd048006001362feab8a4003000ff31acc09000c0023fc) (.fork 1 (.fork 1 (unpack 6 0x1ed599140cc9acda860e6ca051003c013e7feca81e0048010c3a5860a20078027e668db0420078021874b0c14400f0047f47c01b6b03c0090021839b2814400f0047f8cba3ce762301b4e52c90be33c00a20078023fc3b1636f81f59429d0b758a00a20078023fc) (unpack 6 0x1ed599140cc9acda8468b5b04e0048013e00db581e00480108d16b609c0090027d363c204200780211a2d6c138012004fc12ae208a00d8042345ad8270024008fe90b4cba3ce762301b4e52c9087d68009c0090023fc3b1636f81f59429d07dd5ac09c0090023fc)) (.fork 2 (unpack 1 0x1d8b1b7c0faca14e809fdc2048006001) (unpack 5 0x1f0cbec24e4fa8a0851912ca4aaa60013db420241b00540102fc13b49000c00279cf7030369ea58a04c68c69200180047f885a3e00db581e00480102fc13a09000c0027c88d2003f00840205f82741200180047f47d363c204200780205f8274120018004fa6c78408400f0041716fc025802a008fed0b47a0bafb03c00900204c68c41200180047f957a)))) (by decide +kernel)

private theorem block62 : Covered ⟨3072,6144,3072,6144,6144,12288⟩ :=
  checked (.fork 0 (.fork 2 (unpack 3 0x18ac554652001800768d430a3972a1113158aa88a4003000ed7a9c20780120023fb2d000000a4003000d8000014600180023fc) (.fork 2 (unpack 3 0x1c6082d2520018007a0110c93c00900138c105a0a4003000f4022180780120023fb362feab8a4003000e6833170600180023fc) (.fork 1 (.fork 1 (unpack 5 0x1f006dac0f0024007f1b9e80420078013e9b1e1021003c00fe373d008400f0027e09571045006c01fc6e7a010801e0047f485a3d05d7d81e004800fd43d4808400f0023fc3b163f301f59429cfb726a808400f0023fc) (unpack 5 0x1f3ff6560f0024007da405483c0090013f3346d821003c00fb480a80780120023fa3e00db5c1e004800fa9276e0780120023fc3d05d7dc1e004800f92e8980780120023fc3b163f301f59429cf6842760780120023fc)) (unpack 5 0x202dc10e51f41c4a82ff22393e829a513fe2d0b4a59a2e7501355f92781d3c123fa3d003a3ca59a2e74fe189d72781d3c123fc3fc2c1cca21c3aa4fff6f3b27d7518127f0166c948006001f524ede4f00240047f47c3d6ca948006001f25d1324f00240047f876cdac3948006001ed084ee4f00240047f911b)))) (.fork 2 (unpack 2 0x1a1344324f03a7827f7df9ea3f7eac01318000049e004800f4b935f475916ca23fa) (.fork 1 (unpack 5 0x1f9ad0364f03a7828516102a4a1663613e3431949f5d4605023cf8f28870ea927a0bafb93c0090020426fca91719b1047f685a3b1d05e49e00480100864374890ce6f23fc37867c2c9e004800fd1a8434838508e23fc) (.fork 0 (unpack 5 0x208d50c6513e20ec85284c2940a8973940372594a06a4821080973d286550c027e8c9f49411688c2073d4d25045a23047f485b3d1aaaa4a08b4461015087f2822d11823fc390174b4a08b4460fd20ee12822d11823fc) (unpack 5 0x217158aa5099a6c888e73f39444292494201717ca1484a490e3ef592852129223fa41280574a0544b9d0bfdd0f289f107623fb3f144944a0544b9d09ebfbb289f107623fc3b2c2964a0544b9d062b76f289f107623fc))))) (by decide +kernel)

private theorem block63 : Covered ⟨3072,6144,6144,12288,6144,12288⟩ :=
  checked (.fork 0 (.fork 1 (.fork 2 (unpack 4 0x1af589f6524f9dd28076bae93f94a53134f58c34a54d3710fe9330727d294d623fa3307cfaca6d52d54f975cdd278b154423fa2e1ebd24a6d52d54f4b935f475916ca23fc) (.fork 1 (unpack 5 0x218268a253349af689fffd193ed2b1814262c094a7cf2c79103b41d2799969423fa3f455fe4a7cf2c790c62d2f2799969423fc394361bca7cf2c7905595f12799969423fc4145d8e4a6d52d5508ea1ad278b154427c84e4094daa5aaa0ad22aa4f162a8847f870e901094daa5aa9fe038b64f162a8847f8cbb) (.fork 0 (unpack 5 0x22d8e67a549e95a48fe6aa293deac621440a4064a93d2b491d8200127bd58c423fc40c6feaca93d2b491917e3327bd58c423fc3a7908cca93d2b4910ffbb727bd58c423fc434a350ca8972bd117162ed27aad7bc280302209512e57a225e156e4f55af7847f873d8e429512e57a216b019a4f55af7847f8cbb) (unpack 6 0x89a7ee295022689a413e6b24fe730e250727d8f2a044d134717b1449fce61c48ff0efd1ed92a044d1345254cbc9fce61c48ff1976d3a446ed674a7b534a51d9af6727ec97ed287fe1f694ea06a1234f7eba4fcb2ec447f6821272694ea06a122d04e9e4fcb2ec447f876b7fc094ea06a121e7947e4fcb2ec447f911b)))) (unpack 9 0x44acf314a9c82ad9238692927d159b0282b697a9539055b23dbf1e24fa2b36047f875e0e0f9539055b22cac3a24fa2b36047f8cbb69d1a73c7fe54e4156c87738f593e8acd812f662584a9c82ad908aa61b27d159b023fc42e59eedf777a)) (.fork 1 (.fork 1 (.fork 2 (unpack 2 0x1b6fc35a5200200081952369408aa3c933000004a4004000fefc93d47efd57f23fc) (.fork 0 (unpack 5 0x22968f3a529b9f4c8ca618e9409eaed143d246aca5373e991778b9b2813d5da23fc412ad2b4a5373e9913f73bd2813d5da23fc3c1d8e54a5373e990d90b712813d5da23fc4298503ca4004001110262528115479280223b69480080021bb8b365022a8f247f876874a4948008002103dfbe5022a8f247f8cbb) (unpack 6 0x8975dac948628d02355a51e50902b1c50907923290c51a045d383b4a12056388ff0f64d0df290c51a04449f054a12056388ff1976d3a449c963ca3194b0119350d5286154bd287eeef0944cc97da2c6017e50c7280847f686fb5d5945c8904a2913f6a5093a85047f4824dae8945c8904a230dc865093a85047f87976ce6945c8904a18151a65093a85047f957b))) (unpack 8 0x226cb0aa531a9ebe8ed38f5940d6b89142176c54a6353d7d19d3f45281ad71223fc3cd5a35ca6353d7d12d617b281ad71223fc65db4e819db5a4a531a9ebe83dbee9940d6b8911fd11f253731a)) (unpack 1 0x0))) (by decide +kernel)

private theorem block64 : Covered ⟨6144,9216,0,12288,6144,12288⟩ :=
  checked (.fork 0 (.fork 1 (.fork 2 (unpack 2 0x1c1104f64c7931e68700000a480090013600000498006001074ae27487c13e223fa) (.fork 1 (.fork 2 (unpack 1 0x1cd0662e4c00300086b6317a4ccc6001) (.fork 1 (.fork 1 (.fork 2 (unpack 1 0x1def2e7e4c0030008c2dafda5a5a1801) (.fork 0 (unpack 6 0x1ef5a2264cb62e9e8c36107a5a5a18013e50339c98f75e1d1a13b4d4b76424027b475dc931eebc3a341d8f296ec848047f885b3e959e2498f161111c5c6b74ba8018027f1fd0693172c5c23c6f9fe97a901804fbd72c7261f187d47866dcd2f4d03008fe8f946797261f187d47864b452f4d03008ff1976003519b) (unpack 3 0x1fff90564ce4b11a8d1a07ca5af218013fbee5bc995f62fd1cce3fd4bacc18027efcced931e4c79a3ca771297ab818047f685b))) (unpack 4 0x1f8aa20a4d4930628b338d3a566630013d47a20c9ab55ae113377bd4aaa860027c64cbe933bcb8d22b4847e95f109004f33de732677971a455f83b52be212008ff10b6cba)) (unpack 2 0x1ff491b64e00af208a2bdfaa503655013dbe69749b7e597d0f5eda749998c0023fa))) (.fork 1 (unpack 4 0x213013864f43ae5a8b3c5389506e584141729d649e665a51145d62b29f3cb1e23fa3f7a362c9e2c55110f5e9e74998cc0523fa3c1c65349e2c55110d187df4949ce0323fc) (.fork 0 (unpack 6 0x22830092508faa728cb4718947c68dc1449adc54a12053851806f1f28e4d1d123fa43c188a4a12750a11512a5b28b9120923fa42ffb504a04551e512c21132900100023fb40fce44ca04551e510da02f2900100023fc3d377b54a04551e50d663a92900100023fc) (unpack 6 0x45984014a05b59ed1ab78a7296f4f802874d3da940b6b3da31f52a652de9f0047f880090bf940b6b3da2bab83652de9f0047f8cbb08ae0a9b94240ac723575c865218a34047f489826149409eaed2309710a529b9f4c47f685955af9409eaed22d0414a529b9f4c47f87e3d11a9409eaed2268c8b6529b9f4c47f919a))))) (unpack 11 0x111cf27f287c13e245f117e4a1f04f88a122f43650f827c48a6f75d943e09f111fe2168f8b2b6b287c13e243e667d4a1f04f888ff1a76dba374761c4a1f04f89074ae27487c13e223fc94dcc6e73741a)) (.fork 1 (.fork 1 (unpack 5 0x21280e524d4ab52c8d7ae52a56083d2941acaa2c99cd673918b0dc94a84c872280bd2859339ace723041d1a94d2925047f885a3df5eac499cd673916d49c74a294adb23fc3a0f551c99cd673914000014a000c0023fc) (.fork 1 (.fork 2 (unpack 1 0x1d4d36864f55af7889af195a4be47f29) (unpack 6 0x45c490bc9f1d64f51d37a7b2a618ac323fb08b1434993f9cc38a3a71afe54089a2647f689eea3593deac622376ed1e549e95a447f68da41b6a4e49ef563111a342012a4f4ad223fc45e32ffc9ecf61111afdcef2a3b4ae228844d4693d9ec2223446076547695c447f8868b67293d56bde230c565e544b95e847f47ffebc393d56bde22da2296544b95e847f911a)) (unpack 7 0x119aacd7281ad712473ab29ca6353d7ca23e84be5035ae248d9c4fe94c6a7af91fe2071930a5035ae248c13c4e94c6a7af91fe32e8ebacee9281ad71244d78c2525f23f948ff233721a))) (unpack 1 0x0))) (by decide +kernel)

private theorem block65 : Covered ⟨9216,12288,0,12288,6144,12288⟩ :=
  checked (.fork 1 (.fork 0 (.fork 1 (.fork 2 (unpack 1 0x1eb5cafa4da6b6988d6a4eaa53225919) (.fork 0 (unpack 4 0x237b45c64ebd34c88e99c16958f22da94562902c9d7a69911d04b794b0fc61b23fc441884149b4c6d351d0556d4b13860023fb418c49849b4c6d351c7143f4ae2c75d23fc) (unpack 6 0x8ef7fb093d94d69a3ecf23e55b4907c47f647a488737e49def6ca11ec0df12b2f85ad28ddf57c93bded9423d0c692565f0b5a47f885b43fd04549def6ca11e1ce4b2b2f85ad23fc45bdaacc9bf56fd51e727914b56848e28642fb0937eadfaa3c4006696680b1647f885b))) (unpack 8 0x468a50e49f4566c11e88bd32a720ab628698f7293e8acd823a2208254e4156c47f885b46d1efda61a4fa2b3608d6a426a532259191fe36edc76eba)) (.fork 1 (.fork 0 (.fork 1 (unpack 6 0x2509ce8a4ee1b9008fc8f3195ce21751488974349dc372011f827bd2b9c42ea23fc47fba8f49cdc736d1fa716b4bb2824023fb47432c449c9272451f5c1194b95830423fa449863049c9272451f37b4b4b7e43b423fc4046b75c9c9272451ecc5bb4b3985cd23fc) (unpack 7 0x2430863a4f2fb7b68fea3f7959f82d311fd22b3e1764f2fb7b68fb655d959f82d311fe236d2b4812071993cbededa3d98b7696730b9a47f8e3b)) (.fork 1 (unpack 8 0x124dc343277fdccd47f945d4ae7f0ba48fe91966bf3277fdccd47f2634cae7f0ba48ff11b695a0965824693b14ec4a3ffbcfa97ea00aa47f695ac88593aceeb423fef25e97d4015647f4944da8b93a44e91a3fbaef297a502b247f4915b4ea93a44e91a3fb3ab6979b82fc47f88beaea693a44e91a3fa1c32978403b447f95fb418e16149d22748d1fb59574b9e42f423fc) (unpack 1 0x0))) (unpack 1 0x0))) (unpack 1 0x0)) (by decide +kernel)

private theorem whole : Covered ⟨0,D,0,D,D/2,D⟩ :=
  (join 0 (join 0 (join 1 (join 0 (join 0 (join 1 (join 1 block0 (join 1 (join 2 block1 (join 0 block2 (join 1 block3 (join 2 block4 (join 0 block5 block6))))) (join 2 block7 (join 0 block8 (join 1 (join 2 block9 (join 0 block10 block11)) (join 2 block12 (join 0 block13 block14))))))) (join 2 (join 0 block15 (join 1 block16 block17)) (join 0 block18 (join 1 (join 1 (join 1 (join 2 block19 block20) (join 2 block21 block22)) (join 1 (join 2 block23 block24) (join 2 block25 block26))) (join 1 (join 2 block27 (join 0 block28 block29)) (join 2 block30 (join 0 block31 block32))))))) (join 1 (join 1 (join 1 block33 (join 2 block34 block35)) (join 1 (join 2 block36 (join 1 block37 block38)) block39)) (join 1 (join 1 block40 block41) (join 2 block42 block43)))) (join 1 (join 1 (join 1 (join 2 block44 (join 1 block45 (join 2 block46 (join 0 block47 block48)))) block49) block50) block51)) (join 1 (join 1 (join 0 (join 0 (join 1 block52 block53) block54) block55) block56) block57)) (join 1 (join 1 (join 2 block58 (join 1 (join 2 block59 block60) block61)) block62) block63)) (join 0 block64 block65))

theorem cert_remaining {k a b g s z1 w1 z2 w2 : ℝ}
    (hk0 : 1 / 2 < k) (hk1 : k ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (habg : a + b + g = 1)
    (hpos : (a = 0 ∧ 0 < b ∧ 0 < g) ∨ (0 < a ∧ 0 < b ∧ 0 < g))
    (hs_a : a ≤ s) (hs_b : b ≤ s) (hs_g : g ≤ s)
    (hz1 : 0 ≤ z1) (hw1 : 0 ≤ w1) (hzw1 : 1 ≤ z1 + w1) (hw1_le : w1 ≤ g)
    (harea1_u : g ≤ w1 * (z1 + g)) (harea1_v : s + b ≤ z1 * (w1 + s + b))
    (hz2 : 0 ≤ z2) (hw2 : 0 ≤ w2) (hzw2 : 1 ≤ z2 + w2) (hz2_le : z2 ≤ b)
    (harea2_u : b ≤ z2 * (w2 + b)) (harea2_v : s + g ≤ w2 * (z2 + s + g))
    (hnot41 : ¬ InAnalytic41 b g)
    (hnot42 : ¬ InAnalytic42 b g k) :
    normK k b g + normK k (b - 1) g + normK k b (g - 1) <
      normK k z1 w1 + normK k z2 w2 := by
  obtain ⟨bp,gp⟩ : 0 < b ∧ 0 < g := hpos.elim And.right And.right
  let p : Data := ⟨k,b,g,s,z1,w1,z2,w2,hk0,bp,gp,by linarith,by linarith,hs_b,hs_g,
    hz1,hw1,hzw1,hw1_le,harea1_u,harea1_v,hz2,hw2,hzw2,hz2_le,harea2_u,harea2_v,hnot41,hnot42⟩
  apply whole p
  constructor <;> dsimp [p,D] <;> norm_num <;> linarith only [ha,hb,hg,habg,hk0,hk1]

end Nandakumar.Part4

namespace Nandakumar.Main

open OMA.S_opg_convex_equipartitions_with_extreme_perimeter Nandakumar Set MeasureTheory
open scoped BigOperators

private lemma fin3_sum_perm {α : Type*} [AddCommMonoid α] (f : Fin 3 → α)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ t : Fin 3, f t) = f i + f j + f k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_three] <;> abel

private lemma half_lt_k_of_cross {B C' : Plane}
    (hcross : cross2 B C' ≠ 0) (hshortC : ‖B - C'‖ ≤ ‖C'‖) :
    1 / 2 < ‖C'‖ / ‖B‖ := by
  have hBpos : 0 < ‖B‖ := by
    apply norm_pos_iff.mpr
    rintro rfl
    simp [cross2] at hcross
  have hcs := cross2_sq_add_inner_sq B C'
  have hcr : 0 < cross2 B C' ^ 2 := sq_pos_of_ne_zero hcross
  have hinn_lt : inner ℝ B C' < ‖B‖ * ‖C'‖ := by
    by_contra h
    have hge : ‖B‖ * ‖C'‖ ≤ inner ℝ B C' := not_lt.mp h
    have hnonneg : 0 ≤ ‖B‖ * ‖C'‖ := mul_nonneg (norm_nonneg B) (norm_nonneg C')
    nlinarith [mul_nonneg (sub_nonneg.mpr hge) (show 0 ≤ inner ℝ B C' + ‖B‖ * ‖C'‖ by linarith)]
  have hsq : ‖B - C'‖ ^ 2 ≤ ‖C'‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (B - C'), norm_nonneg C']) hshortC
  have h2inn : ‖B‖ ^ 2 ≤ 2 * inner ℝ B C' := by
    linarith [inner_from_norms B C', hsq]
  have hlt : ‖B‖ < 2 * ‖C'‖ := by nlinarith
  exact (lt_div_iff₀ hBpos).2 (by linarith)

private lemma exists_fan_any_order
    {C : Set Plane} (hcomp : IsCompact C) (hconv : Convex ℝ C)
    {p : Plane} (hp : p ∈ interior C)
    {q : Fin 3 → Plane} {pieces : Fin 3 → Set Plane}
    (heq : Equipartition C pieces) (hcuts : Cuts C p q pieces)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ (r : Fin 2 → Plane) (newPieces : Fin 3 → Set Plane)
      (a b g s z1 w1 z2 w2 : ℝ),
      Equipartition C newPieces ∧ Cuts C (q i) r newPieces ∧
      p - q i = b • (q j - q i) + g • (q k - q i) ∧
      (∑ t : Fin 2, dist (q i) (r t)) =
        ‖z1 • (q j - q i) + w1 • (q k - q i)‖ + ‖z2 • (q j - q i) + w2 • (q k - q i)‖ ∧
      FanBounds (q j - q i) (q k - q i) a b g s z1 w1 z2 w2 := by
  obtain ⟨hnoncol, hfan⟩ := Part2.exists_fan_for_origin hcomp hconv hp heq hcuts
  rcases lt_or_gt_of_ne (hnoncol i j k hij hik hjk) with hlt | hgt
  · have hpos : 0 < cross2 (q k - q i) (q j - q i) := by
      rw [cross2_antisymm]; linarith
    obtain ⟨r, newPieces, a, b, g, s, z1, w1, z2, w2, hneq, hncuts, hp_eq, hr0, hr1, hfb⟩ :=
      hfan i k j hik hij hjk.symm hpos
    refine ⟨r, newPieces, a, g, b, s, w2, z2, w1, z1, hneq, hncuts, ?_, ?_, hfb.swap⟩
    · rw [hp_eq, add_comm]
    · rw [Fin.sum_univ_two, dist_comm (q i) (r 0), dist_comm (q i) (r 1),
        dist_eq_norm, dist_eq_norm, hr0, hr1, add_comm (z1 • _), add_comm (z2 • _), add_comm]
  · obtain ⟨r, newPieces, a, b, g, s, z1, w1, z2, w2, hneq, hncuts, hp_eq, hr0, hr1, hfb⟩ :=
      hfan i j k hij hik hjk hgt
    refine ⟨r, newPieces, a, b, g, s, z1, w1, z2, w2, hneq, hncuts, hp_eq, ?_, hfb⟩
    rw [Fin.sum_univ_two, dist_comm (q i) (r 0), dist_comm (q i) (r 1),
      dist_eq_norm, dist_eq_norm, hr0, hr1]

private lemma bary_unique {B C' : Plane} (hcross : cross2 B C' ≠ 0)
    {b g b' g' : ℝ} (h : b • B + g • C' = b' • B + g' • C') :
    b = b' ∧ g = g' := by
  have h1 : cross2 (b • B + g • C') C' = cross2 (b' • B + g' • C') C' := by rw [h]
  simp only [cross2_add_left, cross2_smul_left, cross2_self, mul_zero, add_zero] at h1
  have hb : b = b' := mul_right_cancel₀ hcross h1
  have h2 : cross2 B (b • B + g • C') = cross2 B (b' • B + g' • C') := by rw [h]
  simp only [cross2_add_right, cross2_smul_right, cross2_self, mul_zero, zero_add] at h2
  exact ⟨hb, mul_right_cancel₀ hcross h2⟩

private lemma bary_perm {p : Plane} {q : Fin 3 → Plane}
    (hnoncol : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → cross2 (q j - q i) (q k - q i) ≠ 0)
    {a0 b0 g0 : ℝ} (hsum0 : a0 + b0 + g0 = 1)
    (hp0 : p - q 0 = b0 • (q 1 - q 0) + g0 • (q 2 - q 0))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {a b g : ℝ} (hsum : a + b + g = 1)
    (hp : p - q i = b • (q j - q i) + g • (q k - q i)) :
    a = ![a0, b0, g0] i ∧ b = ![a0, b0, g0] j ∧ g = ![a0, b0, g0] k := by
  have hlin : p - q i = (![a0, b0, g0] j) • (q j - q i) + (![a0, b0, g0] k) • (q k - q i) := by
    have hp_full : p = a0 • q 0 + b0 • q 1 + g0 • q 2 := by
      have : a0 = 1 - b0 - g0 := by linarith
      rw [this]
      calc p = q 0 + (p - q 0) := by abel
        _ = q 0 + (b0 • (q 1 - q 0) + g0 • (q 2 - q 0)) := by rw [hp0]
        _ = (1 - b0 - g0) • q 0 + b0 • q 1 + g0 • q 2 := by module
    have h1 : ![a0, b0, g0] i + ![a0, b0, g0] j + ![a0, b0, g0] k = 1 := by
      rw [← fin3_sum_perm ![a0, b0, g0] hij hik hjk, Fin.sum_univ_three]
      simpa using hsum0
    have h2 : ![a0, b0, g0] i • q i + ![a0, b0, g0] j • q j + ![a0, b0, g0] k • q k = p := by
      rw [← fin3_sum_perm (fun t => ![a0, b0, g0] t • q t) hij hik hjk, Fin.sum_univ_three, hp_full]
      simp
    have hcoeff : ![a0, b0, g0] i = 1 - ![a0, b0, g0] j - ![a0, b0, g0] k := by linarith
    rw [← h2, hcoeff]
    module
  obtain ⟨hb, hg⟩ := bary_unique (hnoncol i j k hij hik hjk) (hp.symm.trans hlin)
  have ha_sum : ![a0, b0, g0] i + ![a0, b0, g0] j + ![a0, b0, g0] k = 1 := by
    rw [← fin3_sum_perm ![a0, b0, g0] hij hik hjk, Fin.sum_univ_three]
    simpa using hsum0
  exact ⟨by linarith, hb, hg⟩

private lemma solve_from_shortest_pos
    {C : Set Plane} (hcomp : IsCompact C) (hconv : Convex ℝ C)
    {p : Plane} (hp : p ∈ interior C)
    {q : Fin 3 → Plane} {pieces : Fin 3 → Set Plane}
    (heq : Equipartition C pieces) (hcuts : Cuts C p q pieces)
    {a0 b0 g0 : ℝ} (hsum0 : a0 + b0 + g0 = 1)
    (hp0 : p - q 0 = b0 • (q 1 - q 0) + g0 • (q 2 - q 0))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hshortC : dist (q j) (q k) ≤ dist (q i) (q k))
    (hCB : dist (q i) (q k) ≤ dist (q i) (q j))
    (hpos_lam : (![a0, b0, g0] i = 0 ∧ 0 < ![a0, b0, g0] j ∧ 0 < ![a0, b0, g0] k) ∨
      (0 < ![a0, b0, g0] i ∧ 0 < ![a0, b0, g0] j ∧ 0 < ![a0, b0, g0] k)) :
    ∃ (i' : Fin 3) (r : Fin 2 → Plane) (newPieces : Fin 3 → Set Plane),
      Equipartition C newPieces ∧ Cuts C (q i') r newPieces ∧
        perimeterSum pieces < perimeterSum newPieces := by
  obtain ⟨hnoncol, _⟩ := Part2.exists_fan_for_origin hcomp hconv hp heq hcuts
  obtain ⟨r, newPieces, a, b, g, s, z1, w1, z2, w2, hneq, hncuts, hp_eq, hr_sum, hfb⟩ :=
    exists_fan_any_order hcomp hconv hp heq hcuts hij hik hjk
  obtain ⟨ha_eq, hb_eq, hg_eq⟩ := bary_perm hnoncol hsum0 hp0 hij hik hjk hfb.habg hp_eq
  have hpos : (a = 0 ∧ 0 < b ∧ 0 < g) ∨ (0 < a ∧ 0 < b ∧ 0 < g) := by
    rw [ha_eq, hb_eq, hg_eq]; exact hpos_lam
  let B := q j - q i
  let C' := q k - q i
  have hcross : cross2 B C' ≠ 0 := hnoncol i j k hij hik hjk
  have hBC_norm : ‖B - C'‖ ≤ ‖C'‖ := by
    have h1 : B - C' = q j - q k := by dsimp [B, C']; abel
    rw [h1, ← dist_eq_norm, ← dist_eq_norm, dist_comm (q k) (q i)]
    exact hshortC
  have hCB_norm : ‖C'‖ ≤ ‖B‖ := by
    dsimp [B, C']
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm (q k) (q i), dist_comm (q j) (q i)]
    exact hCB
  have hBpos : 0 < ‖B‖ := by
    apply norm_pos_iff.mpr
    rintro h0
    have : cross2 B C' = 0 := by rw [h0]; simp [cross2]
    exact hcross this
  let kv := ‖C'‖ / ‖B‖
  have hk0 : 1 / 2 < kv := half_lt_k_of_cross hcross hBC_norm
  have hk1 : kv ≤ 1 := (div_le_one hBpos).2 hCB_norm
  have hred : normK kv b g + normK kv (b - 1) g + normK kv b (g - 1) <
      normK kv z1 w1 + normK kv z2 w2 := by
    by_cases h41 : InAnalytic41 b g
    · have ha1 := Part3.analytic_41 hk0 hk1 h41
      have hc1 := Part3.normK_eq2_cut1 hk0 hk1 (by linarith [hfb.ha, hfb.habg]) hfb.hb hfb.hg
        (by linarith [hfb.hs_a, hfb.habg]) hfb.hs_b hfb.hs_g
        hfb.hz1 hfb.hw1 hfb.hzw1 hfb.hw1_le hfb.harea1_u hfb.harea1_v
      have hc2 := Part3.normK_eq2_cut2 hk0 hk1 (by linarith [hfb.ha, hfb.habg]) hfb.hb hfb.hg
        (by linarith [hfb.hs_a, hfb.habg]) hfb.hs_b hfb.hs_g
        hfb.hz2 hfb.hw2 hfb.hzw2 hfb.hz2_le hfb.harea2_u hfb.harea2_v
      linarith
    · by_cases h42 : InAnalytic42 b g kv
      · have ha2 := Part3.analytic_42 hk0 hk1 h42
        have hc1 := Part3.normK_eq2_cut1 hk0 hk1 (by linarith [hfb.ha, hfb.habg]) hfb.hb hfb.hg
          (by linarith [hfb.hs_a, hfb.habg]) hfb.hs_b hfb.hs_g
          hfb.hz1 hfb.hw1 hfb.hzw1 hfb.hw1_le hfb.harea1_u hfb.harea1_v
        have hc2 := Part3.normK_eq2_cut2 hk0 hk1 (by linarith [hfb.ha, hfb.habg]) hfb.hb hfb.hg
          (by linarith [hfb.hs_a, hfb.habg]) hfb.hs_b hfb.hs_g
          hfb.hz2 hfb.hw2 hfb.hzw2 hfb.hz2_le hfb.harea2_u hfb.harea2_v
        linarith
      · exact Part4.cert_remaining hk0 hk1 hfb.ha hfb.hb hfb.hg hfb.habg hpos
          hfb.hs_a hfb.hs_b hfb.hs_g
          hfb.hz1 hfb.hw1 hfb.hzw1 hfb.hw1_le hfb.harea1_u hfb.harea1_v
          hfb.hz2 hfb.hw2 hfb.hzw2 hfb.hz2_le hfb.harea2_u hfb.harea2_v h41 h42
  have hmet := Part3.metric_reduction_general hcross hBC_norm hCB_norm hfb hred
  have hdist : (∑ t : Fin 3, dist p (q t)) < (∑ t : Fin 2, dist (q i) (r t)) := by
    rw [fin3_sum_perm (fun t => dist p (q t)) hij hik hjk, hr_sum]
    have hd1 : dist p (q i) = ‖b • B + g • C'‖ := by rw [dist_eq_norm, hp_eq]
    have hd2 : dist p (q j) = ‖b • B + g • C' - B‖ := by
      rw [dist_eq_norm]
      congr 1
      calc p - q j = (p - q i) - (q j - q i) := by abel
        _ = b • B + g • C' - B := by rw [hp_eq]
    have hd3 : dist p (q k) = ‖b • B + g • C' - C'‖ := by
      rw [dist_eq_norm]
      congr 1
      calc p - q k = (p - q i) - (q k - q i) := by abel
        _ = b • B + g • C' - C' := by rw [hp_eq]
    rw [hd1, hd2, hd3]
    exact hmet
  exact ⟨i, r, newPieces, hneq, hncuts,
    Part1.perimeterSum_lt_of_cutSum_lt hcomp hconv hp heq hcuts (hcuts.2.1 i).1 hneq hncuts hdist⟩

private lemma solve_from_T_nonshortest
    {C : Set Plane} (hcomp : IsCompact C) (hconv : Convex ℝ C)
    {p : Plane} (hp : p ∈ interior C)
    {q : Fin 3 → Plane} {pieces : Fin 3 → Set Plane}
    (heq : Equipartition C pieces) (hcuts : Cuts C p q pieces)
    {a0 b0 g0 : ℝ} (hsum0 : a0 + b0 + g0 = 1)
    (hp0 : p - q 0 = b0 • (q 1 - q 0) + g0 • (q 2 - q 0))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hB_lt : dist (q j) (q k) < dist (q i) (q j))
    (hC_le : dist (q j) (q k) ≤ dist (q i) (q k))
    (hlam_i : 0 < ![a0, b0, g0] i) (hlam_j : 0 < ![a0, b0, g0] j)
    (hlam_k : ![a0, b0, g0] k = 0) :
    ∃ (i' : Fin 3) (r : Fin 2 → Plane) (newPieces : Fin 3 → Set Plane),
      Equipartition C newPieces ∧ Cuts C (q i') r newPieces ∧
        perimeterSum pieces < perimeterSum newPieces := by
  obtain ⟨hnoncol, _⟩ := Part2.exists_fan_for_origin hcomp hconv hp heq hcuts
  obtain ⟨r, newPieces, a, b, g, s, z1, w1, z2, w2, hneq, hncuts, hp_eq, hr_sum, hfb⟩ :=
    exists_fan_any_order hcomp hconv hp heq hcuts hij hik hjk
  obtain ⟨ha_eq, hb_eq, hg_eq⟩ := bary_perm hnoncol hsum0 hp0 hij hik hjk hfb.habg hp_eq
  have hb0 : 0 < b := by rw [hb_eq]; exact hlam_j
  have hb1 : b < 1 := hfb.hb_lt
  have hg0 : g = 0 := by rw [hg_eq]; exact hlam_k
  have _ := ha_eq; have _ := hlam_i
  let B := q j - q i
  let C' := q k - q i
  have hB_norm : ‖B - C'‖ < ‖B‖ := by
    have h1 : B - C' = q j - q k := by dsimp [B, C']; abel
    rw [h1, ← dist_eq_norm, ← dist_eq_norm, dist_comm (q j) (q i)]
    exact hB_lt
  have hC_norm : ‖B - C'‖ ≤ ‖C'‖ := by
    have h1 : B - C' = q j - q k := by dsimp [B, C']; abel
    rw [h1, ← dist_eq_norm, ← dist_eq_norm, dist_comm (q k) (q i)]
    exact hC_le
  have hw1_zero : w1 = 0 := le_antisymm (by linarith [hfb.hw1_le, hg0]) hfb.hw1
  have hz1_ge : 1 ≤ z1 := by linarith [hfb.hzw1, hw1_zero]
  have hcut1 : ‖b • B‖ + ‖b • B - B‖ ≤ ‖z1 • B + w1 • C'‖ := by
    rw [hw1_zero, zero_smul, add_zero]
    have hsub : b • B - B = (-(1 - b)) • B := by module
    rw [hsub, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hb0.le,
      Real.norm_of_nonpos (by linarith), neg_neg, Real.norm_of_nonneg hfb.hz1]
    nlinarith [norm_nonneg B]
  have hcut2 : ‖C' - b • B‖ < ‖z2 • B + w2 • C'‖ := by
    apply Part3.eq2_bound_strict hB_norm hC_norm hb0 hb1 hfb.hs_b
      hfb.hz2 hfb.hw2 hfb.hzw2 hfb.hz2_le hfb.harea2_u
    simpa [hg0] using hfb.harea2_v
  have hdist : (∑ t : Fin 3, dist p (q t)) < (∑ t : Fin 2, dist (q i) (r t)) := by
    rw [fin3_sum_perm (fun t => dist p (q t)) hij hik hjk, hr_sum]
    have hp_b : p - q i = b • B := by rw [hp_eq, hg0, zero_smul, add_zero]
    have hd1 : dist p (q i) = ‖b • B‖ := by rw [dist_eq_norm, hp_b]
    have hd2 : dist p (q j) = ‖b • B - B‖ := by
      rw [dist_eq_norm]
      congr 1
      calc p - q j = (p - q i) - (q j - q i) := by abel
        _ = b • B - B := by rw [hp_b]
    have hd3 : dist p (q k) = ‖C' - b • B‖ := by
      rw [dist_comm, dist_eq_norm]
      congr 1
      calc q k - p = (q k - q i) - (p - q i) := by abel
        _ = C' - b • B := by rw [hp_b]
    rw [hd1, hd2, hd3]
    linarith
  exact ⟨i, r, newPieces, hneq, hncuts,
    Part1.perimeterSum_lt_of_cutSum_lt hcomp hconv hp heq hcuts (hcuts.2.1 i).1 hneq hncuts hdist⟩

private lemma solve_T_case
    {C : Set Plane} (hcomp : IsCompact C) (hconv : Convex ℝ C)
    {p : Plane} (hp : p ∈ interior C)
    {q : Fin 3 → Plane} {pieces : Fin 3 → Set Plane}
    (heq : Equipartition C pieces) (hcuts : Cuts C p q pieces)
    {a0 b0 g0 : ℝ} (hsum0 : a0 + b0 + g0 = 1)
    (hp0 : p - q 0 = b0 • (q 1 - q 0) + g0 • (q 2 - q 0))
    {i0 j0 k0 : Fin 3} (hij : i0 ≠ j0) (hik : i0 ≠ k0) (hjk : j0 ≠ k0)
    (hzi : ![a0, b0, g0] i0 = 0)
    (hpj : 0 < ![a0, b0, g0] j0) (hpk : 0 < ![a0, b0, g0] k0) :
    ∃ (i' : Fin 3) (r : Fin 2 → Plane) (newPieces : Fin 3 → Set Plane),
      Equipartition C newPieces ∧ Cuts C (q i') r newPieces ∧
        perimeterSum pieces < perimeterSum newPieces := by
  by_cases hshort : dist (q j0) (q k0) ≤ dist (q i0) (q j0) ∧
      dist (q j0) (q k0) ≤ dist (q i0) (q k0)
  · rcases le_total (dist (q i0) (q k0)) (dist (q i0) (q j0)) with hle | hle
    · exact solve_from_shortest_pos hcomp hconv hp heq hcuts hsum0 hp0 hij hik hjk
        hshort.2 hle (Or.inl ⟨hzi, hpj, hpk⟩)
    · exact solve_from_shortest_pos hcomp hconv hp heq hcuts hsum0 hp0 hik hij hjk.symm
        (by rw [dist_comm (q k0) (q j0)]; exact hshort.1) hle (Or.inl ⟨hzi, hpk, hpj⟩)
  · push Not at hshort
    rcases le_total (dist (q j0) (q i0)) (dist (q k0) (q i0)) with hle | hle
    · have hlt : dist (q j0) (q i0) < dist (q k0) (q j0) := by
        rw [dist_comm (q j0) (q i0), dist_comm (q k0) (q j0)]
        by_cases h1 : dist (q j0) (q k0) ≤ dist (q i0) (q j0)
        · have h2 := hshort h1
          rw [dist_comm (q j0) (q i0), dist_comm (q k0) (q i0)] at hle
          linarith
        · exact lt_of_not_ge h1
      exact solve_from_T_nonshortest hcomp hconv hp heq hcuts hsum0 hp0
        hjk.symm hik.symm hij.symm hlt hle hpk hpj hzi
    · have hlt : dist (q k0) (q i0) < dist (q j0) (q k0) := by
        rw [dist_comm (q k0) (q i0)]
        by_cases h1 : dist (q j0) (q k0) ≤ dist (q i0) (q j0)
        · exact hshort h1
        · have h1' := lt_of_not_ge h1
          rw [dist_comm (q j0) (q i0), dist_comm (q k0) (q i0)] at hle
          linarith
      exact solve_from_T_nonshortest hcomp hconv hp heq hcuts hsum0 hp0
        hjk hij.symm hik.symm hlt hle hpj hpk hzi

theorem main_proof :
    ∀ (C : Set Plane), IsCompact C → Convex ℝ C →
      ∀ p ∈ interior C, ∀ (q : Fin 3 → Plane) (pieces : Fin 3 → Set Plane),
        Equipartition C pieces → Cuts C p q pieces →
          ∃ (i : Fin 3) (r : Fin 2 → Plane) (newPieces : Fin 3 → Set Plane),
            Equipartition C newPieces ∧ Cuts C (q i) r newPieces ∧
              perimeterSum pieces < perimeterSum newPieces := by
  intro C hcomp hconv p hp q pieces heq hcuts
  obtain ⟨_, _, a0, b0, g0, _, _, _, _, _, _, _, hp0, _, hfb0⟩ :=
    exists_fan_any_order hcomp hconv hp heq hcuts
      (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
  have hsum0 := hfb0.habg
  rcases eq_or_lt_of_le hfb0.ha with ha0 | ha_pos
  · have hb_pos : 0 < b0 := by linarith [hfb0.hg_lt]
    have hg_pos : 0 < g0 := by linarith [hfb0.hb_lt]
    exact solve_T_case hcomp hconv hp heq hcuts hsum0 hp0
      (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
      (by simpa using ha0.symm) (by simpa using hb_pos) (by simpa using hg_pos)
  · rcases eq_or_lt_of_le hfb0.hb with hb0 | hb_pos
    · have hg_pos : 0 < g0 := by linarith [hfb0.ha_lt]
      exact solve_T_case hcomp hconv hp heq hcuts hsum0 hp0
        (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)
        (by simpa using hb0.symm) (by simpa using ha_pos) (by simpa using hg_pos)
    · rcases eq_or_lt_of_le hfb0.hg with hg0 | hg_pos
      · exact solve_T_case hcomp hconv hp heq hcuts hsum0 hp0
          (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1)
          (by simpa using hg0.symm) (by simpa using ha_pos) (by simpa using hb_pos)
      · -- Case Y: all three barycentric coordinates are strictly positive.
        have hlam_pos : ∀ t : Fin 3, 0 < ![a0, b0, g0] t := by
          intro t; fin_cases t <;> simp [ha_pos, hb_pos, hg_pos]
        have hY : ∀ i j k : Fin 3,
            (![a0, b0, g0] i = 0 ∧ 0 < ![a0, b0, g0] j ∧ 0 < ![a0, b0, g0] k) ∨
            (0 < ![a0, b0, g0] i ∧ 0 < ![a0, b0, g0] j ∧ 0 < ![a0, b0, g0] k) :=
          fun i j k => Or.inr ⟨hlam_pos i, hlam_pos j, hlam_pos k⟩
        by_cases h12 : dist (q 1) (q 2) ≤ dist (q 0) (q 1) ∧ dist (q 1) (q 2) ≤ dist (q 0) (q 2)
        · rcases le_total (dist (q 0) (q 2)) (dist (q 0) (q 1)) with hle | hle
          · exact solve_from_shortest_pos hcomp hconv hp heq hcuts hsum0 hp0
              (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
              h12.2 hle (hY 0 1 2)
          · exact solve_from_shortest_pos hcomp hconv hp heq hcuts hsum0 hp0
              (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1)
              (by rw [dist_comm (q 2) (q 1)]; exact h12.1) hle (hY 0 2 1)
        · by_cases h02 : dist (q 0) (q 2) ≤ dist (q 1) (q 0) ∧ dist (q 0) (q 2) ≤ dist (q 1) (q 2)
          · rcases le_total (dist (q 1) (q 2)) (dist (q 1) (q 0)) with hle | hle
            · exact solve_from_shortest_pos hcomp hconv hp heq hcuts hsum0 hp0
                (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)
                h02.2 hle (hY 1 0 2)
            · exact solve_from_shortest_pos hcomp hconv hp heq hcuts hsum0 hp0
                (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0)
                (by rw [dist_comm (q 2) (q 0)]; exact h02.1) hle (hY 1 2 0)
          · have h01a : dist (q 0) (q 1) ≤ dist (q 2) (q 0) := by
              rw [dist_comm (q 2) (q 0)]
              by_contra hlt
              have hlt' := lt_of_not_ge hlt
              have : dist (q 0) (q 2) ≤ dist (q 1) (q 2) := by
                by_contra hlt2
                have hlt2' := lt_of_not_ge hlt2
                exact h12 ⟨by linarith [dist_comm (q 1) (q 2)], hlt2'.le⟩
              exact h02 ⟨by rw [dist_comm (q 1) (q 0)]; exact hlt'.le, this⟩
            have h01b : dist (q 0) (q 1) ≤ dist (q 2) (q 1) := by
              rw [dist_comm (q 2) (q 1)]
              by_contra hlt
              have hlt' := lt_of_not_ge hlt
              have : dist (q 1) (q 2) ≤ dist (q 0) (q 2) := by
                by_contra hlt2
                have hlt2' := lt_of_not_ge hlt2
                exact h02 ⟨by rw [dist_comm (q 1) (q 0)]; linarith, hlt2'.le⟩
              exact h12 ⟨hlt'.le, this⟩
            rcases le_total (dist (q 2) (q 1)) (dist (q 2) (q 0)) with hle | hle
            · exact solve_from_shortest_pos hcomp hconv hp heq hcuts hsum0 hp0
                (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1)
                h01b hle (hY 2 0 1)
            · exact solve_from_shortest_pos hcomp hconv hp heq hcuts hsum0 hp0
                (by decide : (2 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 0)
                (by rw [dist_comm (q 1) (q 0)]; exact h01a) hle (hY 2 1 0)

end Nandakumar.Main

theorem OMA.solution :
    type_of% @OMA.S_opg_convex_equipartitions_with_extreme_perimeter.main :=
  Nandakumar.Main.main_proof
