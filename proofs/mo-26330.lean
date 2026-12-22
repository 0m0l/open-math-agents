/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @Dugongue (upstream commit 8f374ee4a1fd2db472110fa9b7540a79d02641dd).
Proof from @apullin (PR #213445, commit a3be870695ef5830cb8004c1fcb9ca704f8d9757).
Source: https://github.com/apullin/open-math-agents/blob/a3be870695ef5830cb8004c1fcb9ca704f8d9757/proofs/mo-26330.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_26330

-- Problem: Dissecting trapezoids into triangles of equal area
-- Upstream: formal-conjectures statements/mo-26330.lean (OMA.S_mo_26330.main)
-- Credit: @apullin

/-!
A counterexample with 8024 equal-area triangles. We first give the geometry used to
refine 12 triangles of integer weights. The bottom width of the unscaled trapezoid
is a root of the monic integer polynomial below; its top width is 8024 minus that
root. Exact polynomial arithmetic certifies the areas and separating lines.
The polynomial is irreducible modulo 5, and its logarithmic derivative certifies a
complex root to the right of 8024. The corresponding side ratio has negative real part.
-/

open MeasureTheory Polynomial Set
open scoped ENNReal Pointwise

namespace OMA.S_mo_26330.Helpers

abbrev Plane := EuclideanSpace ℝ (Fin 2)

@[simp] theorem pt_apply_zero (x y : ℝ) : pt x y 0 = x := by
  simp [pt]

@[simp] theorem pt_apply_one (x y : ℝ) : pt x y 1 = y := by
  simp [pt]

theorem pt_coordinates (p : Plane) : pt (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> simp

theorem interior_T_nonempty (r : ℝ) : (interior (T r)).Nonempty := by
  let U : Set Plane := {p | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1}
  have hU : IsOpen U := by
    have h0 : Continuous (fun p : Plane => p 0) := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous (fun p : Plane => p 1) := PiLp.continuous_apply 2 _ 1
    exact (isOpen_lt continuous_const h0).inter <|
      (isOpen_lt continuous_const h1).inter (isOpen_lt (h0.add h1) continuous_const)
  have hUT : U ⊆ T r := by
    intro p hp
    change 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1 at hp
    unfold T
    refine mem_convexHull_of_exists_fintype
      (![1 - p 0 - p 1, p 0, p 1] : Fin 3 → ℝ)
      (![pt 0 0, pt 1 0, pt 0 1] : Fin 3 → Plane) ?_ ?_ ?_ ?_
    · intro i
      fin_cases i <;> simp <;> linarith [hp.1, hp.2.1, hp.2.2]
    · simp [Fin.sum_univ_three]; ring
    · intro i
      fin_cases i <;> simp
    · ext i
      fin_cases i <;> simp [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply]
  refine ⟨pt (1/4) (1/4), interior_maximal hUT hU ?_⟩
  norm_num [U]

theorem volume_T_lt_top (r : ℝ) : volume (T r) < ⊤ := by
  unfold T
  exact (Set.Finite.isCompact_convexHull ℝ (by simp)).measure_lt_top

theorem volume_interior_of_convex {S : Set Plane} (hS : Convex ℝ S) :
    volume (interior S) = volume S := by
  have hdiff : volume (S \ interior S) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left subset_closure) (hS.addHaar_frontier volume)
  simpa [hdiff, inter_eq_right.mpr interior_subset] using
    (measure_sdiff_add_inter (μ := volume) S (isOpen_interior (s := S)).measurableSet)

theorem volume_iUnion_of_convex {ι : Type*} [Fintype ι] {f : ι → Set Plane}
    (hc : ∀ i, Convex ℝ (f i)) (hd : Pairwise fun i j => Disjoint (interior (f i)) (interior (f j))) :
    volume (⋃ i, f i) = ∑ i, volume (f i) := by
  have hsub : (⋃ i, interior (f i)) ⊆ ⋃ i, f i :=
    iUnion_mono fun _ => interior_subset
  have hnull : volume ((⋃ i, f i) \ ⋃ i, interior (f i)) = 0 := by
    refine measure_mono_null ?_ (measure_iUnion_null fun i =>
      (hc i).addHaar_frontier volume)
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp.1
    exact mem_iUnion.mpr ⟨i, subset_closure hi, fun h => hp.2 (mem_iUnion.mpr ⟨i, h⟩)⟩
  have ho : IsOpen (⋃ i, interior (f i)) := isOpen_iUnion fun _ => isOpen_interior
  have hmass := measure_sdiff_add_inter (μ := volume) (⋃ i, f i) ho.measurableSet
  rw [hnull, zero_add, inter_eq_right.mpr hsub] at hmass
  rw [← hmass, measure_iUnion hd (fun _ => isOpen_interior.measurableSet), tsum_fintype]
  simp only [volume_interior_of_convex (hc _)]

theorem T_eq_strip {r : ℝ} (hr : 0 ≤ r) :
    T r = {p : Plane | p 1 ∈ Icc (0 : ℝ) 1 ∧ p 0 ∈ Icc 0 (1 + (r-1) * p 1)} := by
  let S : Set Plane := {p : Plane | p 1 ∈ Icc (0 : ℝ) 1 ∧ p 0 ∈ Icc 0 (1 + (r-1) * p 1)}
  change T r = S
  have hs : Convex ℝ S := by
    intro p hp q hq a b ha hb hab
    change (0 ≤ p 1 ∧ p 1 ≤ 1) ∧ (0 ≤ p 0 ∧ p 0 ≤ 1 + (r-1)*p 1) at hp
    change (0 ≤ q 1 ∧ q 1 ≤ 1) ∧ (0 ≤ q 0 ∧ q 0 ≤ 1 + (r-1)*q 1) at hq
    change (0 ≤ a*p 1+b*q 1 ∧ a*p 1+b*q 1 ≤ 1) ∧
      (0 ≤ a*p 0+b*q 0 ∧ a*p 0+b*q 0 ≤ 1+(r-1)*(a*p 1+b*q 1))
    refine ⟨⟨add_nonneg (mul_nonneg ha hp.1.1) (mul_nonneg hb hq.1.1), ?_⟩,
      ⟨add_nonneg (mul_nonneg ha hp.2.1) (mul_nonneg hb hq.2.1), ?_⟩⟩
    · linarith [mul_le_mul_of_nonneg_left hp.1.2 ha, mul_le_mul_of_nonneg_left hq.1.2 hb]
    · linarith [mul_le_mul_of_nonneg_left hp.2.2 ha, mul_le_mul_of_nonneg_left hq.2.2 hb]
  have hverts : ({pt 0 0, pt 1 0, pt 0 1, pt r 1} : Set Plane) ⊆ S := by
    simp [S, insert_subset_iff, hr]
  refine (convexHull_min hverts hs).antisymm ?_
  intro p hp
  rcases hp with ⟨⟨hy0,hy1⟩,⟨hx0,hx1⟩⟩
  let w : ℝ := 1 + (r - 1) * p 1
  let t : ℝ := p 0 / w
  have hw : 0 ≤ w := hx0.trans hx1
  have ht0 : 0 ≤ t := div_nonneg hx0 hw
  have ht1 : t ≤ 1 := by
    obtain hw | hw := hw.eq_or_lt
    · simp [t, ← hw]
    · exact (div_le_one hw).mpr hx1
  have ht : t*w = p 0 := by
    obtain hw | hw := hw.eq_or_lt
    · rw [← hw, mul_zero]
      exact (le_antisymm (hx1.trans_eq hw.symm) hx0).symm
    · exact div_mul_cancel₀ _ hw.ne'
  refine mem_convexHull_of_exists_fintype
    (![(1-p 1)*(1-t), (1-p 1)*t, p 1*(1-t), p 1*t] : Fin 4 → ℝ)
    (![pt 0 0, pt 1 0, pt 0 1, pt r 1] : Fin 4 → Plane) ?_ ?_ ?_ ?_
  · intro i
    have h0 : 0 ≤ 1 - p 1 := sub_nonneg.mpr hy1
    have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    fin_cases i <;> simp <;> positivity
  · simp [Fin.sum_univ_four]; ring
  · intro i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply]
    · dsimp [w] at ht
      linear_combination ht
    · ring

theorem volume_T {r : ℝ} (hr : 0 ≤ r) :
    volume (T r) = ENNReal.ofReal ((1+r)/2) := by
  let w : ℝ → ℝ := fun y => 1 + (r-1)*y
  let S : Set (ℝ × ℝ) := {p | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 (w p.1)}
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hS : MeasurableSet S := by
    refine ((measurableSet_Icc.preimage continuous_fst.measurable).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (hw.comp continuous_fst).measurable)))
  let e : Plane → ℝ × ℝ := fun p => (p 1, p 0)
  have he : MeasurePreserving e := by
    exact Measure.measurePreserving_swap.comp <|
      (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hpre : e ⁻¹' S = T r := (T_eq_strip hr).symm
  rw [← hpre, he.measure_preimage hS.nullMeasurableSet]
  change (volume.prod volume) S = _
  rw [Measure.prod_apply hS]
  have hcut (y : ℝ) : (volume : Measure ℝ) (Prod.mk y ⁻¹' S) =
      (Icc (0 : ℝ) 1).indicator (fun y => ENNReal.ofReal (w y)) y := by
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hy]
      have : Prod.mk y ⁻¹' S = Icc 0 (w y) := by
        ext v
        change (y ∈ Icc 0 1 ∧ v ∈ Icc 0 (w y)) ↔ v ∈ Icc 0 (w y)
        simp only [hy, true_and]
      rw [this, Real.volume_Icc, sub_zero]
    · rw [indicator_of_notMem hy]
      have : Prod.mk y ⁻¹' S = ∅ := by
        ext v
        change (y ∈ Icc 0 1 ∧ v ∈ Icc 0 (w y)) ↔ v ∈ (∅ : Set ℝ)
        simp only [hy, false_and, mem_empty_iff_false]
      rw [this, measure_empty]
  simp_rw [hcut]
  rw [lintegral_indicator measurableSet_Icc]
  have hint : Integrable w (volume.restrict (Icc 0 1)) :=
    hw.continuousOn.integrableOn_compact isCompact_Icc
  have hnon : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] w := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    change 0 ≤ w y
    dsimp [w]
    nlinarith [mul_nonneg hr hy.1, hy.2]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnon, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  congr 1
  change (∫ y in (0 : ℝ)..1, (1 : ℝ) + (r-1)*y) = _
  have hm : IntervalIntegrable (fun y : ℝ => (r-1)*y) volume 0 1 :=
    (show Continuous (fun y : ℝ => (r-1)*y) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hm,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_id]
  simp
  ring

def tri (a b c : Plane) : Set Plane := convexHull ℝ {a,b,c}

def orient (a b c : Plane) : ℝ :=
  (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0)

theorem tri_range (a b c : Plane) : tri a b c = convexHull ℝ (range ![a,b,c]) := by
  unfold tri
  apply congrArg (convexHull ℝ)
  ext p
  constructor
  · simp only [mem_insert_iff, mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · rintro ⟨j,rfl⟩
    fin_cases j <;> simp

theorem volume_tri (a b c : Plane) :
    volume (tri a b c) = ENNReal.ofReal (|orient a b c| / 2) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![b 0-a 0, c 0-a 0; b 1-a 1, c 1-a 1]
  let e := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  let L : Plane →ₗ[ℝ] Plane := e.symm.conj M.toLin'
  have hL : LinearMap.det L = orient a b c := by
    have hd : LinearMap.det L = LinearMap.det M.toLin' := LinearMap.det_conj M.toLin' e.symm
    rw [hd, LinearMap.det_toLin', Matrix.det_fin_two]
    simp [M, orient, mul_comm]
  have h0 : L (pt 0 0) = 0 := by simp [pt]
  have h1 : L (pt 1 0) = b-a := by
    ext i
    fin_cases i <;>
      simp [L, LinearEquiv.conj_apply, e, Matrix.toLin'_apply, dotProduct,
        Fin.sum_univ_two, M, PiLp.sub_apply]
  have h2 : L (pt 0 1) = c-a := by
    ext i
    fin_cases i <;>
      simp [L, LinearEquiv.conj_apply, e, Matrix.toLin'_apply, dotProduct,
        Fin.sum_univ_two, M, PiLp.sub_apply]
  have hset : tri a b c = a +ᵥ (L '' T 0) := by
    rw [T, L.image_convexHull, ← convexHull_vadd]
    unfold tri
    apply congrArg (convexHull ℝ)
    have hv : (a +ᵥ (L '' ({pt 0 0, pt 1 0, pt 0 1, pt 0 1} : Set Plane))) =
        {a,b,c} := by
      rw [show a +ᵥ (L '' ({pt 0 0, pt 1 0, pt 0 1, pt 0 1} : Set Plane)) =
          (fun p : Plane => a + p) '' (L '' {pt 0 0, pt 1 0, pt 0 1, pt 0 1}) from rfl]
      simp only [Set.image_insert_eq, Set.image_singleton, h0, h1, h2, add_zero]
      rw [show a + (b-a) = b by abel, show a + (c-a) = c by abel]
      simp
    exact hv.symm
  rw [hset, measure_vadd, Measure.addHaar_image_linearMap, hL, volume_T le_rfl,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  ring

theorem tri_compact (a b c : Plane) : IsCompact (tri a b c) :=
  Set.Finite.isCompact_convexHull ℝ (by simp)

theorem linear_sep_interiors {S U : Set Plane} {l : Plane →ₗ[ℝ] ℝ} {t : ℝ}
    (hl : l ≠ 0) (hS : ∀ p ∈ S, l p ≤ t) (hU : ∀ p ∈ U, t ≤ l p) :
    Disjoint (interior S) (interior U) := by
  refine Set.disjoint_left.mpr fun x hxS hxU => ?_
  have hx : l x = t := le_antisymm (hS x (interior_subset hxS)) (hU x (interior_subset hxU))
  have ⟨v,hv⟩ : ∃ v, l v ≠ 0 := by
    by_contra! h
    exact hl (LinearMap.ext h)
  have hlin : Continuous (fun s : ℝ => x + s • v) := by fun_prop
  let V := (fun s : ℝ => x + s • v) ⁻¹' (interior S ∩ interior U)
  have hV : IsOpen V := (isOpen_interior.inter isOpen_interior).preimage hlin
  have hz : (0 : ℝ) ∈ V := by simpa [V] using And.intro hxS hxU
  have hvsub : V ⊆ ({0} : Set ℝ) := by
    intro s hs
    have hs' : x+s • v ∈ interior S ∩ interior U := hs
    have h : l (x+s • v) = t := le_antisymm
      (hS _ (interior_subset hs'.1)) (hU _ (interior_subset hs'.2))
    simp only [map_add, map_smul, smul_eq_mul, hx] at h
    have : s * l v = 0 := by linarith
    exact mem_singleton_iff.mpr ((mul_eq_zero.mp this).resolve_right hv)
  have hp := hV.measure_pos volume ⟨0,hz⟩
  have hn := measure_mono (μ := volume) hvsub
  rw [Real.volume_singleton] at hn
  exact (not_lt_of_ge hn) hp

theorem linear_le_on_tri (l : Plane →ₗ[ℝ] ℝ) {a b c : Plane} {t : ℝ}
    (ha : l a ≤ t) (hb : l b ≤ t) (hc : l c ≤ t) :
    ∀ p ∈ tri a b c, l p ≤ t :=
  convexHull_min (by
    rintro p (rfl | rfl | h)
    · exact ha
    · exact hb
    · obtain rfl := mem_singleton_iff.mp h
      exact hc) (convex_halfSpace_le l.isLinear t)

theorem le_linear_on_tri (l : Plane →ₗ[ℝ] ℝ) {a b c : Plane} {t : ℝ}
    (ha : t ≤ l a) (hb : t ≤ l b) (hc : t ≤ l c) :
    ∀ p ∈ tri a b c, t ≤ l p :=
  convexHull_min (by
    rintro p (rfl | rfl | h)
    · exact ha
    · exact hb
    · obtain rfl := mem_singleton_iff.mp h
      exact hc) (convex_halfSpace_ge l.isLinear t)

theorem eq_of_volume_eq_of_closed_subset_T {r : ℝ} {U : Set Plane}
    (hU : IsClosed U) (hs : U ⊆ T r) (hm : volume U = volume (T r)) : U = T r := by
  have hT : IsClosed (T r) := (Set.Finite.isCompact_convexHull ℝ (by simp)).isClosed
  have hd : volume (T r \ U) = 0 := by
    rw [measure_sdiff hs hU.measurableSet.nullMeasurableSet (hm.symm ▸
      (volume_T_lt_top r).ne), hm, tsub_self]
  have hsub : interior (T r) ⊆ U := by
    intro p hp
    by_contra h
    have hne : (interior (T r) \ U).Nonempty := ⟨p,hp,h⟩
    have he : IsOpen (interior (T r) \ U) := isOpen_interior.sdiff hU
    have hpos := he.measure_pos volume hne
    exact hpos.ne' (measure_mono_null (sdiff_subset_sdiff_left interior_subset) hd)
  have ht : closure (interior (T r)) = T r := by
    have hc : Convex ℝ (T r) := convex_convexHull ℝ _
    rw [hc.closure_interior_eq_closure_of_nonempty_interior (interior_T_nonempty r), hT.closure_eq]
  exact hs.antisymm (ht ▸ closure_minimal hsub hU)

end OMA.S_mo_26330.Helpers

-- Split each triangle along one side into as many pieces as its weight.
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace OMA.S_mo_26330.Helpers

noncomputable section

theorem tri_subset_of_vertices {S : Set Plane} (hS : Convex ℝ S) {a b c : Plane}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : tri a b c ⊆ S :=
  convexHull_min (by simpa [insert_subset_iff] using And.intro ha (And.intro hb hc)) hS

@[simp] theorem orient_left (a b : Plane) : orient a b a = 0 := by simp [orient]
@[simp] theorem orient_right (a b : Plane) : orient a b b = 0 := by simp [orient, mul_comm]

theorem orient_swap (a b p : Plane) : orient b a p = -orient a b p := by
  unfold orient
  ring

def coord (i : Fin 2) : Plane →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap

def orientLin (a b : Plane) : Plane →ₗ[ℝ] ℝ :=
  (b 0-a 0) • coord 1 - (b 1-a 1) • coord 0

theorem orient_eq_lin (a b p : Plane) : orient a b p = orientLin a b p - orientLin a b a := by
  simp [orient, orientLin, coord, smul_eq_mul]
  ring

theorem tri_sep {a b p₀ p₁ p₂ q₀ q₁ q₂ : Plane}
    (hp₀ : orient a b p₀ ≤ 0) (hp₁ : orient a b p₁ ≤ 0) (hp₂ : orient a b p₂ ≤ 0)
    (hq₀ : 0 ≤ orient a b q₀) (hq₁ : 0 ≤ orient a b q₁) (hq₂ : 0 ≤ orient a b q₂)
    (hstrict : ∃ z, 0 < orient a b z) :
    Disjoint (interior (tri p₀ p₁ p₂)) (interior (tri q₀ q₁ q₂)) := by
  rw [orient_eq_lin] at hp₀ hp₁ hp₂ hq₀ hq₁ hq₂
  have hl : orientLin a b ≠ 0 := by
    obtain ⟨z, hz⟩ := hstrict
    rw [orient_eq_lin] at hz
    intro h
    simp [h] at hz
  exact linear_sep_interiors hl
    (linear_le_on_tri _ (sub_nonpos.mp hp₀) (sub_nonpos.mp hp₁) (sub_nonpos.mp hp₂))
    (le_linear_on_tri _ (sub_nonneg.mp hq₀) (sub_nonneg.mp hq₁) (sub_nonneg.mp hq₂))

def cut (b c : Plane) (t : ℝ) : Plane := (1-t) • b + t • c

theorem cut_mem_tri (a b c : Plane) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    cut b c t ∈ tri a b c :=
  (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    (sub_nonneg.mpr h₁) h₀ (sub_add_cancel _ _)

theorem orient_cut (a b c : Plane) (s t : ℝ) :
    orient a (cut b c s) (cut b c t) = (t-s) * orient a b c := by
  simp only [orient, cut, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

def fan (v : Fin 3 → Plane) {m : ℕ} (j : Fin m) : Fin 3 → Plane :=
  ![v 0, cut (v 1) (v 2) ((j : ℕ) / (m : ℝ)),
    cut (v 1) (v 2) (((j : ℕ) + 1 : ℝ) / (m : ℝ))]

theorem fan_subset (v : Fin 3 → Plane) {m : ℕ} (j : Fin m) :
    tri (fan v j 0) (fan v j 1) (fan v j 2) ⊆ tri (v 0) (v 1) (v 2) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Fin.pos j
  have hlast : ((j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
  apply tri_subset_of_vertices (convex_convexHull ℝ _)
  · exact subset_convexHull ℝ _ (by simp [fan])
  · exact cut_mem_tri _ _ _ (by positivity) ((div_le_one hm).mpr (by linarith))
  · exact cut_mem_tri _ _ _ (by positivity) ((div_le_one hm).mpr hlast)

theorem fan_disjoint (v : Fin 3 → Plane)
    (hpos : 0 < orient (v 0) (v 1) (v 2)) {m : ℕ} :
    Pairwise (fun j k : Fin m => Disjoint
      (interior (tri (fan v j 0) (fan v j 1) (fan v j 2)))
      (interior (tri (fan v k 0) (fan v k 1) (fan v k 2)))) := by
  have aux (j k : Fin m) (hjk : j < k) : Disjoint
      (interior (tri (fan v j 0) (fan v j 1) (fan v j 2)))
      (interior (tri (fan v k 0) (fan v k 1) (fan v k 2))) := by
    let s : ℝ := (j : ℕ) / (m : ℝ)
    let t : ℝ := ((j : ℕ) + 1 : ℝ) / (m : ℝ)
    let u : ℝ := (k : ℕ) / (m : ℝ)
    let w : ℝ := ((k : ℕ) + 1 : ℝ) / (m : ℝ)
    have hm : (0 : ℝ) < m := by exact_mod_cast Fin.pos j
    have hst : s ≤ t := div_le_div_of_nonneg_right (by linarith) hm.le
    have htu : t ≤ u := div_le_div_of_nonneg_right (by exact_mod_cast hjk) hm.le
    have huw : u < w := div_lt_div_of_pos_right (by linarith) hm
    change Disjoint
      (interior (tri (v 0) (cut (v 1) (v 2) s) (cut (v 1) (v 2) t)))
      (interior (tri (v 0) (cut (v 1) (v 2) u) (cut (v 1) (v 2) w)))
    have hwt : 0 < orient (v 0) (cut (v 1) (v 2) t) (cut (v 1) (v 2) w) := by
      rw [orient_cut]
      exact mul_pos (sub_pos.mpr (htu.trans_lt huw)) hpos
    refine tri_sep (a := v 0) (b := cut (v 1) (v 2) t)
      (by simp) ?_ (by simp) (by simp) ?_ hwt.le ⟨_, hwt⟩
    · rw [orient_cut]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hst) hpos.le
    · rw [orient_cut]
      exact mul_nonneg (sub_nonneg.mpr htu) hpos.le
  intro j k h
  rcases lt_or_gt_of_ne h with hjk | hkj
  · exact aux j k hjk
  · exact (aux k j hkj).symm

theorem fan_volume (v : Fin 3 → Plane) {x : ℝ} (hx : 0 < x) {m : ℕ}
    (h : orient (v 0) (v 1) (v 2) = (m : ℝ) / x) (j : Fin m) :
    volume (tri (fan v j 0) (fan v j 1) (fan v j 2)) = ENNReal.ofReal (1 / x / 2) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Fin.pos j
  have hdet : orient (fan v j 0) (fan v j 1) (fan v j 2) = 1 / x := by
    change orient (v 0) (cut (v 1) (v 2) ((j : ℕ) / (m : ℝ)))
      (cut (v 1) (v 2) (((j : ℕ) + 1 : ℝ) / (m : ℝ))) = _
    rw [orient_cut, h]
    field_simp
    ring
  rw [volume_tri, hdet, abs_of_pos (one_div_pos.mpr hx)]

theorem weighted_dissection {ι : Type*} [Fintype ι] {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x)
    (v : ι → Fin 3 → Plane) (weight : ι → ℕ) (hm : ∀ i, 0 < weight i)
    (hv : ∀ i j, v i j ∈ T r)
    (hd : Pairwise fun i j => Disjoint
      (interior (tri (v i 0) (v i 1) (v i 2))) (interior (tri (v j 0) (v j 1) (v j 2))))
    (ha : ∀ i, orient (v i 0) (v i 1) (v i 2) = (weight i : ℝ) / x)
    (hsum : (↑(∑ i, weight i) : ℝ) / x = 1 + r) : Equidissectible (T r) := by
  classical
  let J := Σ i, Fin (weight i)
  let n := Fintype.card J
  let e : Fin n ≃ J := (Fintype.equivFin J).symm
  let p (i : Fin n) := fan (v (e i).1) (e i).2
  let U (i : Fin n) := convexHull ℝ (Set.range (p i))
  have hUnfold (i : Fin n) : U i = tri (p i 0) (p i 1) (p i 2) := by
    dsimp only [U]
    rw [tri_range]
    congr 2
  have hsub (i : Fin n) : U i ⊆ tri (v (e i).1 0) (v (e i).1 1) (v (e i).1 2) := by
    rw [hUnfold]
    exact fan_subset _ _
  have hdis : Pairwise (fun i j => Disjoint (interior (U i)) (interior (U j))) := by
    have hs : Pairwise (fun a b : J => Disjoint
        (interior (tri (fan (v a.1) a.2 0) (fan (v a.1) a.2 1) (fan (v a.1) a.2 2)))
        (interior (tri (fan (v b.1) b.2 0) (fan (v b.1) b.2 1) (fan (v b.1) b.2 2)))) := by
      rintro ⟨a,s⟩ ⟨b,t⟩ hne
      by_cases h : a = b
      · subst b
        have hst : s ≠ t := by intro h; exact hne (h ▸ rfl)
        have hpos : 0 < orient (v a 0) (v a 1) (v a 2) := by
          rw [ha a]
          exact div_pos (Nat.cast_pos.mpr (hm _)) hx
        exact fan_disjoint _ hpos hst
      · exact (hd h).mono (interior_mono (fan_subset _ _)) (interior_mono (fan_subset _ _))
    intro i j hij
    rw [hUnfold, hUnfold]
    exact hs (fun he => hij (e.injective he))
  have hvol (i : Fin n) : volume (U i) = ENNReal.ofReal (1 / x / 2) := by
    rw [hUnfold]
    exact fan_volume _ hx (ha _) _
  have hn : n = ∑ i, weight i := by simp [n, J, Fintype.card_sigma]
  rw [← hn] at hsum
  have hn₁ : 1 ≤ n := by
    by_contra! h
    have h0 : n = 0 := by omega
    simp [h0] at hsum
    linarith
  have htotal : volume (⋃ i, U i) = volume (T r) := by
    rw [volume_iUnion_of_convex (fun _ => convex_convexHull ℝ _) hdis, volume_T hr]
    change (∑ i : Fin n, volume (U i)) = ENNReal.ofReal ((1 + r) / 2)
    simp only [hvol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    congr 1
    linarith only [hsum, show (n : ℝ) * (1 / x / 2) = ((n : ℝ) / x) / 2 
      by ring]
  have hcover : (⋃ i, U i) = T r :=
    eq_of_volume_eq_of_closed_subset_T
      (isClosed_iUnion_of_finite (fun i => by rw [hUnfold]; exact (tri_compact ..).isClosed))
      (iUnion_subset fun i => (hsub i).trans (tri_subset_of_vertices
        (convex_convexHull ℝ _) (hv _ _) (hv _ _) (hv _ _))) htotal
  exact ⟨n, p, hn₁, hcover, fun _ _ h => hdis h, fun i j => (hvol i).trans (hvol j).symm⟩

end

end OMA.S_mo_26330.Helpers

-- Polynomial coefficient arithmetic, root location, and conjugate transport.
open Polynomial

namespace OMA.TrapezoidCounterexample

def vals {S A : Type*} [Semiring S] [Semiring A] (φ : S →+* A) (x : A) : List S → A
  | [] => 0
  | c :: cs => φ c + x * vals φ x cs

def addCoeffs {S : Type*} [Zero S] [Add S] : List S → List S → List S
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a+b) :: addCoeffs as bs

def mulCoeffs {S : Type*} [Semiring S] (as : List S) : List S → List S
  | [] => []
  | b :: bs => addCoeffs (as.map (fun a => a*b)) (0 :: mulCoeffs as bs)

theorem vals_add {S A : Type*} [Semiring S] [CommSemiring A] (φ : S →+* A) (x : A)
    (as bs : List S) : vals φ x (addCoeffs as bs) = vals φ x as + vals φ x bs := by
  induction as generalizing bs with
  | nil => simp [addCoeffs, vals]
  | cons a as ih =>
    cases bs with
    | nil => simp [addCoeffs, vals]
    | cons b bs => simp [addCoeffs, vals, ih]; ring

theorem vals_map_mul {S A : Type*} [Semiring S] [CommSemiring A] (φ : S →+* A) (x : A)
    (as : List S) (b : S) :
    vals φ x (as.map (fun a => a*b)) = vals φ x as * φ b := by
  induction as with
  | nil => simp [vals]
  | cons a as ih => simp [vals, ih]; ring

theorem vals_mul {S A : Type*} [Semiring S] [CommSemiring A] (φ : S →+* A) (x : A)
    (as bs : List S) : vals φ x (mulCoeffs as bs) = vals φ x as * vals φ x bs := by
  induction bs with
  | nil => simp [mulCoeffs, vals]
  | cons b bs ih => rw [mulCoeffs, vals_add, vals_map_mul]; simp [vals, ih]; ring

theorem mod_mul {S A : Type*} [CommSemiring S] [CommSemiring A]
    (φ : S →+* A) (x : A) (f a b r q : List S)
    (hf : vals φ x f = 0) (h : mulCoeffs a b = addCoeffs r (mulCoeffs f q)) :
    vals φ x a * vals φ x b = vals φ x r := by
  simpa only [vals_mul, vals_add, hf, zero_mul, add_zero] using congrArg (vals φ x) h

theorem vals_commutes {S A B : Type*} [Semiring S] [Semiring A] [Semiring B]
    (φ : S →+* A) (ψ : A →+* B) (x : A) (cs : List S) :
    ψ (vals φ x cs) = vals (ψ.comp φ) (ψ x) cs := by
  induction cs with
  | nil => simp [vals]
  | cons a cs ih => simp [vals, ih]

noncomputable def dense {S : Type*} [Semiring S] (cs : List S) : S[X] :=
  vals C X cs

theorem eval_dense {S : Type*} [CommSemiring S] (cs : List S) (x : S) :
    (dense cs).eval x = vals (RingHom.id S) x cs := by
  induction cs with
  | nil => simp [dense, vals]
  | cons a cs ih => simpa [dense, vals] using congrArg (fun y => a+x*y) ih

theorem dense_monic {S : Type*} [Semiring S] [Nontrivial S] (cs : List S) :
    (dense (cs ++ [1])).Monic ∧ (dense (cs ++ [1])).natDegree = cs.length := by
  induction cs with
  | nil => simp [dense, vals]
  | cons a cs ih =>
    change (C a + X * dense (cs ++ [1])).Monic ∧
      (C a + X * dense (cs ++ [1])).natDegree = cs.length + 1
    have hm := monic_X.mul ih.1
    have hdeg : (X * dense (cs ++ [1])).natDegree = cs.length + 1 := by
      rw [natDegree_X_mul ih.1.ne_zero, ih.2]
    have hlt : (C a).natDegree < (X * dense (cs ++ [1])).natDegree := by
      rw [natDegree_C, hdeg]; omega
    exact ⟨by simpa [Monic, leadingCoeff_add_of_degree_lt (degree_lt_degree hlt)] using hm,
      (natDegree_add_eq_right_of_natDegree_lt hlt).trans hdeg⟩

theorem map_dense {S A : Type*} [Semiring S] [Semiring A] (φ : S →+* A) (cs : List S) :
    (dense cs).map φ = dense (cs.map φ) := by
  induction cs with
  | nil => simp [dense, vals]
  | cons a cs ih =>
    simpa [dense, vals, Polynomial.map_add, Polynomial.map_mul] using
      congrArg (fun y => C (φ a)+X*y) ih

theorem aeval_dense {S A : Type*} [CommSemiring S] [Semiring A] [Algebra S A]
    (cs : List S) (x : A) : aeval x (dense cs) = vals (algebraMap S A) x cs := by
  induction cs with
  | nil => simp [dense, vals]
  | cons a cs ih =>
    simpa [dense, vals] using congrArg (fun y => algebraMap S A a+x*y) ih

theorem irreducible_of_prime_degree {K : Type*} [Field K] {f : K[X]} {n : ℕ}
    (hn : n.Prime) (hd : f.natDegree = n)
    (hf : f ∣ X ^ Nat.card K ^ n - X) (hno : ∀ x : K, f.eval x ≠ 0) :
    Irreducible f := by
  have hpos : 0 < f.natDegree := hd ▸ hn.pos
  have hnu : ¬ IsUnit f := fun hu =>
    (ne_of_gt hpos) (natDegree_eq_zero_of_isUnit hu)
  have hf0 : f ≠ 0 := by rintro rfl; simp at hpos
  obtain ⟨g,hg,hgf⟩ := WfDvdMonoid.exists_irreducible_factor hnu hf0
  have hgd := hg.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (hgf.trans hf)
  rcases (Nat.dvd_prime hn).mp hgd with hgd | hgd
  · obtain ⟨z,hz⟩ := (Splits.of_natDegree_eq_one hgd).exists_eval_eq_zero
      (by simp [degree_eq_natDegree hg.ne_zero, hgd])
    exact False.elim (hno z (show f.IsRoot z from dvd_trans (dvd_iff_isRoot.mpr hz) hgf
      |> dvd_iff_isRoot.mp))
  · obtain ⟨h,rfl⟩ := hgf
    have hh0 : h ≠ 0 := by rintro rfl; simp at hf0
    rw [natDegree_mul hg.ne_zero hh0, hgd, Nat.add_eq_left] at hd
    exact irreducible_mul_iff.mpr (Or.inl ⟨hg, isUnit_iff_degree_eq_zero.mpr
      (by simp [degree_eq_natDegree hh0, hd])⟩)

theorem root_past_line {P : ℂ[X]} {z : ℂ} {b : ℝ} (hz : b < z.re)
    (hv : P.eval z ≠ 0) (hd : (P.derivative.eval z / P.eval z).re < 0) :
    ∃ w : ℂ, P.eval w = 0 ∧ b < w.re := by
  by_contra! h
  rw [(IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hv] at hd
  have hs : 0 ≤ (P.roots.map (fun w => (1 / (z-w) : ℂ).re)).sum := by
    refine Multiset.sum_nonneg ?_
    intro t ht
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp ht
    have hw' := h w (isRoot_of_mem_roots hw)
    rw [Complex.div_re]
    simp only [Complex.one_re, Complex.one_im, zero_mul, zero_div, add_zero, one_mul,
      Complex.sub_re]
    exact div_nonneg (sub_nonneg.mpr (hw'.trans hz.le)) (Complex.normSq_nonneg _)
  exact hd.not_ge (by
    change 0 ≤ Complex.reAddGroupHom ((P.roots.map (fun w => 1 / (z-w))).sum)
    rw [map_multiset_sum, Multiset.map_map]
    exact hs)

theorem ratio_conjugate {P : ℚ[X]} (hP : P.Monic) (hi : Irreducible P)
    {x : ℝ} (hx : aeval x P = 0) {w : ℂ} (hw : aeval w P = 0) {B : ℕ}
    (hb : 0 < B) (hwB : (B : ℝ) < w.re) :
    IsAlgebraic ℚ ((B : ℝ)/x-1) ∧
      ∃ z : ℂ, aeval z (minpoly ℚ ((B : ℝ)/x-1)) = 0 ∧ z.re < 0 := by
  have : Fact (Irreducible P) := ⟨hi⟩
  have : Module.Finite ℚ (AdjoinRoot P) := hP.finite_adjoinRoot
  let f := AdjoinRoot.liftAlgHom P (Algebra.ofId ℚ ℝ) x hx
  let g := AdjoinRoot.liftAlgHom P (Algebra.ofId ℚ ℂ) w hw
  let v : AdjoinRoot P := (B : AdjoinRoot P)/AdjoinRoot.root P - 1
  have hf0 : f (AdjoinRoot.root P) = x := AdjoinRoot.liftAlgHom_root ..
  have hg0 : g (AdjoinRoot.root P) = w := AdjoinRoot.liftAlgHom_root ..
  have hf : f v = (B : ℝ)/x-1 := by simp only [v, map_sub, map_div₀, map_natCast, map_one, hf0]
  have hg : g v = (B : ℂ)/w-1 := by simp only [v, map_sub, map_div₀, map_natCast, map_one, hg0]
  have hv : IsAlgebraic ℚ v := IsAlgebraic.of_finite ℚ v
  rw [← hf]
  refine ⟨hv.algHom f, g v, ?_, ?_⟩
  · rw [minpoly.algHom_eq f f.injective]
    exact minpoly.aeval_algHom ℚ g v
  · rw [hg, Complex.sub_re, Complex.div_re]
    simp only [Complex.natCast_re, Complex.natCast_im, Complex.one_re, zero_mul,
      zero_div, add_zero]
    rw [sub_neg]
    have hn : 0 < Complex.normSq w := Complex.normSq_pos.mpr (by
      intro hz
      rw [hz, Complex.zero_re] at hwB
      exact (not_lt_of_ge (by exact_mod_cast hb.le : 0 ≤ (B : ℝ))) hwB)
    apply (div_lt_iff₀ hn).mpr
    rw [one_mul, Complex.normSq_apply]
    have hp : 0 < w.re := (Nat.cast_nonneg B).trans_lt hwB
    nlinarith [mul_pos hp (sub_pos.mpr hwB), sq_nonneg w.im]

end OMA.TrapezoidCounterexample

-- Real root isolation by scaled integer intervals; complex root by logarithmic derivative.
open Polynomial Set
open scoped GaussianInt

namespace OMA.TrapezoidCounterexample

def coeffs : List ℤ :=
  [-10533816646305260123845678142582126518272, 655959952463843702340079822893959558656,
    -844850269933126564350368381049484288, 494731064240217568802342667254840,
    -172432831784912993071256202470, 39561208907564890036497077, -6239594289941803461830,
    684919866544433204, -51657129451280, 2561400998, -75388, 1]

noncomputable def pInt : ℤ[X] := dense coeffs
noncomputable def pRat : ℚ[X] := pInt.map (Int.castRingHom ℚ)

theorem pInt_monic : pInt.Monic := (dense_monic (coeffs.take 11)).1
theorem pRat_monic : pRat.Monic := pInt_monic.map _

def lower (a b m : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: cs =>
    let l := lower a b m cs
    c * m^(cs.length+1) + min (a*l) (b*l)

def upper (a b m : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: cs =>
    let u := upper a b m cs
    c * m^(cs.length+1) + max (a*u) (b*u)

noncomputable def vv (x : ℝ) (cs : List ℤ) : ℝ := vals (Int.castRingHom ℝ) x cs

theorem interval_sound {a b m : ℤ} {x : ℝ} (ha : 0 ≤ a)
    (hxa : (a : ℝ) ≤ x*m) (hxb : x*m ≤ (b : ℝ)) (cs : List ℤ) :
    (lower a b m cs : ℝ) ≤ vv x cs * (m : ℝ)^cs.length ∧
      vv x cs * (m : ℝ)^cs.length ≤ (upper a b m cs : ℝ) := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hx0 : 0 ≤ x*(m : ℝ) := ha'.trans hxa
  induction cs with
  | nil => simp [lower, upper, vv, vals]
  | cons c cs ih =>
    have hmin : min ((a : ℝ)*lower a b m cs) ((b : ℝ)*lower a b m cs) ≤
        (x*m) * lower a b m cs := by
      by_cases hs : 0 ≤ (lower a b m cs : ℝ)
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hxa hs)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hxb (le_of_not_ge hs))
    have hmax : (x*m) * upper a b m cs ≤
        max ((a : ℝ)*upper a b m cs) ((b : ℝ)*upper a b m cs) := by
      by_cases hs : 0 ≤ (upper a b m cs : ℝ)
      · exact (mul_le_mul_of_nonneg_right hxb hs).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_right hxa (le_of_not_ge hs)).trans (le_max_left _ _)
    have he : vv x (c :: cs) * (m : ℝ)^(c :: cs).length =
        (c : ℝ)*(m : ℝ)^(cs.length+1) + (x*m)*(vv x cs*(m : ℝ)^cs.length) := by
      simp only [vv, vals, show Int.castRingHom ℝ c = (c : ℝ) from rfl,
        List.length_cons, pow_succ]
      ring
    rw [he]
    constructor
    · simp only [lower, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_min]
      exact add_le_add_right (hmin.trans (mul_le_mul_of_nonneg_left ih.1 hx0)) _
    · simp only [upper, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_max]
      exact add_le_add_right ((mul_le_mul_of_nonneg_left ih.2 hx0).trans hmax) _

def A : ℤ := 1640180475944076
def B : ℤ := 1640180475944077
def M : ℤ := 100000000000000
noncomputable def lo : ℝ := (A : ℝ)/M
noncomputable def hi : ℝ := (B : ℝ)/M

theorem lo_pos : 0 < lo := by norm_num [lo, A, M]
theorem hi_lt : hi < 8024 := by norm_num [hi, B, M]
theorem M_pos : (0 : ℝ) < M := by norm_num [M]

theorem bounds_at {x : ℝ} (hx : x ∈ Icc lo hi) (cs : List ℤ) :
    (lower A B M cs : ℝ) ≤ vv x cs * (M : ℝ)^cs.length ∧
      vv x cs * (M : ℝ)^cs.length ≤ (upper A B M cs : ℝ) :=
  interval_sound (by decide) ((div_le_iff₀ M_pos).mp hx.1) ((le_div_iff₀ M_pos).mp hx.2) cs

theorem vv_nonneg {x : ℝ} (hx : x ∈ Icc lo hi) {cs : List ℤ}
    (h : 0 ≤ lower A B M cs) : 0 ≤ vv x cs := by
  have hc : (0 : ℝ) ≤ lower A B M cs := by exact_mod_cast h
  have hs := hc.trans (bounds_at hx cs).1
  exact nonneg_of_mul_nonneg_left hs (pow_pos M_pos _)

theorem vv_pos {x : ℝ} (hx : x ∈ Icc lo hi) {cs : List ℤ}
    (h : 0 < lower A B M cs) : 0 < vv x cs := by
  have hs := (Int.cast_pos.mpr h : (0 : ℝ) < lower A B M cs).trans_le (bounds_at hx cs).1
  exact pos_of_mul_pos_left hs (pow_nonneg M_pos.le _)

theorem eval₂_dense {S A : Type*} [Semiring S] [CommSemiring A] (φ : S →+* A)
    (x : A) (cs : List S) : (dense cs).eval₂ φ x = vals φ x cs := by
  induction cs with
  | nil => simp [dense, vals]
  | cons a cs ih =>
    change (C a + X * dense cs).eval₂ φ x = _
    simp [vals, ih]

def dvals {S A : Type*} [Semiring S] [Semiring A] (φ : S →+* A) (x : A) : List S → A
  | [] => 0
  | _ :: cs => vals φ x cs + x*dvals φ x cs

theorem eval₂_derivative_dense {S A : Type*} [Semiring S] [CommSemiring A]
    (φ : S →+* A) (x : A) (cs : List S) :
    (dense cs).derivative.eval₂ φ x = dvals φ x cs := by
  induction cs with
  | nil => simp [dense, vals, dvals]
  | cons a cs ih =>
    change (C a + X * dense cs).derivative.eval₂ φ x = _
    simp [derivative_mul, dvals, eval₂_dense, ih]

theorem dvals_commutes {S A D : Type*} [Semiring S] [Semiring A] [Semiring D]
    (φ : S →+* A) (ψ : A →+* D) (x : A) (cs : List S) :
    ψ (dvals φ x cs) = dvals (ψ.comp φ) (ψ x) cs := by
  induction cs with
  | nil => simp [dvals]
  | cons a cs ih => simp [dvals, vals_commutes, ih]

theorem rat_eval₂ {D : Type*} [CommRing D] (φ : ℚ →+* D) (x : D) :
    pRat.eval₂ φ x = vals (Int.castRingHom D) x coeffs := by
  rw [pRat, pInt, eval₂_map, eval₂_dense]
  congr 1
  ext
  simp

theorem rat_derivative_eval₂ {D : Type*} [CommRing D] (φ : ℚ →+* D) (x : D) :
    pRat.derivative.eval₂ φ x = dvals (Int.castRingHom D) x coeffs := by
  rw [pRat, pInt, derivative_map, eval₂_map, eval₂_derivative_dense]
  congr 1
  ext
  simp

theorem exists_width : ∃ x ∈ Icc lo hi, aeval x pRat = 0 := by
  have hlo : vv lo coeffs < 0 := by
    have h := (interval_sound (a := A) (b := A) (m := M) (x := lo) (by decide)
      (by norm_num [lo, A, M]) (by norm_num [lo, A, M]) coeffs).2
    have hn : upper A A M coeffs < 0 := by decide +kernel
    have hc : (upper A A M coeffs : ℝ) < 0 := by exact_mod_cast hn
    have hneg := h.trans_lt hc
    exact neg_of_mul_neg_left hneg (pow_nonneg M_pos.le _)
  have hhi : 0 < vv hi coeffs := by
    have h := (interval_sound (a := B) (b := B) (m := M) (x := hi) (by decide)
      (by norm_num [hi, B, M]) (by norm_num [hi, B, M]) coeffs).1
    have hp : 0 < lower B B M coeffs := by decide +kernel
    have hpos := (Int.cast_pos.mpr hp : (0 : ℝ) < lower B B M coeffs).trans_le h
    exact pos_of_mul_pos_left hpos (pow_nonneg M_pos.le _)
  have hc : Continuous (fun x => vv x coeffs) := by
    simpa only [eval₂_dense, vv] using (dense coeffs).continuous_eval₂ (Int.castRingHom ℝ)
  obtain ⟨x, hx, hzero⟩ :=
    intermediate_value_Icc (a := lo) (b := hi) (by norm_num [lo, hi, A, B, M])
      hc.continuousOn (show (0 : ℝ) ∈ Icc (vv lo coeffs) (vv hi coeffs) from ⟨hlo.le, hhi.le⟩)
  exact ⟨x, hx, by rw [aeval_def, rat_eval₂]; exact hzero⟩

def gaussPt : GaussianInt := ⟨8025,13⟩
def gaussVal : GaussianInt := vals (Int.castRingHom GaussianInt) gaussPt coeffs
def gaussDeriv : GaussianInt := dvals (Int.castRingHom GaussianInt) gaussPt coeffs

theorem exists_far_root : ∃ w : ℂ, aeval w pRat = 0 ∧ (8024 : ℝ) < w.re := by
  let z : ℂ := GaussianInt.toComplex gaussPt
  let q := pRat.map (algebraMap ℚ ℂ)
  have hz : (8024 : ℝ) < z.re := by norm_num [z, gaussPt]
  have hφ : GaussianInt.toComplex.comp (Int.castRingHom GaussianInt) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  have hv : q.eval z = GaussianInt.toComplex gaussVal := by
    rw [eval_map, rat_eval₂, gaussVal, vals_commutes, hφ]
  have hd : q.derivative.eval z = GaussianInt.toComplex gaussDeriv := by
    rw [derivative_map, eval_map, rat_derivative_eval₂, gaussDeriv, dvals_commutes, hφ]
  have hneg : gaussDeriv.re * gaussVal.re + gaussDeriv.im * gaussVal.im < 0 := by decide +kernel
  have hne : gaussVal ≠ 0 := by
    intro h
    simp [h] at hneg
  have hval : q.eval z ≠ 0 := by simpa [hv] using hne
  have hder : (q.derivative.eval z / q.eval z).re < 0 := by
    rw [hv, hd, Complex.div_re, ← add_div]
    have hn0 : GaussianInt.toComplex gaussVal ≠ 0 := by simpa using hne
    apply div_neg_of_neg_of_pos _ (Complex.normSq_pos.mpr hn0)
    have h : ((gaussDeriv.re * gaussVal.re + gaussDeriv.im * gaussVal.im : ℤ) : ℝ) < 0 :=
      by exact_mod_cast hneg
    simpa only [Int.cast_add, Int.cast_mul, GaussianInt.intCast_re, GaussianInt.intCast_im] using h
  obtain ⟨w, hw, hwr⟩ := root_past_line hz hval hder
  exact ⟨w, by simpa only [q, eval_map, aeval_def] using hw, hwr⟩

end OMA.TrapezoidCounterexample

-- Irreducibility certificate using eleven Frobenius steps over ZMod 5.
open Polynomial

namespace OMA.TrapezoidCounterexample

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def modCoeffs : List (ZMod 5) := [3,1,2,0,0,2,0,4,0,3,2,1]
noncomputable def modP : (ZMod 5)[X] := dense modCoeffs

theorem frob_step {D : Type*} [CommSemiring D] (φ : ZMod 5 →+* D) (t : D)
    (hp : vals φ t modCoeffs = 0) (a b c d s u v : List (ZMod 5))
    (hb : mulCoeffs a a = addCoeffs b (mulCoeffs modCoeffs s))
    (hc : mulCoeffs b b = addCoeffs c (mulCoeffs modCoeffs u))
    (hd : mulCoeffs c a = addCoeffs d (mulCoeffs modCoeffs v)) :
    (vals φ t a)^5 = vals φ t d := by
  calc
    _ = ((vals φ t a * vals φ t a) * (vals φ t a * vals φ t a)) * vals φ t a := by ring
    _ = _ := by rw [mod_mul φ t _ _ _ _ _ hp hb, mod_mul φ t _ _ _ _ _ hp hc,
      mod_mul φ t _ _ _ _ _ hp hd]

def res0 : List (ZMod 5) := [0,1,0,0,0,0,0,0,0,0,0]

theorem frob_mod {D : Type*} [CommSemiring D] (φ : ZMod 5 →+* D) (t : D)
    (hp : vals φ t modCoeffs = 0) : t^(5^11 : ℕ) = t := by
  have h0 : t^(5^0 : ℕ) = vals φ t res0 := by simp [vals, res0]
  let res1 : List (ZMod 5) := [0,0,0,0,0,1,0,0,0,0,0]
  have h1 : t^(5^1 : ℕ) = vals φ t res1 := by
    rw [show (5^1 : ℕ) = 5^0 * 5 from rfl, pow_mul, h0]
    exact frob_step φ t hp _ [0,0,1,0,0,0,0,0,0,0,0] [0,0,0,0,1,0,0,0,0,0,0] _
      [0,0,0,0,0,0,0,0,0,0] [0,0,0,0,0,0,0,0,0,0] [0,0,0,0,0,0,0,0,0,0]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let res2 : List (ZMod 5) := [3,3,2,3,3,1,2,4,1,1,2]
  have h2 : t^(5^2 : ℕ) = vals φ t res2 := by
    rw [show (5^2 : ℕ) = 5^1 * 5 from rfl, pow_mul, h1]
    exact frob_step φ t hp _ [0,0,0,0,0,0,0,0,0,0,1] [1,2,1,3,3,4,1,4,3,2,4] _
      [0,0,0,0,0,0,0,0,0,0] [3,0,1,2,1,0,4,1,3,1] [4,1,3,4,4,0,0,0,0,0]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let res3 : List (ZMod 5) := [0,2,2,0,4,2,2,1,4,3,1]
  have h3 : t^(5^3 : ℕ) = vals φ t res3 := by
    rw [show (5^3 : ℕ) = 5^2 * 5 from rfl, pow_mul, h2]
    exact frob_step φ t hp _ [0,0,3,2,2,4,0,3,2,3,1] [4,4,2,0,0,4,2,1,2,0,1] _
      [3,0,4,3,4,2,3,1,1,4] [2,3,2,4,2,3,2,2,4,1] [4,1,0,3,2,2,2,0,2,2]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let res4 : List (ZMod 5) := [2,4,0,3,1,3,1,1,3,1,2]
  have h4 : t^(5^4 : ℕ) = vals φ t res4 := by
    rw [show (5^4 : ℕ) = 5^3 * 5 from rfl, pow_mul, h3]
    exact frob_step φ t hp _ [3,1,2,4,0,2,4,4,2,4,3] [0,0,2,3,3,4,4,3,3,2,2] _
      [4,0,3,2,2,0,2,1,4,1] [3,1,3,0,1,4,4,4,1,4] [1,0,1,0,4,1,4,3,4,2]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let res5 : List (ZMod 5) := [0,2,1,3,1,3,3,0,0,1,1]
  have h5 : t^(5^5 : ℕ) = vals φ t res5 := by
    rw [show (5^5 : ℕ) = 5^4 * 5 from rfl, pow_mul, h4]
    exact frob_step φ t hp _ [1,1,1,4,1,2,3,0,4,4,2] [0,4,0,2,3,0,4,0,0,4,0] _
      [1,3,0,4,1,4,4,4,1,4] [2,2,4,0,0,0,0,4,3,4] [0,2,1,2,2,4,2,3,3,0]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let res6 : List (ZMod 5) := [3,2,4,1,2,2,1,2,4,0,0]
  have h6 : t^(5^6 : ℕ) = vals φ t res6 := by
    rw [show (5^6 : ℕ) = 5^5 * 5 from rfl, pow_mul, h5]
    exact frob_step φ t hp _ [0,2,1,1,1,2,4,3,2,4,4] [1,1,0,4,1,0,3,2,3,0,3] _
      [0,1,4,4,0,0,4,3,0,1] [3,2,2,3,4,0,2,4,0,1] [4,2,3,2,4,4,4,0,2,3]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let res7 : List (ZMod 5) := [0,0,2,4,2,2,2,0,0,1,3]
  have h7 : t^(5^7 : ℕ) = vals φ t res7 := by
    rw [show (5^7 : ℕ) = 5^6 * 5 from rfl, pow_mul, h6]
    exact frob_step φ t hp _ [2,0,1,1,2,1,0,1,2,3,2] [4,3,1,4,2,0,2,2,3,4,3] _
      [4,1,1,1,4,1,0,0,0,0] [0,4,3,3,1,3,0,2,4,4] [4,1,3,2,3,1,3,2,0,0]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let res8 : List (ZMod 5) := [3,1,4,1,3,0,3,2,3,3,4]
  have h8 : t^(5^8 : ℕ) = vals φ t res8 := by
    rw [show (5^8 : ℕ) = 5^7 * 5 from rfl, pow_mul, h7]
    exact frob_step φ t hp _ [2,1,1,1,0,3,0,3,2,2,3] [1,4,3,3,3,4,3,0,4,2,2] _
      [1,1,2,0,0,2,0,3,3,4] [1,3,4,1,2,3,2,1,4,4] [4,0,0,2,3,1,3,4,1,1]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let res9 : List (ZMod 5) := [0,2,0,0,0,2,3,0,3,2,0]
  have h9 : t^(5^9 : ℕ) = vals φ t res9 := by
    rw [show (5^9 : ℕ) = 5^8 * 5 from rfl, pow_mul, h8]
    exact frob_step φ t hp _ [1,3,0,4,1,1,2,3,4,0,3] [0,3,2,0,2,1,4,2,3,4,4] _
      [1,4,3,3,2,1,1,1,2,1] [2,2,2,4,2,1,1,3,2,4] [0,4,0,2,0,0,2,1,1,1]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let res10 : List (ZMod 5) := [2,3,0,0,4,4,3,0,2,3,2]
  have h10 : t^(5^10 : ℕ) = vals φ t res10 := by
    rw [show (5^10 : ℕ) = 5^9 * 5 from rfl, pow_mul, h9]
    exact frob_step φ t hp _ [4,1,0,3,1,4,0,1,4,1,2] [1,1,2,2,0,0,4,3,0,1,1] _
      [2,4,2,4,2,4,4,4,0,0] [0,4,0,3,2,2,3,3,1,4] [1,1,3,3,2,1,0,1,2,0]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let res11 : List (ZMod 5) := [0,1,0,0,0,0,0,0,0,0,0]
  have h11 : t^(5^11 : ℕ) = vals φ t res11 := by
    rw [show (5^11 : ℕ) = 5^10 * 5 from rfl, pow_mul, h10]
    exact frob_step φ t hp _ [0,1,0,0,2,1,2,2,3,4,4] [3,3,2,4,2,3,3,3,4,1,0] _
      [3,1,4,3,1,2,1,2,4,4] [4,1,0,3,0,4,1,2,0,1] [2,4,0,2,2,2,0,2,2,0]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa [res11, vals] using h11

theorem modP_dvd : modP ∣ X^(5^11 : ℕ) - X := by
  let t := AdjoinRoot.root modP
  have h0 : vals (algebraMap (ZMod 5) (AdjoinRoot modP)) t modCoeffs = 0 := by
    rw [← aeval_dense, AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_self (f := modP)
  apply AdjoinRoot.mk_eq_zero.mp
  simp only [map_sub, map_pow, AdjoinRoot.mk_X]
  exact sub_eq_zero.mpr (frob_mod _ t h0)

theorem modP_irreducible : Irreducible modP := by
  have hdeg : modP.natDegree = 11 := (dense_monic (modCoeffs.take 11)).2
  apply irreducible_of_prime_degree (by decide : Nat.Prime 11) hdeg
  · simpa only [Nat.card_eq_fintype_card, ZMod.card] using modP_dvd
  · have h : ∀ z : ZMod 5, vals (RingHom.id (ZMod 5)) z modCoeffs ≠ 0 := by decide +kernel
    intro z
    simpa only [modP, eval_dense] using h z

theorem pRat_irreducible : Irreducible pRat := by
  have hm : pInt.map (Int.castRingHom (ZMod 5)) = modP := by
    rw [pInt, map_dense, modP]
    congr 1
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast pInt_monic.isPrimitive).mp
  exact Polynomial.Monic.irreducible_of_irreducible_map _ _ pInt_monic (hm.symm ▸ modP_irreducible)

end OMA.TrapezoidCounterexample

-- Coordinates, face weights, and exact certificates for the geometric data.
open Set

namespace OMA.TrapezoidCounterexample

def negCoeffs (cs : List ℤ) : List ℤ := cs.map Neg.neg
def subCoeffs (cs ds : List ℤ) : List ℤ := addCoeffs cs (negCoeffs ds)

theorem vv_add (x : ℝ) (cs ds : List ℤ) :
    vv x (addCoeffs cs ds) = vv x cs + vv x ds := vals_add _ _ _ _

theorem vv_mul (x : ℝ) (cs ds : List ℤ) :
    vv x (mulCoeffs cs ds) = vv x cs * vv x ds := vals_mul _ _ _ _

theorem vv_neg (x : ℝ) (cs : List ℤ) : vv x (negCoeffs cs) = -vv x cs := by
  induction cs with
  | nil => simp [vv, negCoeffs, vals]
  | cons c cs ih =>
    change vv x (-c :: negCoeffs cs) = _
    simp only [vv, vals, map_neg] at *
    rw [ih]
    ring

theorem vv_sub (x : ℝ) (cs ds : List ℤ) :
    vv x (subCoeffs cs ds) = vv x cs - vv x ds := by
  rw [subCoeffs, vv_add, vv_neg, sub_eq_add_neg]

def trim : List ℤ → List ℤ
  | [] => []
  | c :: cs =>
    let ts := trim cs
    if c = 0 ∧ ts = [] then [] else c :: ts

theorem vv_trim (x : ℝ) (cs : List ℤ) : vv x (trim cs) = vv x cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [trim]
    split
    · rename_i h
      rcases h with ⟨rfl, ht⟩
      rw [ht] at ih
      simp only [vv, vals, map_zero, zero_add] at *
      rw [← ih, mul_zero]
    · simp only [vv, vals] at *
      rw [ih]

structure PointData where
  d : List ℤ
  x : List ℤ
  y : List ℤ

def points : Fin 9 → PointData := ![
  ⟨[1], [0], [0]⟩,
  ⟨[1], [0, 1], [0]⟩,
  ⟨[1], [8024, -1], [1]⟩,
  ⟨[1], [0], [1]⟩,
  ⟨[0, 471376307290, -181850075, 23366, -1], [8228876599424, 2705240101227152, -1012823624652, 126413564, -5260], [7542020916640, -2909601200, 373856, -16]⟩,
  ⟨[514304787464, -192552093, 24033, -1], [514304787464, -192552093, 24033, -1], [471376307290, -181850075, 23366, -1]⟩,
  ⟨[8024, -1], [64360504, -16043, 1], [8022, -1]⟩,
  ⟨[64360504, -16045, 1], [514304787464, -192552093, 24033, -1], [64336498, -16042, 1]⟩,
  ⟨[3878368047478696572023808, -177479604361575356504768, 140127737673441547580, -46583350634627274, 8295975025248, -833207389, 44700, -1], [1078825032461300685130752, 359511148980930680767851584, -461337358286599465748296, 234872006148769704582, -63493780237693295, 9996841300009, -924549456, 46745, -1], [988776640639803991422720, -506649626787449581520, 82427263587694248, -675872162176, -1199612468, 125040, -4]⟩]

def faces : Fin 12 → Fin 3 → Fin 9 := ![![0,1,4], ![0,4,5], ![0,5,3], ![1,2,6], ![1,6,7], ![1,7,8], ![1,8,4], ![2,3,6], ![3,5,7], ![3,7,6], ![4,8,5], ![5,8,7]]
def weights : Fin 12 → ℕ := ![16, 5260, 1, 1, 29, 2037, 4, 2, 667, 1, 1, 5]

def detCoeffs (i j k : Fin 9) : List ℤ :=
  let a := points i
  let b := points j
  let c := points k
  addCoeffs
    (mulCoeffs a.d (subCoeffs (mulCoeffs b.x c.y) (mulCoeffs b.y c.x)))
    (addCoeffs
      (mulCoeffs a.x (subCoeffs (mulCoeffs b.y c.d) (mulCoeffs b.d c.y)))
      (mulCoeffs a.y (subCoeffs (mulCoeffs b.d c.x) (mulCoeffs b.x c.d))))

def denCoeffs (i j k : Fin 9) : List ℤ :=
  mulCoeffs (points i).d (mulCoeffs (points j).d (points k).d)

def faceRes (i : Fin 12) : List ℤ :=
  subCoeffs (detCoeffs (faces i 0) (faces i 1) (faces i 2))
    (mulCoeffs [weights i] (denCoeffs (faces i 0) (faces i 1) (faces i 2)))

def faceQuot : Fin 12 → List ℤ := ![[], [], [], [], [], [], [], [], [], [], [0, 471376307290, -181850075, 23366, -1], [-64360504, 16045, -1]]

theorem areaCert (i : Fin 12) :
    trim (faceRes i) = trim (mulCoeffs coeffs (faceQuot i)) := by
  revert i
  decide +kernel

theorem denCert (i : Fin 9) : 0 < lower A B M (points i).d := by
  revert i
  decide +kernel

theorem hullCert (i : Fin 9) :
    0 ≤ lower A B M (detCoeffs 0 1 i) ∧ 0 ≤ lower A B M (detCoeffs 1 2 i) ∧
    0 ≤ lower A B M (detCoeffs 2 3 i) ∧ 0 ≤ lower A B M (detCoeffs 3 0 i) := by
  revert i
  decide +kernel

def sep : Fin 12 → Fin 12 → Fin 9 × Fin 9 := ![
  ![(0,0), (0,4), (0,5), (6,1), (7,1), (4,1), (4,1), (3,6), (5,6), (3,7), (5,4), (5,4)],
  ![(0,0), (0,0), (0,5), (6,0), (7,0), (4,0), (4,0), (3,6), (5,6), (3,7), (5,4), (5,4)],
  ![(0,0), (0,0), (0,0), (3,1), (3,1), (3,1), (3,1), (3,1), (3,5), (3,1), (3,5), (3,5)],
  ![(0,0), (0,0), (0,0), (0,0), (1,6), (1,6), (1,6), (6,2), (0,6), (0,6), (0,6), (0,6)],
  ![(0,0), (0,0), (0,0), (0,0), (0,0), (1,7), (1,7), (3,6), (0,7), (7,6), (0,7), (0,7)],
  ![(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (1,8), (3,6), (5,7), (3,7), (0,8), (8,7)],
  ![(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (3,6), (5,6), (3,7), (4,8), (5,8)],
  ![(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (6,3), (6,3), (6,3), (6,3)],
  ![(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (3,7), (6,5), (7,5)],
  ![(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (6,7), (6,7)],
  ![(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (5,8)],
  ![(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]]

set_option maxHeartbeats 2000000 in
theorem sepCert (i j : Fin 12) (h : i < j) :
    (∀ k : Fin 3, 0 ≤ lower A B M (detCoeffs (sep i j).2 (sep i j).1 (faces i k))) ∧
    (∀ k : Fin 3, 0 ≤ lower A B M (detCoeffs (sep i j).1 (sep i j).2 (faces j k))) ∧
    (∃ k : Fin 3, 0 < lower A B M (detCoeffs (sep i j).1 (sep i j).2 (faces j k))) := by
  revert i j
  decide +kernel

theorem weightsPos (i : Fin 12) : 0 < weights i := by
  revert i
  decide +kernel

theorem weightsTotal : (∑ i, weights i) = 8024 := by
  simp [weights, Fin.sum_univ_succ]

end OMA.TrapezoidCounterexample

-- Interpret the homogeneous coordinates in the normalized trapezoid.
open MeasureTheory Polynomial Set

namespace OMA.TrapezoidCounterexample

open OMA.S_mo_26330 OMA.S_mo_26330.Helpers

noncomputable section

def ratio (x : ℝ) : ℝ := 8024 / x - 1

theorem ratio_pos {x : ℝ} (hx : x ∈ Icc lo hi) : 0 < ratio x := by
  have hp := lo_pos.trans_le hx.1
  have hq := hx.2.trans_lt hi_lt
  exact sub_pos.mpr ((lt_div_iff₀ hp).mpr (by simpa using hq))

def site (x : ℝ) (i : Fin 9) : Plane :=
  pt (vv x (points i).x / (x * vv x (points i).d)) (vv x (points i).y / vv x (points i).d)

@[simp] theorem site_zero (x : ℝ) : site x 0 = pt 0 0 := by
  norm_num [site, points, vv, vals]

@[simp] theorem site_one {x : ℝ} (hx : x ≠ 0) : site x 1 = pt 1 0 := by
  norm_num [site, points, vv, vals, hx]

theorem site_two {x : ℝ} (hx : x ≠ 0) : site x 2 = pt (ratio x) 1 := by
  change pt (vv x [8024,-1] / (x * vv x [1])) (vv x [1] / vv x [1]) = _
  norm_num [vv, vals, ratio]
  congr 1
  field_simp [hx]
  ring

@[simp] theorem site_three (x : ℝ) : site x 3 = pt 0 1 := by
  change pt (vv x [0] / (x * vv x [1])) (vv x [1] / vv x [1]) = _
  norm_num [vv, vals]

def v (x : ℝ) (i : Fin 12) (j : Fin 3) : Plane := site x (faces i j)

theorem site_den_pos {x : ℝ} (hx : x ∈ Icc lo hi) (i : Fin 9) :
    0 < vv x (points i).d := vv_pos hx (denCert i)

theorem det_eval {x : ℝ} (hx : x ∈ Icc lo hi) (i j k : Fin 9) :
    vv x (detCoeffs i j k) = orient (site x i) (site x j) (site x k) *
      (x * (vv x (points i).d * (vv x (points j).d * vv x (points k).d))) := by
  have h₀ := (lo_pos.trans_le hx.1).ne'
  have h₁ := (site_den_pos hx i).ne'
  have h₂ := (site_den_pos hx j).ne'
  have h₃ := (site_den_pos hx k).ne'
  simp only [detCoeffs, vv_add, vv_sub, vv_mul, orient, site, pt_apply_zero, pt_apply_one]
  field_simp
  ring

theorem det_den_pos {x : ℝ} (hx : x ∈ Icc lo hi) (i j k : Fin 9) :
    0 < x * (vv x (points i).d * (vv x (points j).d * vv x (points k).d)) :=
  mul_pos (lo_pos.trans_le hx.1)
    (mul_pos (site_den_pos hx i) (mul_pos (site_den_pos hx j) (site_den_pos hx k)))

theorem checked_orient_ge {x : ℝ} (hx : x ∈ Icc lo hi) {i j k : Fin 9}
    (h : 0 ≤ lower A B M (detCoeffs i j k)) :
    0 ≤ orient (site x i) (site x j) (site x k) := by
  have hp := vv_nonneg hx h
  rw [det_eval hx] at hp
  exact nonneg_of_mul_nonneg_left hp (det_den_pos hx i j k)

theorem checked_orient_pos {x : ℝ} (hx : x ∈ Icc lo hi) {i j k : Fin 9}
    (h : 0 < lower A B M (detCoeffs i j k)) :
    0 < orient (site x i) (site x j) (site x k) := by
  have hp := vv_pos hx h
  rw [det_eval hx] at hp
  exact pos_of_mul_pos_left hp (det_den_pos hx i j k).le

theorem site_mem {x : ℝ} (hx : x ∈ Icc lo hi) (i : Fin 9) : site x i ∈ T (ratio x) := by
  rw [T_eq_strip (ratio_pos hx).le]
  have h₀ := (lo_pos.trans_le hx.1).ne'
  obtain ⟨h01,h12,h23,h30⟩ := hullCert i
  have hb := checked_orient_ge hx h01
  have hr := checked_orient_ge hx h12
  have ht := checked_orient_ge hx h23
  have hl := checked_orient_ge hx h30
  rw [site_zero, site_one h₀] at hb
  rw [site_one h₀, site_two h₀] at hr
  rw [site_two h₀, site_three] at ht
  rw [site_three, site_zero] at hl
  simp only [orient, pt_apply_zero, pt_apply_one, sub_zero, sub_self,
    zero_mul, zero_sub, one_mul] at hb hr ht hl
  change (0 ≤ site x i 1 ∧ site x i 1 ≤ 1) ∧
    (0 ≤ site x i 0 ∧ site x i 0 ≤ 1 + (ratio x - 1) * site x i 1)
  have htop : 0 ≤ ratio x * (1 - site x i 1) := by linarith only [ht]
  exact ⟨⟨by linarith only [hb],
      sub_nonneg.mp (nonneg_of_mul_nonneg_right htop (ratio_pos hx))⟩,
    ⟨by linarith only [hl], by linarith only [hr]⟩⟩

theorem faces_disjoint {x : ℝ} (hx : x ∈ Icc lo hi) :
    Pairwise fun i j => Disjoint (interior (tri (v x i 0) (v x i 1) (v x i 2)))
      (interior (tri (v x j 0) (v x j 1) (v x j 2))) := by
  have aux (i j : Fin 12) (h : i < j) : Disjoint
      (interior (tri (v x i 0) (v x i 1) (v x i 2)))
      (interior (tri (v x j 0) (v x j 1) (v x j 2))) := by
    obtain ⟨hl, hr, k, hk⟩ := sepCert i j h
    let a := site x (sep i j).1
    let b := site x (sep i j).2
    have hleft (k : Fin 3) : orient a b (v x i k) ≤ 0 := by
      have hn : 0 ≤ orient b a (v x i k) := checked_orient_ge hx (hl k)
      rw [orient_swap] at hn
      exact neg_nonneg.mp hn
    have hright (k : Fin 3) : 0 ≤ orient a b (v x j k) := checked_orient_ge hx (hr k)
    have hs : 0 < orient a b (v x j k) := checked_orient_pos hx hk
    exact tri_sep (hleft 0) (hleft 1) (hleft 2) (hright 0) (hright 1) (hright 2) ⟨_,hs⟩
  intro i j h
  rcases lt_or_gt_of_ne h with h | h
  · exact aux i j h
  · exact (aux j i h).symm

theorem face_area {x : ℝ} (hx : x ∈ Icc lo hi) (hroot : aeval x pRat = 0) (i : Fin 12) :
    orient (v x i 0) (v x i 1) (v x i 2) = (weights i : ℝ) / x := by
  have hzero : vv x coeffs = 0 := by simpa only [aeval_def, rat_eval₂, vv] using hroot
  have hcert := congrArg (vv x) (areaCert i)
  simp only [vv_trim, vv_mul, hzero, zero_mul] at hcert
  have hn (n : ℕ) : vv x [↑n] = n := by simp [vv, vals]
  simp only [faceRes, vv_sub, vv_mul, denCoeffs, hn] at hcert
  rw [det_eval hx] at hcert
  let d := vv x (points (faces i 0)).d *
    (vv x (points (faces i 1)).d * vv x (points (faces i 2)).d)
  have hd : 0 < d := mul_pos (site_den_pos hx _) (mul_pos (site_den_pos hx _) (site_den_pos hx _))
  have hxd := det_den_pos hx (faces i 0) (faces i 1) (faces i 2)
  have he : orient (v x i 0) (v x i 1) (v x i 2) * (x * d) = (weights i : ℝ) * d :=
    sub_eq_zero.mp hcert
  calc
    _ = ((weights i : ℝ) * d) / (x * d) := (eq_div_iff hxd.ne').mpr he
    _ = _ := by
      field_simp [hd.ne', (lo_pos.trans_le hx.1).ne']

theorem counterexample_dissectible {x : ℝ} (hx : x ∈ Icc lo hi) (hroot : aeval x pRat = 0) :
    Equidissectible (T (ratio x)) := by
  apply weighted_dissection (ratio_pos hx).le (lo_pos.trans_le hx.1) (v x) weights weightsPos
    (fun i j => site_mem hx _) (faces_disjoint hx) (face_area hx hroot)
  rw [weightsTotal]
  push_cast
  unfold ratio
  ring

end

end OMA.TrapezoidCounterexample

open OMA.TrapezoidCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_26330.main) := by
  intro h
  obtain ⟨x, hx, hxP⟩ := exists_width
  obtain ⟨w, hwP, hw⟩ := exists_far_root
  have hw' : ((8024 : ℕ) : ℝ) < w.re := by simpa using hw
  obtain ⟨ha, z, hz, hneg⟩ :=
    ratio_conjugate pRat_monic pRat_irreducible hxP hwP (by decide) hw'
  exact h (ratio x) (ratio_pos hx) ha ⟨z, hz, hneg.le⟩ (counterexample_dissectible hx hxP)
