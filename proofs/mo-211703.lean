import OMAStatements.S_mo_211703
import Mathlib

namespace OMA.PolyTrace
open MeasureTheory Filter Set
open scoped Topology
open OMA.S_mo_211703

variable {n : ℕ}

theorem ray_val (B : Point →ₗ[ℝ] ℝ) (b : Frame) (s t : ℝ) :
    B (ray b (s, t)) = B (b 0) + s * B (b 1) + t * B (b 2) := by
  simp only [ray, map_add, map_smul, smul_eq_mul]

theorem ray_ne (b : Frame) (p : Plane) : ray b p ≠ 0 := by
  intro h
  have h1 := congrArg (fun v => b.repr v 0) h
  simp [ray, Module.Basis.repr_self, Finsupp.single_apply] at h1

theorem form_ext (b : Frame) {B C : Point →ₗ[ℝ] ℝ} (h0 : B (b 0) = C (b 0))
    (h1 : B (b 1) = C (b 1)) (h2 : B (b 2) = C (b 2)) : B = C := by
  apply b.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem poly_inj {A : Normals n} (hP : Poly A) {i j : Fin n} (h : i ≠ j) : A i ≠ A j := by
  intro e
  obtain ⟨v, hv, hv'⟩ := hP.2 i
  have := hv' j h.symm
  rw [← e, hv] at this
  exact lt_irrefl _ this

theorem noncol_pos {A : Normals n} (hP : Poly A) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {g1 g2 : ℝ} (hg : 0 < g1)
    (h : ∀ v, g1 * (A i v - A k v) = g2 * (A i v - A j v)) : False := by
  obtain ⟨vi, hi, hi'⟩ := hP.2 i
  obtain ⟨vj, hj, hj'⟩ := hP.2 j
  obtain ⟨vk, hk, hk'⟩ := hP.2 k
  have e1 := h vi
  have e2 := h vj
  have e3 := h vk
  rw [hi] at e1
  rw [hj] at e2
  rw [hk] at e3
  have a1 : 0 < 1 - A k vi := by linarith [hi' k hik.symm]
  have a2 : 0 < 1 - A j vi := by linarith [hi' j hij.symm]
  have b1 : 0 < 1 - A i vj := by linarith [hj' i hij]
  have b2 : 0 < 1 - A k vj := by linarith [hj' k hjk.symm]
  have c1 : 0 < 1 - A i vk := by linarith [hk' i hik]
  have c2 : 0 < 1 - A j vk := by linarith [hk' j hjk]
  have hg2 : 0 < g2 := by
    by_contra hn
    have h1 := mul_pos hg a1
    have h2 := mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) a2.le
    linarith
  have d1 : 0 < g1 - g2 := by
    by_contra hn
    have h1 := mul_pos hg b2
    have h2 := mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) b1.le
    linarith
  have d2 : 0 < g2 - g1 := by
    by_contra hn
    have h1 := mul_pos hg2 c2
    have h2 := mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) c1.le
    linarith
  linarith

theorem noncol {A : Normals n} (hP : Poly A) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {g1 g2 : ℝ} (hg : g1 ≠ 0)
    (h : ∀ v, g1 * (A i v - A k v) = g2 * (A i v - A j v)) : False := by
  rcases lt_or_gt_of_ne hg with h1 | h1
  · refine noncol_pos hP hij hik hjk (g1 := -g1) (g2 := -g2) (by linarith) ?_
    intro v
    linarith [h v]
  · exact noncol_pos hP hij hik hjk h1 h

theorem ae_affine {a c : ℝ} (h : ¬ (a = 0 ∧ c = 0)) : ∀ᵐ s : ℝ, a + s * c ≠ 0 := by
  by_cases hc : c = 0
  · refine ae_of_all _ fun s hs => h ⟨?_, hc⟩
    rw [hc, mul_zero, add_zero] at hs
    exact hs
  · have h0 : ∀ᵐ s : ℝ, s ∉ ({-a / c} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
    filter_upwards [h0] with s hs hs'
    apply hs
    rw [mem_singleton_iff, eq_div_iff hc]
    linarith

/-- Generic vertical sections: ties are transversal and never triple. -/
def Good (A : Normals n) (b : Frame) (s : ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ t, A i (ray b (s, t)) = A j (ray b (s, t)) →
    A i (b 2) - A j (b 2) ≠ 0 ∧
    ∀ k, k ≠ i → k ≠ j → A k (ray b (s, t)) ≠ A i (ray b (s, t))

theorem good_two {A : Normals n} (hP : Poly A) (b : Frame) (i j : Fin n) (h : i ≠ j) :
    ∀ᵐ s : ℝ, ∀ t, A i (ray b (s, t)) = A j (ray b (s, t)) → A i (b 2) - A j (b 2) ≠ 0 := by
  by_cases hc : A i (b 2) - A j (b 2) = 0
  · have h1 : ¬ (A i (b 0) - A j (b 0) = 0 ∧ A i (b 1) - A j (b 1) = 0) := by
      rintro ⟨h0, h1⟩
      exact poly_inj hP h (form_ext b (by linarith) (by linarith) (by linarith))
    filter_upwards [ae_affine h1] with s hs t ht _
    apply hs
    rw [ray_val, ray_val] at ht
    have : t * A i (b 2) = t * A j (b 2) := by rw [sub_eq_zero.1 hc]
    linarith
  · exact ae_of_all _ fun s t _ => hc

theorem good_three {A : Normals n} (hP : Poly A) (b : Frame) (i j k : Fin n) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    ∀ᵐ s : ℝ, ∀ t, A i (ray b (s, t)) = A j (ray b (s, t)) →
      A k (ray b (s, t)) ≠ A i (ray b (s, t)) := by
  by_cases h1 : A i (b 2) - A j (b 2) = 0
  · filter_upwards [good_two hP b i j hij] with s hs t ht _
    exact hs t ht h1
  have h3 : ¬ ((A i (b 0) - A j (b 0)) * (A i (b 2) - A k (b 2)) -
        (A i (b 0) - A k (b 0)) * (A i (b 2) - A j (b 2)) = 0 ∧
      (A i (b 1) - A j (b 1)) * (A i (b 2) - A k (b 2)) -
        (A i (b 1) - A k (b 1)) * (A i (b 2) - A j (b 2)) = 0) := by
    rintro ⟨e0, e1⟩
    have e : (A i (b 2) - A j (b 2)) • (A i - A k) = (A i (b 2) - A k (b 2)) • (A i - A j) := by
      apply form_ext b <;> simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul] <;>
        linarith
    refine noncol hP hij hik hjk h1 (g2 := A i (b 2) - A k (b 2)) ?_
    intro v
    have := congrArg (fun B : Point →ₗ[ℝ] ℝ => B v) e
    simpa only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul] using this
  filter_upwards [ae_affine h3] with s hs t ht hk
  apply hs
  rw [ray_val, ray_val] at ht
  rw [ray_val, ray_val] at hk
  have h4 : (A i (b 0) - A j (b 0)) + s * (A i (b 1) - A j (b 1)) +
      t * (A i (b 2) - A j (b 2)) = 0 := by linarith
  have h5 : (A i (b 0) - A k (b 0)) + s * (A i (b 1) - A k (b 1)) +
      t * (A i (b 2) - A k (b 2)) = 0 := by linarith
  linear_combination (A i (b 2) - A k (b 2)) * h4 - (A i (b 2) - A j (b 2)) * h5

theorem ae_good {A : Normals n} (hP : Poly A) (b : Frame) : ∀ᵐ s : ℝ, Good A b s := by
  have h2 : ∀ᵐ s : ℝ, ∀ i j, i ≠ j → ∀ t, A i (ray b (s, t)) = A j (ray b (s, t)) →
      A i (b 2) - A j (b 2) ≠ 0 := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases h : i = j
    · exact ae_of_all _ fun s h' => absurd h h'
    · filter_upwards [good_two hP b i j h] with s hs _
      exact hs
  have h3 : ∀ᵐ s : ℝ, ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ t,
      A i (ray b (s, t)) = A j (ray b (s, t)) → A k (ray b (s, t)) ≠ A i (ray b (s, t)) := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    rw [ae_all_iff]; intro k
    by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · filter_upwards [good_three hP b i j k h.1 h.2.1 h.2.2] with s hs _ _ _
      exact hs
    · exact ae_of_all _ fun s h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  filter_upwards [h2, h3] with s a c i j hij t ht
  exact ⟨a i j hij t ht, fun k hki hkj => c i j k hij hki.symm hkj.symm t ht⟩

/-! ### charts and cells -/

theorem chart_val {A : Normals n} (hP : Poly A) (o : Point) (b : Frame) {p : Plane} {i : Fin n}
    (h : ∀ j, A j (ray b p) ≤ A i (ray b p)) :
    0 < A i (ray b p) ∧ ∀ j, A j (chart o A b p - o) = (A i (ray b p))⁻¹ * A j (ray b p) := by
  haveI : Nonempty (Fin n) := ⟨i⟩
  have hs : (⨆ j, A j (ray b p)) = A i (ray b p) := by
    apply le_antisymm (ciSup_le h)
    exact le_ciSup (f := fun j => A j (ray b p)) (Set.finite_range _).bddAbove i
  refine ⟨?_, fun j => ?_⟩
  · obtain ⟨k, hk⟩ := hP.1 _ (ray_ne b p)
    exact lt_of_lt_of_le hk (h k)
  · rw [chart, add_sub_cancel_left, map_smul, smul_eq_mul, hs]

theorem cell_max {A : Normals n} {b : Frame} {p : Plane} {i : Fin n} (h : p ∈ cell A b i) :
    ∀ j, A j (ray b p) ≤ A i (ray b p) := by
  intro j
  by_cases hj : j = i
  · rw [hj]
  · exact (h.2 j hj).le

theorem scale_lt {a c : ℝ} (ha : 0 < a) (h : c < a) : a⁻¹ * c < 1 := by
  calc a⁻¹ * c < a⁻¹ * a := mul_lt_mul_of_pos_left h (inv_pos.2 ha)
    _ = 1 := inv_mul_cancel₀ ha.ne'

theorem chart_facet {A : Normals n} (hP : Poly A) (o : Point) (b : Frame) {p : Plane} {i : Fin n}
    (h : p ∈ cell A b i) : chart o A b p ∈ facet o A i := by
  obtain ⟨h0, hv⟩ := chart_val hP o b (cell_max h)
  refine ⟨?_, fun j hj => ?_⟩
  · rw [hv, inv_mul_cancel₀ h0.ne']
  · rw [hv]
    exact scale_lt h0 (h.2 j hj)

theorem chart_edge {A : Normals n} (hP : Poly A) (o : Point) (b : Frame) {p : Plane} {i j : Fin n}
    (hij : i ≠ j) (h : ∀ k, A k (ray b p) ≤ A i (ray b p)) (hj : A j (ray b p) = A i (ray b p))
    (hk : ∀ k, k ≠ i → k ≠ j → A k (ray b p) < A i (ray b p)) :
    chart o A b p ∈ edge o A i j := by
  obtain ⟨h0, hv⟩ := chart_val hP o b h
  refine ⟨hij, ?_, ?_, fun k h1 h2 => ?_⟩
  · rw [hv, inv_mul_cancel₀ h0.ne']
  · rw [hv, hj, inv_mul_cancel₀ h0.ne']
  · rw [hv]
    exact scale_lt h0 (hk k h1 h2)

theorem facet_unique {A : Normals n} {o x : Point} {i j : Fin n} (hi : x ∈ facet o A i)
    (hj : x ∈ facet o A j) : i = j := by
  by_contra h
  have := hj.2 i h
  rw [hi.1] at this
  exact lt_irrefl _ this

theorem cont_form (B : Point →ₗ[ℝ] ℝ) (b : Frame) : Continuous fun p : Plane => B (ray b p) := by
  have : (fun p : Plane => B (ray b p)) =
      fun p : Plane => B (b 0) + p.1 * B (b 1) + p.2 * B (b 2) := by
    funext p
    exact ray_val B b p.1 p.2
  rw [this]
  exact (continuous_const.add (continuous_fst.mul continuous_const)).add
    (continuous_snd.mul continuous_const)

theorem isOpen_square : IsOpen square := isOpen_Ioo.prod isOpen_Ioo

theorem isOpen_cell (A : Normals n) (b : Frame) (i : Fin n) : IsOpen (cell A b i) := by
  have : cell A b i = square ∩ ⋂ j, {p : Plane | j ≠ i → A j (ray b p) < A i (ray b p)} := by
    ext p
    simp only [cell, mem_setOf_eq, mem_inter_iff, mem_iInter]
  rw [this]
  refine isOpen_square.inter (isOpen_iInter_of_finite fun j => ?_)
  by_cases h : j = i
  · have e : {p : Plane | j ≠ i → A j (ray b p) < A i (ray b p)} = univ :=
      eq_univ_of_forall fun p h' => absurd h h'
    rw [e]
    exact isOpen_univ
  · have e : {p : Plane | j ≠ i → A j (ray b p) < A i (ray b p)} =
        {p : Plane | A j (ray b p) < A i (ray b p)} := by
      ext p
      exact ⟨fun h' => h' h, fun h' _ => h'⟩
    rw [e]
    exact isOpen_lt (cont_form _ b) (cont_form _ b)

theorem cell_sub (A : Normals n) (b : Frame) (i : Fin n) : cell A b i ⊆ square := fun _ h => h.1

theorem cont_pair (s : ℝ) : Continuous fun t : ℝ => ((s, t) : Plane) :=
  continuous_const.prodMk continuous_id

theorem isOpen_fiber {D : Set Plane} (h : IsOpen D) (s : ℝ) : IsOpen (fiber D s) :=
  h.preimage (cont_pair s)

theorem fiber_ord (A : Normals n) (b : Frame) (i : Fin n) (s : ℝ) :
    OrdConnected (fiber (cell A b i) s) := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  refine ⟨⟨hx.1.1, lt_of_lt_of_le hx.1.2.1 hz.1, lt_of_le_of_lt hz.2 hy.1.2.2⟩, fun j hj => ?_⟩
  have h1 := hx.2 j hj
  have h2 := hy.2 j hj
  rw [ray_val, ray_val] at h1 h2 ⊢
  rcases le_total (A j (b 2)) (A i (b 2)) with h | h
  · have := mul_nonneg (sub_nonneg.2 hz.1) (sub_nonneg.2 h)
    linarith
  · have := mul_nonneg (sub_nonneg.2 hz.2) (sub_nonneg.2 h)
    linarith

/-! ### one variable -/

theorem intble {g : ℝ → ℝ} (hg : MemLp g 2 volume) (a c : ℝ) : IntervalIntegrable g volume a c :=
  intervalIntegrable_iff.2
    (((hg.locallyIntegrable one_le_two).integrableOn_isCompact isCompact_uIcc).mono_set
      uIoc_subset_uIcc)

theorem cont_int {g : ℝ → ℝ} (hg : MemLp g 2 volume) :
    Continuous fun x : ℝ => ∫ r in (0 : ℝ)..x, g r :=
  intervalIntegral.continuous_primitive (intble hg) 0

theorem cont_prim {g : ℝ → ℝ} (hg : MemLp g 2 volume) (c : ℝ) : Continuous (prim g c) :=
  continuous_const.add (cont_int hg)

theorem eq_closure {U : Set ℝ} (hU : IsOpen U) {v w : ℝ → ℝ} (hv : Continuous v)
    (hw : Continuous w) (h : v =ᵐ[volume.restrict U] w) {t : ℝ} (ht : t ∈ closure U) :
    v t = w t :=
  (Measure.eqOn_open_of_ae_eq h hU hv.continuousOn hw.continuousOn).closure hv hw ht

theorem glue {W : Set ℝ} (hW : IsPreconnected W) (H : ℝ → ℝ)
    (h : ∀ t ∈ W, ∃ c, ∃ U, IsOpen U ∧ t ∈ U ∧ ∀ᵐ x : ℝ, x ∈ U → H x = c) :
    ∃ c, ∀ᵐ x : ℝ, x ∈ W → H x = c := by
  rcases W.eq_empty_or_nonempty with hE | ⟨t0, ht0⟩
  · refine ⟨0, ae_of_all _ fun x hx => ?_⟩
    rw [hE] at hx
    exact absurd hx (notMem_empty x)
  choose! C U hU htU hae using h
  have key : ∀ x ∈ W, ∀ y ∈ W, (U x ∩ U y).Nonempty → C x = C y := by
    intro x hx y hy hne
    by_contra hxy
    have h0 : volume (U x ∩ U y) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae x hx, hae y hy] with z h1 h2 hz
      exact hxy ((h1 hz.1).symm.trans (h2 hz.2))
    exact (((hU x hx).inter (hU y hy)).measure_pos volume hne).ne' h0
  have hall : ∀ x ∈ W, C x = C t0 := by
    intro x hx
    by_contra hne
    have hA : IsOpen (⋃ z ∈ {z | z ∈ W ∧ C z = C t0}, U z) :=
      isOpen_biUnion fun z hz => hU z hz.1
    have hB : IsOpen (⋃ z ∈ {z | z ∈ W ∧ C z ≠ C t0}, U z) :=
      isOpen_biUnion fun z hz => hU z hz.1
    obtain ⟨y, _, hy1, hy2⟩ := hW _ _ hA hB
      (by
        intro z hz
        by_cases hc : C z = C t0
        · exact Or.inl (mem_biUnion (show z ∈ {z | z ∈ W ∧ C z = C t0} from ⟨hz, hc⟩) (htU z hz))
        · exact Or.inr (mem_biUnion (show z ∈ {z | z ∈ W ∧ C z ≠ C t0} from ⟨hz, hc⟩) (htU z hz)))
      ⟨t0, ht0, mem_biUnion (show t0 ∈ {z | z ∈ W ∧ C z = C t0} from ⟨ht0, rfl⟩) (htU t0 ht0)⟩
      ⟨x, hx, mem_biUnion (show x ∈ {z | z ∈ W ∧ C z ≠ C t0} from ⟨hx, hne⟩) (htU x hx)⟩
    simp only [mem_iUnion] at hy1 hy2
    obtain ⟨z1, hz1, hm1⟩ := hy1
    obtain ⟨z2, hz2, hm2⟩ := hy2
    exact hz2.2 ((key z2 hz2.1 z1 hz1.1 ⟨y, hm2, hm1⟩).trans hz1.2)
  refine ⟨C t0, ?_⟩
  rw [ae_iff]
  apply measure_null_of_locally_null
  intro x hx
  have hxW : x ∈ W := by
    by_contra hn
    exact hx fun h' => absurd h' hn
  refine ⟨_, inter_mem_nhdsWithin _ ((hU x hxW).mem_nhds (htU x hxW)), ?_⟩
  refine measure_mono_null ?_ (ae_iff.1 (hae x hxW))
  rintro z ⟨hz1, hz2⟩ hz3
  exact hz1 fun _ => (hz3 hz2).trans (hall x hxW)

theorem closure_side {F : Set ℝ} {t e g : ℝ} (he : 0 < e) (hg : g ≠ 0)
    (h : ∀ x ∈ Ioo (t - e) (t + e), 0 < g * (x - t) → x ∈ F) : t ∈ closure F := by
  rcases lt_or_gt_of_ne hg with hg | hg
  · have hs : Ioo (t - e) t ⊆ F := fun x hx =>
      h x ⟨hx.1, by linarith [hx.2]⟩ (mul_pos_of_neg_of_neg hg (by linarith [hx.2]))
    apply closure_mono hs
    rw [closure_Ioo (sub_lt_self t he).ne]
    exact ⟨by linarith, le_refl t⟩
  · have hs : Ioo t (t + e) ⊆ F := fun x hx =>
      h x ⟨by linarith [hx.1], hx.2⟩ (mul_pos hg (by linarith [hx.1]))
    apply closure_mono hs
    rw [closure_Ioo (lt_add_of_pos_right t he).ne]
    exact ⟨le_refl t, by linarith⟩

/-- On an interval where the two densities agree, the two primitives differ by a constant. -/
theorem prim_diff {F : Set ℝ} (hF : OrdConnected F) {g g' : ℝ → ℝ} (hg : MemLp g 2 volume)
    (hg' : MemLp g' 2 volume) (h : ∀ x ∈ F, g x = g' x) (c : ℝ) {x y : ℝ} (hx : x ∈ F)
    (hy : y ∈ F) :
    prim g c x - ∫ r in (0 : ℝ)..x, g' r = prim g c y - ∫ r in (0 : ℝ)..y, g' r := by
  have e1 := intervalIntegral.integral_interval_sub_left (intble hg 0 x) (intble hg 0 y)
  have e2 := intervalIntegral.integral_interval_sub_left (intble hg' 0 x) (intble hg' 0 y)
  have e3 : ∫ r in y..x, g r = ∫ r in y..x, g' r :=
    intervalIntegral.integral_congr fun r hr => h r (hF.uIcc_subset hy hx hr)
  show (c + ∫ r in (0 : ℝ)..x, g r) - _ = (c + ∫ r in (0 : ℝ)..y, g r) - _
  linarith

/-! ### restriction -/

theorem sect_eq {A : Normals n} (hP : Poly A) (o : Point) (b : Frame) (i : Fin n)
    {u f : Point → ℝ} (h : EqOn u f (facet o A i)) (s : ℝ) {w : ℝ → ℝ}
    (hw : line (u ∘ chart o A b) s =ᵐ[volume.restrict (fiber square s)] w) :
    line (f ∘ chart o A b) s =ᵐ[volume.restrict (fiber (cell A b i) s)] w := by
  have h1 : ∀ᵐ t ∂volume.restrict (fiber (cell A b i) s), line (u ∘ chart o A b) s t = w t :=
    ae_restrict_of_ae_restrict_of_subset (fun t ht => cell_sub A b i ht) hw
  filter_upwards [h1, ae_restrict_mem (isOpen_fiber (isOpen_cell A b i) s).measurableSet]
    with t h2 h3
  rw [← h2]
  exact (h (chart_facet hP o b h3)).symm

theorem forward {A : Normals n} (hP : Poly A) (o : Point) (f : Fin n → Point → ℝ) (u : Point → ℝ)
    (hu : SurfaceH1 o A u) (h : ∀ i, EqOn u (f i) (facet o A i)) :
    FaceH1 o A f ∧ Compatible o A f := by
  constructor
  · intro i b
    obtain ⟨hm, G, hG, hae⟩ := hu b
    refine ⟨?_, G, hG, ?_⟩
    · refine MemLp.ae_eq ?_ (hm.mono_measure (Measure.restrict_mono (cell_sub A b i) le_rfl))
      exact ae_restrict_of_forall_mem (isOpen_cell A b i).measurableSet fun p hp =>
        h i (chart_facet hP o b hp)
    · filter_upwards [hae] with s hs
      obtain ⟨h1, c, hc⟩ := hs
      exact ⟨h1, c, sect_eq hP o b i (h i) s hc⟩
  · intro b i j
    obtain ⟨hm, G, hG, hae⟩ := hu b
    filter_upwards [hae] with s hs t _ _
    obtain ⟨h1, c, hc⟩ := hs
    exact ⟨prim (line G s) c t,
      ⟨prim (line G s) c, cont_prim h1 c, sect_eq hP o b i (h i) s hc, rfl⟩,
      ⟨prim (line G s) c, cont_prim h1 c, sect_eq hP o b j (h j) s hc, rfl⟩⟩

/-! ### gluing -/

theorem exists_top {A : Normals n} (hP : Poly A) (b : Frame) (p : Plane) :
    ∃ i, ∀ j, A j (ray b p) ≤ A i (ray b p) := by
  obtain ⟨k, _⟩ := hP.1 _ (ray_ne b p)
  haveI : Nonempty (Fin n) := ⟨k⟩
  exact Finite.exists_max fun j => A j (ray b p)

theorem fiber_square_conn (s : ℝ) : IsPreconnected (fiber square s) := by
  by_cases h : s ∈ window
  · have : fiber square s = Ioo (-1) 1 := by
      ext t
      exact ⟨fun ht => ht.2, fun ht => ⟨h, ht⟩⟩
    rw [this]
    exact isPreconnected_Ioo
  · have : fiber square s = ∅ := eq_empty_of_forall_notMem fun t ht => h ht.1
    rw [this]
    exact isPreconnected_empty

theorem section_glue {A : Normals n} (hP : Poly A) (o : Point) (b : Frame) {s : ℝ}
    (hgood : Good A b s) (φ : ℝ → ℝ) (ψ γ : Fin n → ℝ → ℝ) (g : ℝ → ℝ) (c : Fin n → ℝ)
    (hg : MemLp g 2 volume) (hγ : ∀ i, MemLp (γ i) 2 volume)
    (hgγ : ∀ i, ∀ x ∈ fiber (cell A b i) s, γ i x = g x)
    (hφ : ∀ i, ∀ x ∈ fiber (cell A b i) s, φ x = ψ i x)
    (hψ : ∀ i, ψ i =ᵐ[volume.restrict (fiber (cell A b i) s)] prim (γ i) (c i))
    (htr : ∀ i j t, (s, t) ∈ square → chart o A b (s, t) ∈ edge o A i j → ∃ z,
      (∃ v : ℝ → ℝ, Continuous v ∧ ψ i =ᵐ[volume.restrict (fiber (cell A b i) s)] v ∧ v t = z) ∧
      (∃ v : ℝ → ℝ, Continuous v ∧ ψ j =ᵐ[volume.restrict (fiber (cell A b j) s)] v ∧ v t = z)) :
    ∃ d, φ =ᵐ[volume.restrict (fiber square s)] prim g d := by
  have hop : ∀ i, IsOpen (fiber (cell A b i) s) := fun i => isOpen_fiber (isOpen_cell A b i) s
  let K : Fin n → ℝ → ℝ := fun i x => prim (γ i) (c i) x - ∫ r in (0 : ℝ)..x, g r
  have hKc : ∀ i, Continuous (K i) := fun i => (cont_prim (hγ i) (c i)).sub (cont_int hg)
  have hKe : ∀ i, ∀ x ∈ fiber (cell A b i) s, ∀ y ∈ fiber (cell A b i) s, K i x = K i y :=
    fun i x hx y hy => prim_diff (fiber_ord A b i s) (hγ i) hg (hgγ i) (c i) hx hy
  have hKcl : ∀ i, ∀ x ∈ fiber (cell A b i) s, ∀ t ∈ closure (fiber (cell A b i) s),
      K i x = K i t := by
    intro i x hx t ht
    have h1 : EqOn (K i) (fun _ => K i x) (fiber (cell A b i) s) := fun y hy => hKe i y hy x hx
    exact ((h1.closure (hKc i) continuous_const) ht).symm
  have hH : ∀ i, ∀ᵐ x : ℝ, x ∈ fiber (cell A b i) s →
      φ x - ∫ r in (0 : ℝ)..x, g r = K i x := by
    intro i
    have h1 := (ae_restrict_iff' (hop i).measurableSet).1 (hψ i)
    filter_upwards [h1] with x hx hm
    show φ x - _ = prim (γ i) (c i) x - _
    rw [hφ i x hm, hx hm]
  have hloc : ∀ t ∈ fiber square s, ∃ d, ∃ U, IsOpen U ∧ t ∈ U ∧
      ∀ᵐ x : ℝ, x ∈ U → φ x - ∫ r in (0 : ℝ)..x, g r = d := by
    intro t ht
    obtain ⟨i, hi⟩ := exists_top hP b (s, t)
    by_cases hj : ∃ j, j ≠ i ∧ A j (ray b (s, t)) = A i (ray b (s, t))
    · obtain ⟨j, hji, hje⟩ := hj
      obtain ⟨hslope, hthird⟩ := hgood i j hji.symm t hje.symm
      have hstrict : ∀ k, k ≠ i → k ≠ j → A k (ray b (s, t)) < A i (ray b (s, t)) :=
        fun k h1 h2 => lt_of_le_of_ne (hi k) (hthird k h1 h2)
      have hev : ∀ᶠ x in 𝓝 t, x ∈ fiber square s ∧ ∀ k, k ≠ i → k ≠ j →
          A k (ray b (s, x)) < A i (ray b (s, x)) ∧ A k (ray b (s, x)) < A j (ray b (s, x)) := by
        have hsq : ∀ᶠ x in 𝓝 t, x ∈ fiber square s := (isOpen_fiber isOpen_square s).mem_nhds ht
        refine hsq.and ?_
        rw [eventually_all]
        intro k
        by_cases h1 : k = i
        · exact Eventually.of_forall fun x h' => absurd h1 h'
        by_cases h2 : k = j
        · exact Eventually.of_forall fun x _ h' => absurd h2 h'
        have c1 : ∀ m, Continuous fun x : ℝ => A m (ray b (s, x)) :=
          fun m => (cont_form (A m) b).comp (cont_pair s)
        have e1 : ∀ᶠ x in 𝓝 t, A k (ray b (s, x)) < A i (ray b (s, x)) :=
          (isOpen_lt (c1 k) (c1 i)).mem_nhds (hstrict k h1 h2)
        have e2 : ∀ᶠ x in 𝓝 t, A k (ray b (s, x)) < A j (ray b (s, x)) :=
          (isOpen_lt (c1 k) (c1 j)).mem_nhds (by
            show A k (ray b (s, t)) < A j (ray b (s, t))
            rw [hje]
            exact hstrict k h1 h2)
        filter_upwards [e1, e2] with x h3 h4 _ _
        exact ⟨h3, h4⟩
      obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hev
      have hnear : ∀ x ∈ Ioo (t - e) (t + e), x ∈ fiber square s ∧ ∀ k, k ≠ i → k ≠ j →
          A k (ray b (s, x)) < A i (ray b (s, x)) ∧ A k (ray b (s, x)) < A j (ray b (s, x)) := by
        intro x hx
        apply hball
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hdiff : ∀ x, A i (ray b (s, x)) - A j (ray b (s, x)) =
          (A i (b 2) - A j (b 2)) * (x - t) := by
        intro x
        have h0 := hje
        rw [ray_val, ray_val] at h0 ⊢
        linarith
      have hini : ∀ x ∈ Ioo (t - e) (t + e), 0 < (A i (b 2) - A j (b 2)) * (x - t) →
          x ∈ fiber (cell A b i) s := by
        intro x hx hpos
        refine ⟨(hnear x hx).1, fun k hk => ?_⟩
        by_cases hkj : k = j
        · rw [hkj]
          linarith [hdiff x]
        · exact ((hnear x hx).2 k hk hkj).1
      have hinj : ∀ x ∈ Ioo (t - e) (t + e), 0 < (A j (b 2) - A i (b 2)) * (x - t) →
          x ∈ fiber (cell A b j) s := by
        intro x hx hpos
        refine ⟨(hnear x hx).1, fun k hk => ?_⟩
        by_cases hki : k = i
        · rw [hki]
          linarith [hdiff x]
        · exact ((hnear x hx).2 k hki hk).2
      have hcli : t ∈ closure (fiber (cell A b i) s) := closure_side he hslope hini
      have hclj : t ∈ closure (fiber (cell A b j) s) :=
        closure_side he (fun h0 => hslope (by linarith)) hinj
      obtain ⟨z, ⟨v, hv, hv1, hv2⟩, ⟨w, hw, hw1, hw2⟩⟩ :=
        htr i j t ht (chart_edge hP o b hji.symm hi hje hstrict)
      have ei : v t = prim (γ i) (c i) t :=
        eq_closure (hop i) hv (cont_prim (hγ i) (c i)) (hv1.symm.trans (hψ i)) hcli
      have ej : w t = prim (γ j) (c j) t :=
        eq_closure (hop j) hw (cont_prim (hγ j) (c j)) (hw1.symm.trans (hψ j)) hclj
      have hKK : K j t = K i t := by
        show prim (γ j) (c j) t - _ = prim (γ i) (c i) t - _
        rw [← ei, ← ej, hv2, hw2]
      refine ⟨K i t, Ioo (t - e) (t + e), isOpen_Ioo, ⟨by linarith, by linarith⟩, ?_⟩
      have hne : ∀ᵐ x : ℝ, x ∉ ({t} : Set ℝ) :=
        measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
      filter_upwards [hH i, hH j, hne] with x h1 h2 h3 hx
      have hxt : x - t ≠ 0 := fun h0 => h3 (mem_singleton_iff.2 (sub_eq_zero.1 h0))
      rcases lt_or_gt_of_ne (mul_ne_zero hslope hxt) with h4 | h4
      · have hm := hinj x hx (by linarith)
        rw [h2 hm, hKcl j x hm t hclj, hKK]
      · have hm := hini x hx h4
        rw [h1 hm, hKcl i x hm t hcli]
    · have hm : t ∈ fiber (cell A b i) s :=
        ⟨ht, fun j hji => lt_of_le_of_ne (hi j) fun h' => hj ⟨j, hji, h'⟩⟩
      refine ⟨K i t, _, hop i, hm, ?_⟩
      filter_upwards [hH i] with x hx hxm
      rw [hx hxm]
      exact hKe i x hxm t hm
  obtain ⟨d, hd⟩ := glue (fiber_square_conn s)
    (fun x => φ x - ∫ r in (0 : ℝ)..x, g r) hloc
  refine ⟨d, (ae_restrict_iff' (isOpen_fiber isOpen_square s).measurableSet).2 ?_⟩
  filter_upwards [hd] with x hx hm
  have h0 : φ x - ∫ r in (0 : ℝ)..x, g r = d := hx hm
  show φ x = d + ∫ r in (0 : ℝ)..x, g r
  linarith

theorem ae_cover {A : Normals n} (hP : Poly A) (b : Frame) :
    ∀ᵐ p : Plane, p ∈ square → ∃ i, p ∈ cell A b i := by
  have hmeas : MeasurableSet {p : Plane | p ∈ square → ∃ i, p ∈ cell A b i} := by
    have : {p : Plane | p ∈ square → ∃ i, p ∈ cell A b i} = squareᶜ ∪ ⋃ i, cell A b i := by
      ext p
      simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_iUnion]
      exact imp_iff_not_or
    rw [this]
    exact isOpen_square.measurableSet.compl.union
      (MeasurableSet.iUnion fun i => (isOpen_cell A b i).measurableSet)
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hmeas]
  filter_upwards [ae_good hP b] with s hs
  have h1 : ∀ᵐ t : ℝ, ∀ i j, i ≠ j → A i (ray b (s, t)) ≠ A j (ray b (s, t)) := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact ae_of_all _ fun t h' => absurd hij h'
    by_cases hc : A i (b 2) - A j (b 2) = 0
    · exact ae_of_all _ fun t _ ht => (hs i j hij t ht).1 hc
    have h2 : ¬ ((A i (b 0) - A j (b 0)) + s * (A i (b 1) - A j (b 1)) = 0 ∧
        A i (b 2) - A j (b 2) = 0) := fun h => hc h.2
    filter_upwards [ae_affine h2] with t ht _ he
    apply ht
    rw [ray_val, ray_val] at he
    linarith
  filter_upwards [h1] with t ht hsq
  obtain ⟨i, hi⟩ := exists_top hP b (s, t)
  exact ⟨i, hsq, fun j hj => lt_of_le_of_ne (hi j) (ht j i hj)⟩

open Classical in
theorem backward {A : Normals n} (hP : Poly A) (o : Point) (f : Fin n → Point → ℝ)
    (hF : FaceH1 o A f) (hC : Compatible o A f) :
    ∃ u : Point → ℝ, SurfaceH1 o A u ∧ ∀ i, EqOn u (f i) (facet o A i) := by
  let u : Point → ℝ := fun x =>
    if h : ∃ i, x ∈ facet o A i then f (Classical.choose h) x else 0
  have hu : ∀ i, EqOn u (f i) (facet o A i) := by
    intro i x hx
    have h : ∃ i, x ∈ facet o A i := ⟨i, hx⟩
    have h1 : Classical.choose h = i := facet_unique (Classical.choose_spec h) hx
    show (if h : ∃ i, x ∈ facet o A i then f (Classical.choose h) x else 0) = f i x
    rw [dif_pos h, h1]
  refine ⟨u, ?_, hu⟩
  intro b
  have hF' : ∀ i, MemLp (f i ∘ chart o A b) 2 (volume.restrict (cell A b i)) ∧
      ∃ G : Plane → ℝ, MemLp G 2 volume ∧ ∀ᵐ s : ℝ, MemLp (line G s) 2 volume ∧
        ∃ c : ℝ, line (f i ∘ chart o A b) s =ᵐ[volume.restrict (fiber (cell A b i) s)]
          prim (line G s) c := fun i => hF i b
  choose hm G hG hae using hF'
  have hmeas : ∀ i, MeasurableSet (cell A b i) := fun i => (isOpen_cell A b i).measurableSet
  have hdisj : ∀ i, ∀ p ∈ cell A b i, ∀ j, j ≠ i → p ∉ cell A b j := by
    intro i p hp j hj hp'
    exact lt_asymm (hp.2 j hj) (hp'.2 i hj.symm)
  have hsum : ∀ (φ : Fin n → Plane → ℝ) i, ∀ p ∈ cell A b i,
      ∑ j, (cell A b j).indicator (φ j) p = φ i p := by
    intro φ i p hp
    rw [Finset.sum_eq_single i]
    · exact indicator_of_mem hp _
    · intro j _ hj
      exact indicator_of_notMem (hdisj i p hp j hj) _
    · intro h
      exact absurd (Finset.mem_univ i) h
  refine ⟨?_, fun p => ∑ i, (cell A b i).indicator (G i) p,
    memLp_finsetSum _ fun i _ => (hG i).indicator (hmeas i), ?_⟩
  · have h1 : MemLp (fun p => ∑ i, (cell A b i).indicator (f i ∘ chart o A b) p) 2 volume :=
      memLp_finsetSum _ fun i _ => (memLp_indicator_iff_restrict (hmeas i)).2 (hm i)
    refine MemLp.ae_eq ?_ (h1.restrict square)
    refine (ae_restrict_iff' isOpen_square.measurableSet).2 ?_
    filter_upwards [ae_cover hP b] with p hp hsq
    obtain ⟨i, hi⟩ := hp hsq
    exact (hsum (fun i => f i ∘ chart o A b) i p hi).trans (hu i (chart_facet hP o b hi)).symm
  · have hae' := ae_all_iff.2 hae
    have hC' : ∀ᵐ s : ℝ, ∀ i j, ∀ t : ℝ, (s, t) ∈ square →
        chart o A b (s, t) ∈ edge o A i j → ∃ z : ℝ,
          TraceAt (cell A b i) (f i ∘ chart o A b) s t z ∧
          TraceAt (cell A b j) (f j ∘ chart o A b) s t z := by
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro j
      exact hC b i j
    filter_upwards [hae', hC', ae_good hP b] with s h1 h2 h3
    choose hγ c hc using h1
    have hline : MemLp (line (fun p => ∑ i, (cell A b i).indicator (G i) p) s) 2 volume := by
      have h4 : MemLp (fun t => ∑ i, (fiber (cell A b i) s).indicator (line (G i) s) t) 2 volume :=
        memLp_finsetSum _ fun i _ =>
          (hγ i).indicator (isOpen_fiber (isOpen_cell A b i) s).measurableSet
      have h5 : line (fun p => ∑ i, (cell A b i).indicator (G i) p) s =
          fun t => ∑ i, (fiber (cell A b i) s).indicator (line (G i) s) t := by
        funext t
        simp only [line]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases ht : ((s, t) : Plane) ∈ cell A b i
        · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ fiber (cell A b i) s from ht)]
          rfl
        · rw [indicator_of_notMem ht,
            indicator_of_notMem (show t ∉ fiber (cell A b i) s from ht)]
      rw [h5]
      exact h4
    refine ⟨hline, ?_⟩
    exact section_glue hP o b h3 (line (u ∘ chart o A b) s)
      (fun i => line (f i ∘ chart o A b) s) (fun i => line (G i) s) _ c hline hγ
      (fun i x hx => (hsum G i (s, x) hx).symm)
      (fun i x hx => hu i (chart_facet hP o b hx)) hc h2

end OMA.PolyTrace

theorem OMA.solution : type_of% @OMA.S_mo_211703.main := by
  intro n o A hP f
  constructor
  · rintro ⟨u, hu, h⟩
    exact OMA.PolyTrace.forward hP o f u hu h
  · rintro ⟨hF, hC⟩
    exact OMA.PolyTrace.backward hP o f hF hC
