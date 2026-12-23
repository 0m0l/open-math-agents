import OMAStatements.S_mo_41063
import Mathlib

namespace OMA.P41063

open MeasureTheory Filter Topology Metric Set
open scoped Pointwise

/-! ### Part 1: convex geometry -/

section geom

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `p + t v` is an interior point of the convex set `C` and `p` is in its closure, then so
is `p + s v` for `0 < s ≤ t`. -/
theorem ray_mono {C : Set E} (hconv : Convex ℝ C) {p v : E} (hp : p ∈ closure C) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (h : p + t • v ∈ interior C) : p + s • v ∈ interior C := by
  have ht : 0 < t := hs.trans_le hst
  have key := hconv.add_smul_sub_mem_interior' hp h (t := s / t)
    ⟨div_pos hs ht, (div_le_one ht).2 hst⟩
  have e : p + (s / t) • (p + t • v - p) = p + s • v := by
    rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht.ne']
  rwa [e] at key

variable [CompleteSpace E]

/-- A functional that is strictly below its value at `p` on the interior of `C` is given by a
nonzero vector `w` with `⟪w, x⟫ ≤ ⟪w, p⟫` on `C`. -/
theorem normal_of_functional {C : Set E} (hconv : Convex ℝ C) (hint : (interior C).Nonempty)
    {p : E} (f : StrongDual ℝ E) (hf : ∀ x ∈ interior C, f x < f p) :
    ∃ w : E, (∀ x, inner ℝ w x = f x) ∧ w ≠ 0 ∧ ∀ x ∈ C, inner ℝ w x ≤ inner ℝ w p := by
  have hw : ∀ x, inner ℝ ((InnerProductSpace.toDual ℝ E).symm f) x = f x :=
    fun x => InnerProductSpace.toDual_symm_apply
  refine ⟨(InnerProductSpace.toDual ℝ E).symm f, hw, ?_, ?_⟩
  · intro h
    obtain ⟨x, hx⟩ := hint
    have h1 := hf x hx
    have e : ∀ y, f y = 0 := fun y => by rw [← hw y, h, inner_zero_left]
    rw [e x, e p] at h1
    exact lt_irrefl _ h1
  · intro x hx
    rw [hw, hw]
    have hcl : x ∈ closure (interior C) := by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure hx
    have hclosed : IsClosed {y | f y ≤ f p} := isClosed_le f.continuous continuous_const
    exact closure_minimal (fun y hy => (hf y hy).le) hclosed hcl

/-- If all supporting hyperplanes of `C` at the boundary point `p` coincide, then the cone of
directions pointing from `p` into the interior of `C` is an open half-space. -/
theorem halfspace {C : Set E} (hconv : Convex ℝ C) (hint : (interior C).Nonempty) {p : E}
    (hp : p ∈ frontier C)
    (huniq : ∀ u w : E, u ≠ 0 → w ≠ 0 → (∀ x ∈ C, inner ℝ u x ≤ inner ℝ u p) →
      (∀ x ∈ C, inner ℝ w x ≤ inner ℝ w p) →
      {x | inner ℝ u x = inner ℝ u p} = {x | inner ℝ w x = inner ℝ w p}) :
    ∃ u : E, u ≠ 0 ∧ (∀ x ∈ C, inner ℝ u x ≤ inner ℝ u p) ∧
      ∀ v : E, inner ℝ u v < 0 → ∃ t : ℝ, 0 < t ∧ p + t • v ∈ interior C := by
  have hpn : p ∉ interior C := hp.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hpn
  obtain ⟨u, huf, hu0, huC⟩ := normal_of_functional hconv hint f hf
  refine ⟨u, hu0, huC, ?_⟩
  intro v hv
  by_contra hcon
  push Not at hcon
  have hray : Convex ℝ {y | ∃ t : ℝ, 0 ≤ t ∧ y = p + t • v} := by
    rintro _ ⟨t1, ht1, rfl⟩ _ ⟨t2, ht2, rfl⟩ a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    exact ⟨a * t1 + (1 - a) * t2, by positivity, by module⟩
  have hdisj : Disjoint (interior C) {y | ∃ t : ℝ, 0 ≤ t ∧ y = p + t • v} := by
    rw [Set.disjoint_left]
    rintro _ hy ⟨t, ht, rfl⟩
    rcases ht.eq_or_lt with h | h
    · rw [← h, zero_smul, add_zero] at hy
      exact hpn hy
    · exact hcon t h hy
  obtain ⟨g, c, hg1, hg2⟩ :=
    geometric_hahn_banach_open hconv.interior isOpen_interior hray hdisj
  have hcp : c ≤ g p := hg2 p ⟨0, le_rfl, by simp⟩
  have hgv : c ≤ g p + g v := by
    have h := hg2 (p + v) ⟨1, zero_le_one, by simp⟩
    simpa using h
  have hg : ∀ x ∈ interior C, g x < g p := fun x hx => (hg1 x hx).trans_le hcp
  have hpc : g p ≤ c := by
    have hcl : p ∈ closure (interior C) := by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
      exact hp.1
    have hclosed : IsClosed {y | g y ≤ c} := isClosed_le g.continuous continuous_const
    exact closure_minimal (fun y hy => (hg1 y hy).le) hclosed hcl
  obtain ⟨w, hwg, hw0, hwC⟩ := normal_of_functional hconv hint g hg
  have hH := huniq u w hu0 hw0 huC hwC
  have huu : inner ℝ u u ≠ 0 := fun h => hu0 (inner_self_eq_zero.1 h)
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = inner ℝ w u / inner ℝ u u := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : E, z = w - k • u := ⟨_, rfl⟩
  have hz1 : inner ℝ u z = 0 := by
    rw [hz, inner_sub_right, inner_smul_right, hk, real_inner_comm u w]
    field_simp
    ring
  have hmem : p + z ∈ {x | inner ℝ u x = inner ℝ u p} := by
    simp [inner_add_right, hz1]
  rw [hH] at hmem
  have hz2 : inner ℝ w z = 0 := by simpa [inner_add_right] using hmem
  have hzz : inner ℝ z z = 0 := by
    have h : inner ℝ z z = inner ℝ (w - k • u) z := by rw [← hz]
    rw [h, inner_sub_left, real_inner_smul_left, hz1, hz2]
    ring
  have hwk : w = k • u := by
    have h := inner_self_eq_zero.1 hzz
    rw [hz] at h
    exact sub_eq_zero.1 h
  have hwu : ∀ x, g x = k * f x := by
    intro x
    rw [← hwg, ← huf, hwk, real_inner_smul_left]
  obtain ⟨x0, hx0⟩ := hint
  have h1 := hf x0 hx0
  have h2 := hg x0 hx0
  rw [hwu x0, hwu p] at h2
  have hkpos : 0 < k := by
    by_contra hk0
    push Not at hk0
    nlinarith
  have h3 : g v < 0 := by
    rw [hwu v, ← huf v]
    exact mul_neg_of_pos_of_neg hkpos hv
  linarith

end geom

/-! ### Part 2: measure -/

section meas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A hyperplane through the origin cuts the unit ball into two halves of equal measure. -/
theorem half_ball (u : E) (hu : u ≠ 0) :
    μ (ball (0 : E) 1 ∩ {v | inner ℝ u v < 0}) = μ (ball (0 : E) 1 ∩ {v | inner ℝ u v ≤ 0}) ∧
    μ (ball (0 : E) 1 ∩ {v | inner ℝ u v < 0}) + μ (ball (0 : E) 1 ∩ {v | inner ℝ u v ≤ 0})
      = μ (ball (0 : E) 1) := by
  have hnull : μ {v | inner ℝ u v = 0} = 0 := by
    have hne : (ℝ ∙ u)ᗮ ≠ ⊤ := by
      intro h
      have hmem : u ∈ (ℝ ∙ u)ᗮ := by rw [h]; exact Submodule.mem_top
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
      exact hu (inner_self_eq_zero.1 hmem)
    have h := Measure.addHaar_submodule μ ((ℝ ∙ u)ᗮ) hne
    have e : {v | inner ℝ u v = 0} = (((ℝ ∙ u)ᗮ : Submodule ℝ E) : Set E) := by
      ext v
      simp [Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [e]
    exact h
  have h1 : μ (ball (0 : E) 1 ∩ {v | inner ℝ u v < 0})
      = μ (ball (0 : E) 1 ∩ {v | inner ℝ u v ≤ 0}) := by
    have hsub : {v : E | inner ℝ u v < 0} ⊆ {v | inner ℝ u v ≤ 0} :=
      fun v (hv : inner ℝ u v < 0) => show inner ℝ u v ≤ 0 from le_of_lt hv
    refine le_antisymm (measure_mono (inter_subset_inter_right _ hsub)) ?_
    calc μ (ball (0 : E) 1 ∩ {v | inner ℝ u v ≤ 0})
        ≤ μ (ball (0 : E) 1 ∩ {v | inner ℝ u v < 0} ∪ {v | inner ℝ u v = 0}) := by
          apply measure_mono
          rintro v ⟨hb, hv⟩
          rcases lt_or_eq_of_le (show inner ℝ u v ≤ 0 from hv) with h | h
          · exact Or.inl ⟨hb, h⟩
          · exact Or.inr h
      _ ≤ μ (ball (0 : E) 1 ∩ {v | inner ℝ u v < 0}) + μ {v | inner ℝ u v = 0} :=
          measure_union_le _ _
      _ = μ (ball (0 : E) 1 ∩ {v | inner ℝ u v < 0}) := by rw [hnull, add_zero]
  refine ⟨h1, ?_⟩
  have hmeas : MeasurableSet {v : E | inner ℝ u v < 0} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have h2 := measure_inter_add_sdiff (μ := μ) (ball (0 : E) 1) hmeas
  have h3 : ball (0 : E) 1 \ {v | inner ℝ u v < 0}
      = -(ball (0 : E) 1 ∩ {v | inner ℝ u v ≤ 0}) := by
    ext v
    simp [inner_neg_right]
  rw [h3, Measure.measure_neg] at h2
  exact h2

/-- The volume ratio tends to one half when the cone of interior directions at `p` is an open
half-space. -/
theorem tendsto_ratio {C : Set E} {p u : E} (hu : u ≠ 0)
    (hC : ∀ x ∈ C, inner ℝ u x ≤ inner ℝ u p) (hcl : p ∈ closure C) (hconv : Convex ℝ C)
    (hT : ∀ v : E, inner ℝ u v < 0 → ∃ t : ℝ, 0 < t ∧ p + t • v ∈ interior C) :
    Tendsto (fun r : ℝ => (μ (ball p r ∩ C)).toReal / (μ (ball p r)).toReal)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
  obtain ⟨U, hU⟩ : ∃ U : Set E, U = ball (0 : E) 1 := ⟨_, rfl⟩
  have hUpos : 0 < μ U := by rw [hU]; exact measure_ball_pos μ 0 one_pos
  have hUfin : μ U ≠ ⊤ := by rw [hU]; exact measure_ball_lt_top.ne
  have hUr : 0 < (μ U).toReal := ENNReal.toReal_pos hUpos.ne' hUfin
  have hsubfin : ∀ S : Set E, S ⊆ U → μ S ≠ ⊤ :=
    fun S hS => ne_top_of_le_ne_top hUfin (measure_mono hS)
  obtain ⟨hPQ, hsum⟩ := half_ball μ u hu
  rw [← hU] at hPQ hsum
  have hPfin : μ (U ∩ {v | inner ℝ u v < 0}) ≠ ⊤ := hsubfin _ inter_subset_left
  have hP : (μ (U ∩ {v | inner ℝ u v < 0})).toReal = (μ U).toReal / 2 := by
    have h := congrArg ENNReal.toReal hsum
    rw [← hPQ, ENNReal.toReal_add hPfin hPfin] at h
    linarith
  have hQ : (μ (U ∩ {v | inner ℝ u v ≤ 0})).toReal = (μ U).toReal / 2 := by
    rw [← hPQ]
    exact hP
  -- the rescaled sets
  have hAQ : ∀ r : ℝ, 0 < r → U ∩ {v | p + r • v ∈ C} ⊆ U ∩ {v | inner ℝ u v ≤ 0} := by
    intro r hr v hv
    refine ⟨hv.1, ?_⟩
    have h := hC _ hv.2
    rw [inner_add_right, inner_smul_right] at h
    show inner ℝ u v ≤ 0
    by_contra h'
    push Not at h'
    nlinarith [mul_pos hr h']
  have hscale : ∀ r : ℝ, 0 < r → (μ (ball p r ∩ C)).toReal / (μ (ball p r)).toReal
      = (μ (U ∩ {v | p + r • v ∈ C})).toReal / (μ U).toReal := by
    intro r hr
    have e1 : (fun x => p + x) ⁻¹' (ball p r ∩ C) = r • (U ∩ {v | p + r • v ∈ C}) := by
      ext x
      have key : ‖r⁻¹ • x‖ < 1 ↔ ‖x‖ < r := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr, mul_one]
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', hU]
      simp only [mem_preimage, mem_inter_iff, mem_ball, dist_eq_norm, add_sub_cancel_left,
        mem_ofPred_eq, sub_zero, key, smul_inv_smul₀ hr.ne']
    have e2 : μ (ball p r ∩ C)
        = ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ (U ∩ {v | p + r • v ∈ C}) := by
      rw [← measure_preimage_add μ p (ball p r ∩ C), e1, Measure.addHaar_smul,
        abs_of_pos (pow_pos hr _)]
    have e3 : μ (ball p r) = ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ U := by
      rw [hU]
      exact Measure.addHaar_ball_of_pos μ p hr
    rw [e2, e3, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_pos hr _).le]
    exact mul_div_mul_left _ _ (pow_pos hr _).ne'
  -- the increasing sequence of sets of interior directions
  have hmono : Monotone (fun n : ℕ => U ∩ {v | p + (1 / ((n : ℝ) + 1)) • v ∈ interior C}) := by
    intro m n hmn v hv
    refine ⟨hv.1, ray_mono hconv hcl (by positivity) ?_ hv.2⟩
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
  have hPsub : U ∩ {v | inner ℝ u v < 0}
      ⊆ ⋃ n : ℕ, U ∩ {v | p + (1 / ((n : ℝ) + 1)) • v ∈ interior C} := by
    intro v hv
    obtain ⟨t, ht, hmem⟩ := hT v hv.2
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
    exact mem_iUnion.2 ⟨n, hv.1, ray_mono hconv hcl (by positivity) hn.le hmem⟩
  have hfin : μ (⋃ n : ℕ, U ∩ {v | p + (1 / ((n : ℝ) + 1)) • v ∈ interior C}) ≠ ⊤ :=
    hsubfin _ (iUnion_subset fun n => inter_subset_left)
  have hlimR : Tendsto
      (fun n : ℕ => (μ (U ∩ {v | p + (1 / ((n : ℝ) + 1)) • v ∈ interior C})).toReal) atTop
      (𝓝 (μ (⋃ n : ℕ, U ∩ {v | p + (1 / ((n : ℝ) + 1)) • v ∈ interior C})).toReal) :=
    (ENNReal.tendsto_toReal hfin).comp hlim
  have hge : (μ U).toReal / 2
      ≤ (μ (⋃ n : ℕ, U ∩ {v | p + (1 / ((n : ℝ) + 1)) • v ∈ interior C})).toReal := by
    rw [← hP]
    exact ENNReal.toReal_mono hfin (measure_mono hPsub)
  have key : Tendsto (fun r : ℝ => (μ (U ∩ {v | p + r • v ∈ C})).toReal / (μ U).toReal)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      have ha' : a * (μ U).toReal
          < (μ (⋃ n : ℕ, U ∩ {v | p + (1 / ((n : ℝ) + 1)) • v ∈ interior C})).toReal := by
        nlinarith
      obtain ⟨n, hn⟩ := (hlimR.eventually (lt_mem_nhds ha')).exists
      have hmem : Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) ∈ 𝓝[>] (0 : ℝ) :=
        Ioo_mem_nhdsGT (by positivity)
      filter_upwards [hmem] with r hr
      rw [lt_div_iff₀ hUr]
      refine hn.trans_le (ENNReal.toReal_mono (hsubfin _ inter_subset_left) (measure_mono ?_))
      exact fun v hv => ⟨hv.1, interior_subset (s := C) (ray_mono hconv hcl hr.1 hr.2.le hv.2)⟩
    · intro b hb
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [div_lt_iff₀ hUr]
      have h : (μ (U ∩ {v | p + r • v ∈ C})).toReal ≤ (μ U).toReal / 2 := by
        rw [← hQ]
        exact ENNReal.toReal_mono (hsubfin _ inter_subset_left) (measure_mono (hAQ r hr))
      nlinarith
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (hscale r hr).symm

end meas

end OMA.P41063

theorem OMA.solution : type_of% @OMA.S_mo_41063.main := by
  intro d C _ hconv hint hsmooth p hp
  have huniq : ∀ u w : EuclideanSpace ℝ (Fin d), u ≠ 0 → w ≠ 0 →
      (∀ x ∈ C, inner ℝ u x ≤ inner ℝ u p) → (∀ x ∈ C, inner ℝ w x ≤ inner ℝ w p) →
      {x | inner ℝ u x = inner ℝ u p} = {x | inner ℝ w x = inner ℝ w p} := by
    intro u w hu hw huC hwC
    exact (hsmooth p hp).unique ⟨u, inner ℝ u p, hu, rfl, rfl, huC⟩
      ⟨w, inner ℝ w p, hw, rfl, rfl, hwC⟩
  obtain ⟨u, hu0, huC, hT⟩ := OMA.P41063.halfspace hconv hint hp huniq
  exact OMA.P41063.tendsto_ratio MeasureTheory.volume hu0 huC hp.1 hconv hT
