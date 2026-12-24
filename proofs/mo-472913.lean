import OMAStatements.S_mo_472913

-- Problem: If all max area planar sections of a solid are centrally symmetric, will the solid as whole be centrally symmetric?
-- Upstream: formal-conjectures statements/mo-472913.lean:0 (declaration OMA.S_mo_472913.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

section Part0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/130195399c81f6ee2b590380456cc703f821cdb4/proofs/mo-484748.lean#L69-L78 (via LTS Wiki)

open MeasureTheory Set Metric

open scoped Pointwise ENNReal

noncomputable section

namespace IntegralGeometry

namespace BMAux

theorem key_bm {S T : Set ℝ} {α β : ℝ} (hα : α ∈ S) (hβ : β ∈ T) (hS : ∀ x ∈ S, x ≤ α)
    (hT : ∀ y ∈ T, β ≤ y) : volume S + volume T ≤ volume (S + T) := by
  have h1 : volume S = volume (S + {β}) := by
    rw [Set.add_singleton, Set.image_add_right, measure_preimage_add_right]
  have h2 : volume T = volume (({α} + T) \ {α + β}) := by
    rw [measure_sdiff_null (measure_singleton _), Set.singleton_add, Set.image_add_left,
      measure_preimage_add]
  rw [h1, h2, ← measure_inter_add_sdiff (μ := volume) (S + T) (measurableSet_Iic (a := α + β))]
  refine add_le_add (measure_mono ?_) (measure_mono ?_)
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [Set.mem_singleton_iff] at hy
    subst hy
    refine ⟨⟨x, hx, y, hβ, rfl⟩, ?_⟩
    rw [Set.mem_Iic]
    linarith [hS x hx]
  · rintro _ ⟨⟨x, hx, y, hy, rfl⟩, hne⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨⟨x, hα, y, hy, rfl⟩, ?_⟩
    rw [Set.mem_Iic, not_le]
    rw [Set.mem_singleton_iff] at hne
    have h3 := hT y hy
    have h4 : y ≠ β := fun h => hne (by rw [h])
    have h5 : β < y := lt_of_le_of_ne h3 (Ne.symm h4)
    linarith

theorem key_compact {K₁ K₂ : Set ℝ} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (h₁0 : K₁.Nonempty) (h₂0 : K₂.Nonempty) : volume K₁ + volume K₂ ≤ volume (K₁ + K₂) :=
  key_bm (h₁.sSup_mem h₁0) (h₂.sInf_mem h₂0) (fun _ hx => le_csSup h₁.bddAbove hx)
    (fun _ hy => csInf_le h₂.bddBelow hy)

end BMAux

theorem bm1d {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty) : volume A + volume B ≤ volume (A + B) := by
  obtain ⟨a₀, ha₀⟩ := hA0
  obtain ⟨b₀, hb₀⟩ := hB0
  rw [hA.measure_eq_iSup_isCompact, hB.measure_eq_iSup_isCompact]
  simp_rw [iSup_and']
  refine ENNReal.biSup_add_biSup_le' ⟨∅, empty_subset _, isCompact_empty⟩
    ⟨∅, empty_subset _, isCompact_empty⟩ ?_
  rintro K₁ ⟨hK₁A, hK₁⟩ K₂ ⟨hK₂B, hK₂⟩
  calc volume K₁ + volume K₂ ≤ volume (insert a₀ K₁) + volume (insert b₀ K₂) :=
        add_le_add (measure_mono (subset_insert _ _)) (measure_mono (subset_insert _ _))
    _ ≤ volume (insert a₀ K₁ + insert b₀ K₂) :=
        BMAux.key_compact (hK₁.insert a₀) (hK₂.insert b₀) (insert_nonempty _ _)
          (insert_nonempty _ _)
    _ ≤ volume (A + B) :=
        measure_mono (add_subset_add (insert_subset ha₀ hK₁A) (insert_subset hb₀ hK₂B))

theorem bm1d_smul {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    ENNReal.ofReal l * volume A + ENNReal.ofReal (1 - l) * volume B ≤
      volume (l • A + (1 - l) • B) := by
  have hl1' : 0 < 1 - l := by linarith
  have h := bm1d (hA.const_smul_of_ne_zero hl0.ne') (hB.const_smul_of_ne_zero hl1'.ne')
    hA0.smul_set hB0.smul_set
  rw [Measure.addHaar_smul, Measure.addHaar_smul, Module.finrank_self, pow_one, pow_one,
    abs_of_pos hl0, abs_of_pos hl1'] at h
  exact h

end IntegralGeometry

end


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/130195399c81f6ee2b590380456cc703f821cdb4/proofs/mo-484748.lean#L99-L118 (via LTS Wiki)

open MeasureTheory Set Metric

open scoped Pointwise ENNReal

noncomputable section

namespace IntegralGeometry

namespace BMAux

end BMAux

namespace BMAux

theorem lintegral_Ioi_scale (g : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    ∫⁻ τ in Ioi (0:ℝ), g τ = ENNReal.ofReal c * ∫⁻ t in Ioi (0:ℝ), g (c * t) := by
  have himg : (fun t => c * t) '' Ioi (0:ℝ) = Ioi 0 := by
    rw [Set.image_mul_left_Ioi hc, mul_zero]
  have hder : ∀ x ∈ Ioi (0:ℝ),
      HasDerivWithinAt (fun t => c * t) ((fun _ => c) x) (Ioi 0) x := by
    intro x _
    have h1 := (hasDerivAt_id' x).const_mul c
    rw [mul_one] at h1
    exact h1.hasDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder
    (mul_right_injective₀ hc.ne').injOn g
  rw [himg] at h
  rw [h, abs_of_pos hc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem layer_lt {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ u, 0 ≤ f u) {c : ℝ} (hc : 0 < c)
    (hfc : ∀ u, f u ≤ c) :
    ∫⁻ u, ENNReal.ofReal (f u) =
      ENNReal.ofReal c * ∫⁻ t in Ioo (0:ℝ) 1, volume {u | t * c < f u} := by
  rw [lintegral_eq_lintegral_meas_lt volume (Filter.Eventually.of_forall h0) hf.aemeasurable,
    lintegral_Ioi_scale _ hc]
  congr 1
  have hfun : (fun t => volume {u | c * t < f u}) =
      (Iio (1:ℝ)).indicator (fun t => volume {u | t * c < f u}) := by
    funext t
    by_cases ht : t < 1
    · rw [indicator_of_mem (show t ∈ Iio (1:ℝ) from ht), mul_comm]
    · rw [indicator_of_notMem (show t ∉ Iio (1:ℝ) from ht)]
      have hemp : {u | c * t < f u} = ∅ := by
        ext u
        rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have h1 : 1 ≤ t := not_lt.mp ht
        nlinarith [hfc u]
      rw [hemp, measure_empty]
  rw [hfun, setLIntegral_indicator measurableSet_Iio, Set.Iio_inter_Ioi]

end BMAux

end IntegralGeometry

end

end Part0

section Part1
open MeasureTheory Set Metric Filter Topology
open scoped Pointwise ENNReal

namespace OMA472913

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A concave profile on a compact convex set, extended by zero. -/
structure Prof (D : Set V) (f : V → ℝ) (M : ℝ) : Prop where
  conv : Convex ℝ D
  comp : IsCompact D
  conc : ConcaveOn ℝ D f
  nonneg : ∀ z, 0 ≤ f z
  out : ∀ z, z ∉ D → f z = 0
  le : ∀ z, f z ≤ M
  Mpos : 0 < M
  usc : ∀ a, 0 < a → IsClosed {z | a ≤ f z}

/-- Line integral. -/
noncomputable def J (f : V → ℝ) (v z : V) : ℝ := ∫ r : ℝ, f (z + r • v)

/-- Odd part transform. -/
noncomputable def W (f : V → ℝ) (z v : V) : ℝ :=
  ∫ r in Ioi (0 : ℝ), (f (z + r • v) - f (z + r • (-v))) / r

section basic

variable {D : Set V} {f : V → ℝ} {M : ℝ}

theorem Prof.meas [MeasurableSpace V] [BorelSpace V] (h : Prof D f M) : Measurable f := by
  apply measurable_of_Ici
  intro a
  rcases le_or_gt a 0 with ha | ha
  · have : f ⁻¹' Ici a = univ := by
      ext z; simpa using ha.trans (h.nonneg z)
    rw [this]; exact MeasurableSet.univ
  · exact (h.usc a ha).measurableSet

theorem Prof.lip [FiniteDimensional ℝ V] (h : Prof D f M) {z : V} (hz : z ∈ interior D) :
    ∃ ρ > 0, ∃ C ≥ 0, ball z ρ ⊆ interior D ∧
      ∀ a ∈ ball z ρ, ∀ b ∈ ball z ρ, |f a - f b| ≤ C * ‖a - b‖ := by
  obtain ⟨K, t, ht, hK⟩ := h.conc.locallyLipschitzOn_interior hz
  have h1 : t ∈ 𝓝 z := by
    rwa [isOpen_interior.nhdsWithin_eq hz] at ht
  obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem h1 (isOpen_interior.mem_nhds hz))
  refine ⟨ρ, hρ, K, K.2, fun x hx => (hb hx).2, fun a ha b hb' => ?_⟩
  have := hK.dist_le_mul a (hb ha).1 b (hb hb').1
  rwa [Real.dist_eq, dist_eq_norm] at this

theorem Prof.contAt [FiniteDimensional ℝ V] (h : Prof D f M) {z : V} (hz : z ∉ frontier D) :
    ContinuousAt f z := by
  by_cases hi : z ∈ interior D
  · exact h.conc.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hi)
  · have hc : z ∉ D := by
      intro hzD
      exact hz ⟨subset_closure hzD, hi⟩
    have : f =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [h.comp.isClosed.isOpen_compl.mem_nhds hc] with y hy
      exact h.out y hy
    exact continuousAt_const.congr this.symm

theorem frontier_null {D : Set V} (hD : Convex ℝ D) {z : V} (hz : z ∈ interior D) (v : V) :
    volume {r : ℝ | z + r • v ∈ frontier D} = 0 := by
  have key : ∀ r₁ r₂ : ℝ, z + r₂ • v ∈ frontier D → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ r₁ = t * r₂) →
      z + r₁ • v ∈ interior D := by
    rintro r₁ r₂ h2 ⟨t, ht0, ht1, rfl⟩
    have := hD.combo_interior_closure_mem_interior hz (frontier_subset_closure h2)
      (a := 1 - t) (b := t) (by linarith) ht0.le (by ring)
    convert this using 1
    rw [smul_add, smul_smul, ← add_assoc, ← add_smul]
    simp
  have hsub : {r : ℝ | z + r • v ∈ frontier D} ⊆
      ({r : ℝ | z + r • v ∈ frontier D} ∩ Ioi 0) ∪ ({r : ℝ | z + r • v ∈ frontier D} ∩ Iio 0) := by
    intro r hr
    rcases lt_trichotomy r 0 with h | h | h
    · exact Or.inr ⟨hr, h⟩
    · subst h
      exfalso
      have : z ∈ frontier D := by simpa using hr
      exact this.2 hz
    · exact Or.inl ⟨hr, h⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · refine Set.Subsingleton.measure_zero ?_ _
    have : ∀ a b : ℝ, z + a • v ∈ frontier D → z + b • v ∈ frontier D → 0 < a → a < b → False := by
      intro a b ha hb h0 hab
      have hb0 : 0 < b := h0.trans hab
      exact ha.2 (key a b hb ⟨a / b, div_pos h0 hb0, (div_lt_one hb0).2 hab, by field_simp⟩)
    rintro a ⟨ha, ha0⟩ b ⟨hb, hb0⟩
    rcases lt_trichotomy a b with h | h | h
    · exact (this a b ha hb ha0 h).elim
    · exact h
    · exact (this b a hb ha hb0 h).elim
  · refine Set.Subsingleton.measure_zero ?_ _
    have : ∀ a b : ℝ, z + a • v ∈ frontier D → z + b • v ∈ frontier D → a < 0 → b < a → False := by
      intro a b ha hb h0 hab
      have hb0 : b < 0 := hab.trans h0
      exact ha.2 (key a b hb ⟨a / b, div_pos_of_neg_of_neg h0 hb0,
        (div_lt_one_of_neg hb0).2 hab, (div_mul_cancel₀ a hb0.ne).symm⟩)
    rintro a ⟨ha, ha0⟩ b ⟨hb, hb0⟩
    rcases lt_trichotomy a b with h | h | h
    · exact (this b a hb ha hb0 h).elim
    · exact h
    · exact (this a b ha hb ha0 h).elim

end basic

end OMA472913

end Part1

section Part2
open MeasureTheory Set Metric Filter Topology
open scoped Pointwise ENNReal

namespace OMA472913

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section cont

variable {D : Set V} {f : V → ℝ} {M : ℝ}

theorem Prof.supp (h : Prof D f M) (z0 : V) {c : ℝ} (hc : 0 < c) :
    ∃ R > 0, ∀ z ∈ ball z0 1, ∀ v : V, c ≤ ‖v‖ → ∀ r : ℝ, R < |r| → f (z + r • v) = 0 := by
  obtain ⟨R, hR⟩ := h.comp.isBounded.exists_norm_le
  refine ⟨(|R| + ‖z0‖ + 1) / c, by positivity, fun z hz v hv r hr => ?_⟩
  apply h.out
  intro hD
  have h1 := hR _ hD
  have h2 : ‖r • v‖ ≤ ‖z + r • v‖ + ‖z‖ := by
    have := norm_sub_le (z + r • v) z
    simpa using this
  have h3 : ‖z‖ ≤ ‖z0‖ + 1 := by
    have := norm_sub_norm_le z z0
    rw [mem_ball, dist_eq_norm] at hz
    linarith
  rw [norm_smul, Real.norm_eq_abs] at h2
  rw [div_lt_iff₀ hc] at hr
  have h4 : |r| * c ≤ |r| * ‖v‖ := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  have := le_abs_self R
  linarith

theorem Prof.quot_bound [FiniteDimensional ℝ V] (h : Prof D f M) {z0 : V}
    (hz : z0 ∈ interior D) {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    ∃ δ > 0, ∃ B ≥ 0, ∃ R > 0, ∀ z ∈ ball z0 δ, ∀ v v' : V, c ≤ ‖v‖ → ‖v‖ ≤ b → c ≤ ‖v'‖ →
      ‖v'‖ ≤ b → ∀ r : ℝ, |(f (z + r • v') - f (z + r • v)) / r| ≤
        (Icc (-R) R).indicator (fun _ => B) r := by
  obtain ⟨ρ, hρ, C, hC, hsub, hlip⟩ := h.lip hz
  obtain ⟨R, hR, hsupp⟩ := h.supp z0 hc
  have hM := h.Mpos
  refine ⟨min 1 (ρ / 2), by positivity, C * (2 * b) + M * (2 * b / ρ), by positivity, R, hR,
    fun z hz v v' h1 h2 h3 h4 r => ?_⟩
  have hz1 : z ∈ ball z0 1 := ball_subset_ball (min_le_left _ _) hz
  have hz2 : z ∈ ball z0 (ρ / 2) := ball_subset_ball (min_le_right _ _) hz
  by_cases hr : r ∈ Icc (-R) R
  · rw [indicator_of_mem hr]
    rcases eq_or_ne r 0 with rfl | hr0
    · simp; positivity
    have hr0' : 0 < |r| := abs_pos.2 hr0
    rw [abs_div, div_le_iff₀ hr0']
    by_cases hs : |r| * b < ρ / 2
    · have mem : ∀ w : V, ‖w‖ ≤ b → z + r • w ∈ ball z0 ρ := by
        intro w hw
        rw [mem_ball, dist_eq_norm] at hz2 ⊢
        have e : z + r • w - z0 = (z - z0) + r • w := by abel
        have := norm_add_le (z - z0) (r • w)
        rw [norm_smul, Real.norm_eq_abs] at this
        have h5 : |r| * ‖w‖ ≤ |r| * b := mul_le_mul_of_nonneg_left hw hr0'.le
        rw [e]; linarith
      have h6 := hlip _ (mem v' h4) _ (mem v h2)
      have e : z + r • v' - (z + r • v) = r • (v' - v) := by rw [smul_sub]; abel
      rw [e, norm_smul, Real.norm_eq_abs] at h6
      have h7 := norm_sub_le v' v
      have h8 : C * (|r| * ‖v' - v‖) ≤ C * (|r| * (2 * b)) := by
        gcongr; linarith
      have h9 : 0 ≤ M * (2 * b / ρ) * |r| := by positivity
      nlinarith
    · push Not at hs
      have h5 : |f (z + r • v') - f (z + r • v)| ≤ M := by
        rw [abs_le]
        constructor <;> linarith [h.nonneg (z + r • v'), h.nonneg (z + r • v), h.le (z + r • v'),
          h.le (z + r • v)]
      have h6 : M ≤ M * (2 * b / ρ) * |r| := by
        have : 1 ≤ (2 * b / ρ) * |r| := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hρ]; linarith
        nlinarith
      have h7 : 0 ≤ C * (2 * b) * |r| := by positivity
      nlinarith
  · rw [indicator_of_notMem hr]
    have : R < |r| := by
      by_contra hcon
      exact hr (abs_le.1 (not_lt.1 hcon))
    rw [hsupp z hz1 v h1 r this, hsupp z hz1 v' h3 r this]; simp

theorem ind_int (R B : ℝ) : Integrable ((Icc (-R) R).indicator (fun _ => B) : ℝ → ℝ) := by
  rw [integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (by simp)

theorem Prof.J_bound (h : Prof D f M) (z0 : V) {c : ℝ} (hc : 0 < c) :
    ∃ R > 0, ∀ z ∈ ball z0 1, ∀ v : V, c ≤ ‖v‖ → ∀ r : ℝ,
      |f (z + r • v)| ≤ (Icc (-R) R).indicator (fun _ => M) r := by
  obtain ⟨R, hR, hs⟩ := h.supp z0 hc
  refine ⟨R, hR, fun z hz v hv r => ?_⟩
  by_cases hr : r ∈ Icc (-R) R
  · rw [indicator_of_mem hr, abs_of_nonneg (h.nonneg _)]; exact h.le _
  · rw [indicator_of_notMem hr]
    have : R < |r| := by
      by_contra hcon
      exact hr (abs_le.1 (not_lt.1 hcon))
    rw [hs z hz v hv r this]; simp

variable [MeasurableSpace V] [BorelSpace V]

theorem line_meas [SecondCountableTopology V] (z v : V) : Measurable fun r : ℝ => z + r • v := by
  fun_prop

theorem Prof.line_integrable [SecondCountableTopology V] (h : Prof D f M) (z : V) {v : V} (hv : v ≠ 0) :
    Integrable fun r : ℝ => f (z + r • v) := by
  obtain ⟨R, hR, hs⟩ := h.J_bound z (norm_pos_iff.2 hv)
  exact (ind_int R M).mono' (h.meas.comp (line_meas z v)).aestronglyMeasurable
    (Eventually.of_forall fun r => hs z (mem_ball_self one_pos) v le_rfl r)

theorem near_nhds {z0 v0 : V} {δ c : ℝ} (hδ : 0 < δ) (hv : c < ‖v0‖) :
    ∀ᶠ p : V × V in 𝓝 (z0, v0), p.1 ∈ ball z0 δ ∧ c ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ ‖v0‖ + 1 := by
  have h1 : ∀ᶠ p : V × V in 𝓝 (z0, v0), p.1 ∈ ball z0 δ :=
    continuous_fst.continuousAt.eventually (ball_mem_nhds z0 hδ)
  have h2 : Tendsto (fun p : V × V => ‖p.2‖) (𝓝 (z0, v0)) (𝓝 ‖v0‖) :=
    (continuous_snd.norm).continuousAt
  filter_upwards [h1, h2.eventually (lt_mem_nhds hv),
    h2.eventually (gt_mem_nhds (lt_add_one ‖v0‖))] with p a b c
  exact ⟨a, b.le, c.le⟩

theorem Prof.J_cont [FiniteDimensional ℝ V] [SecondCountableTopology V] (h : Prof D f M) {z0 v0 : V} (hz : z0 ∈ interior D)
    (hv : v0 ≠ 0) : ContinuousAt (fun p : V × V => J f p.2 p.1) (z0, v0) := by
  have hv' := norm_pos_iff.2 hv
  obtain ⟨R, hR, hs⟩ := h.J_bound z0 (half_pos hv')
  unfold J
  refine continuousAt_of_dominated (bound := (Icc (-R) R).indicator (fun _ => M)) ?_ ?_
    (ind_int R M) ?_
  · exact Eventually.of_forall fun p => (h.meas.comp (line_meas p.1 p.2)).aestronglyMeasurable
  · filter_upwards [near_nhds (z0 := z0) one_pos (half_lt_self hv')] with p hp
    exact Eventually.of_forall fun r => hs p.1 hp.1 p.2 hp.2.1 r
  · have := frontier_null h.conv hz v0
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with r hr
    have h1 : ContinuousAt f (z0 + r • v0) := h.contAt hr
    exact ContinuousAt.comp (f := fun p : V × V => p.1 + r • p.2) (x := (z0, v0)) h1
      (by fun_prop)

theorem Prof.W_cont [FiniteDimensional ℝ V] [SecondCountableTopology V] (h : Prof D f M) {z0 v0 : V} (hz : z0 ∈ interior D)
    (hv : v0 ≠ 0) : ContinuousAt (fun p : V × V => W f p.1 p.2) (z0, v0) := by
  have hv' := norm_pos_iff.2 hv
  obtain ⟨δ, hδ, B, hB, R, hR, hs⟩ := h.quot_bound hz (half_pos hv')
    (show 0 < ‖v0‖ + 1 by positivity)
  unfold W
  refine continuousAt_of_dominated (bound := (Icc (-R) R).indicator (fun _ => B)) ?_ ?_
    (ind_int R B).integrableOn ?_
  · exact Eventually.of_forall fun p => (((h.meas.comp (line_meas p.1 p.2)).sub
      (h.meas.comp (line_meas p.1 (-p.2)))).div measurable_id).aestronglyMeasurable
  · filter_upwards [near_nhds (z0 := z0) hδ (half_lt_self hv')] with p hp
    exact Eventually.of_forall fun r => hs p.1 hp.1 (-p.2) p.2 (by simpa using hp.2.1)
      (by simpa using hp.2.2) hp.2.1 hp.2.2 r
  · have h1 := frontier_null h.conv hz v0
    have h2 := frontier_null h.conv hz (-v0)
    refine ae_restrict_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, measure_eq_zero_iff_ae_notMem.1 h2]
      with r hr hr2
    have c1 : ContinuousAt f (z0 + r • v0) := h.contAt hr
    have c2 : ContinuousAt f (z0 + r • (-v0)) := h.contAt hr2
    exact ((ContinuousAt.comp (f := fun p : V × V => p.1 + r • p.2) (x := (z0, v0)) c1
      (by fun_prop)).sub (ContinuousAt.comp (f := fun p : V × V => p.1 + r • (-p.2))
        (x := (z0, v0)) c2 (by fun_prop))).div_const r

end cont

end OMA472913

end Part2

section Part3
open MeasureTheory Set Metric Filter Topology
open scoped Pointwise ENNReal

namespace OMA472913

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem bdd_ii {φ : ℝ → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : ∀ x, |φ x| ≤ M) (a b : ℝ) :
    IntervalIntegrable φ volume a b := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := M) (by simp [uIoc]) hφ.aestronglyMeasurable
    (Eventually.of_forall hM)

theorem swap_id {φ : ℝ → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : ∀ x, |φ x| ≤ M) {r : ℝ}
    (hr : r ≠ 0) (ε η : ℝ) :
    ∫ m in (0:ℝ)..ε, (φ (η + r * m) - φ (r * m)) =
      ∫ s in (0:ℝ)..η, (φ (s + r * ε) - φ s) / r := by
  have hi := bdd_ii hφ hM
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub, intervalIntegral.integral_sub,
    intervalIntegral.integral_comp_add_mul _ hr, intervalIntegral.integral_comp_mul_left _ hr,
    intervalIntegral.integral_comp_add_right]
  · have e1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 η) (hi η (η + r * ε))
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (r * ε)) (hi (r * ε) (η + r * ε))
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add]
    rw [← mul_sub, div_eq_inv_mul]
    congr 1
    linarith
  · exact bdd_ii (hφ.comp (by fun_prop)) (fun x => hM _) _ _
  · exact hi _ _
  · exact bdd_ii (hφ.comp (by fun_prop)) (fun x => hM _) _ _
  · exact bdd_ii (hφ.comp (by fun_prop)) (fun x => hM _) _ _

theorem box_int {G : ℝ × ℝ → ℝ} (hG : Measurable G) {a R B : ℝ}
    (hb : ∀ x ∈ Ioc 0 a, ∀ r, |G (x, r)| ≤ (Icc (-R) R).indicator (fun _ => B) r) :
    Integrable G ((volume.restrict (Ioc 0 a)).prod volume) := by
  have h1 : Integrable (fun p : ℝ × ℝ => (1:ℝ) * (Icc (-R) R).indicator (fun _ => B) p.2)
      ((volume.restrict (Ioc 0 a)).prod volume) :=
    Integrable.mul_prod (f := fun _ : ℝ => (1:ℝ)) (integrable_const _) (ind_int R B)
  refine h1.mono' hG.aestronglyMeasurable ?_
  have h2 : (volume.restrict (Ioc 0 a)).prod (volume : Measure ℝ) =
      ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Ioc 0 a ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [h2]
  refine (ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).2
    (Eventually.of_forall fun p hp => ?_)
  simpa using hb p.1 hp.1 p.2

theorem int_split {g : ℝ → ℝ} (hg : Integrable g) :
    ∫ r, g r = ∫ r in Ioi (0:ℝ), (g r + g (-r)) := by
  rw [integral_add hg.integrableOn hg.comp_neg.integrableOn, integral_comp_neg_Ioi, neg_zero,
    add_comm, intervalIntegral.integral_Iic_add_Ioi hg.integrableOn hg.integrableOn]

variable {D : Set V} {f : V → ℝ} {M : ℝ}
variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [SecondCountableTopology V]

theorem Prof.W_sub (h : Prof D f M) {z : V} (hz : z ∈ interior D) {v v' : V} (hv : v ≠ 0)
    (hv' : v' ≠ 0) :
    ∫ r : ℝ, (f (z + r • v') - f (z + r • v)) / r = W f z v' - W f z v := by
  have p1 := norm_pos_iff.2 hv
  have p2 := norm_pos_iff.2 hv'
  obtain ⟨δ, hδ, B, hB, R, hR, hs⟩ := h.quot_bound hz (lt_min p1 p2) (lt_max_of_lt_left (b := ‖v‖) (c := ‖v'‖) p1)
  have hzz := mem_ball_self (x := z) hδ
  have I : ∀ w w' : V, (‖w‖ = ‖v‖ ∨ ‖w‖ = ‖v'‖) → (‖w'‖ = ‖v‖ ∨ ‖w'‖ = ‖v'‖) →
      Integrable fun r : ℝ => (f (z + r • w') - f (z + r • w)) / r := by
    intro w w' hw hw'
    refine (ind_int R B).mono' (((h.meas.comp (line_meas z w')).sub
      (h.meas.comp (line_meas z w))).div measurable_id).aestronglyMeasurable
      (Eventually.of_forall fun r => ?_)
    apply hs z hzz
    · rcases hw with e | e <;> simp [e]
    · rcases hw with e | e <;> simp [e]
    · rcases hw' with e | e <;> simp [e]
    · rcases hw' with e | e <;> simp [e]
  rw [int_split (I v v' (Or.inl rfl) (Or.inr rfl))]
  unfold W
  rw [← integral_sub (I (-v') v' (Or.inr (norm_neg _)) (Or.inr rfl)).integrableOn
    (I (-v) v (Or.inl (norm_neg _)) (Or.inl rfl)).integrableOn]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  simp only [neg_smul, smul_neg, div_neg]
  ring

theorem Prof.fub (h : Prof D f M) (z v n : V) {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (h1 : Integrable (fun p : ℝ × ℝ => f (z + η • n + p.2 • (v + p.1 • n)) - f (z + p.2 • (v + p.1 • n)))
      ((volume.restrict (Ioc 0 ε)).prod volume))
    (h2 : Integrable (fun p : ℝ × ℝ => (f (z + p.1 • n + p.2 • (v + ε • n)) - f (z + p.1 • n + p.2 • v)) / p.2)
      ((volume.restrict (Ioc 0 η)).prod volume)) :
    ∫ m in Ioc 0 ε, ∫ r : ℝ, (f (z + η • n + r • (v + m • n)) - f (z + r • (v + m • n))) =
    ∫ s in Ioc 0 η, ∫ r : ℝ, (f (z + s • n + r • (v + ε • n)) - f (z + s • n + r • v)) / r := by
  refine (integral_integral_swap h1).trans (Eq.trans ?_ (integral_integral_swap h2).symm)
  refine integral_congr_ae ?_
  have h0 : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff]
  filter_upwards [h0] with r hr
  have key := swap_id (φ := fun y => f (z + r • v + y • n)) (h.meas.comp (line_meas _ n)) (M := M)
    (fun x => by rw [abs_of_nonneg (h.nonneg _)]; exact h.le _) hr ε η
  rw [intervalIntegral.integral_of_le hε, intervalIntegral.integral_of_le hη] at key
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun m => ?_))
    (key.trans (integral_congr_ae (Eventually.of_forall fun s => ?_)))
  · show f _ - f _ = f _ - f _
    congr 2 <;> module
  · show (f _ - f _) / r = (f _ - f _) / r
    congr 3 <;> module

theorem Prof.vary (h : Prof D f M) {z v n : V} (hz : z ∈ interior D) (hv : v ≠ 0)
    (hmax : ∀ w, w ≠ 0 → W f z w ≤ W f z v) {κ ε₀ : ℝ} (hκ : 0 < κ) (hε₀ : 0 < ε₀)
    (hJ : ∀ m ∈ Icc 0 ε₀, ∀ l ∈ Ioc (0:ℝ) (1/2), κ * l ≤ J f (v + m • n) (z + l • n) - J f (v + m • n) z) :
    False := by
  have pv := norm_pos_iff.2 hv
  -- choose ε
  obtain ⟨ε, hε, hεε, hnear⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ∀ m ∈ Icc 0 ε, ‖v‖ / 2 ≤ ‖v + m • n‖ ∧
      ‖v + m • n‖ ≤ ‖v‖ + 1 := by
    refine ⟨min ε₀ (min (‖v‖ / 2) 1 / (‖n‖ + 1)), by positivity, min_le_left _ _, fun m hm => ?_⟩
    have a1 : m * (‖n‖ + 1) ≤ min (‖v‖ / 2) 1 := by
      have := hm.2.trans (min_le_right _ _)
      rwa [le_div_iff₀ (by positivity)] at this
    have a2 : ‖m • n‖ ≤ min (‖v‖ / 2) 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm.1]
      nlinarith [hm.1]
    have a3 := norm_add_le v (m • n)
    have a4 := norm_sub_le (v + m • n) (m • n)
    rw [add_sub_cancel_right] at a4
    have a5 := min_le_left (‖v‖ / 2) 1
    have a6 := min_le_right (‖v‖ / 2) 1
    constructor <;> linarith
  have nz : ∀ m ∈ Icc 0 ε, v + m • n ≠ 0 := fun m hm => by
    rw [← norm_pos_iff]; linarith [(hnear m hm).1]
  have hεm : ε ∈ Icc 0 ε := ⟨hε.le, le_rfl⟩
  obtain ⟨δ, hδ, B, hB, R, hR, hs⟩ := h.quot_bound hz (half_pos pv) (show 0 < ‖v‖ + 1 by positivity)
  obtain ⟨R', hR', hs'⟩ := h.J_bound z (half_pos pv)
  -- continuity of W in the base point
  have hc : ContinuousAt (fun s : ℝ => W f (z + s • n) (v + ε • n) - W f (z + s • n) v) 0 := by
    have c1 := h.W_cont hz (nz ε hεm)
    have c2 := h.W_cont hz hv
    refine ContinuousAt.sub ?_ ?_
    · refine ContinuousAt.comp_of_eq (f := fun s : ℝ => (z + s • n, v + ε • n)) c1 (by fun_prop) (by simp)
    · refine ContinuousAt.comp_of_eq (f := fun s : ℝ => (z + s • n, v)) c2 (by fun_prop) (by simp)
  have h0 : (fun s : ℝ => W f (z + s • n) (v + ε • n) - W f (z + s • n) v) 0 < κ * ε / 2 := by
    have := hmax _ (nz ε hεm)
    have : 0 < κ * ε / 2 := by positivity
    simp only [zero_smul, add_zero]; linarith
  have hball : ∀ᶠ s : ℝ in 𝓝 0, z + s • n ∈ ball z (min 1 δ) ∩ interior D := by
    have : ContinuousAt (fun s : ℝ => z + s • n) 0 := by fun_prop
    apply this.eventually
    simp only [zero_smul, add_zero]
    exact inter_mem (ball_mem_nhds z (by positivity)) (isOpen_interior.mem_nhds hz)
  obtain ⟨η₀, hη₀, hη⟩ := Metric.eventually_nhds_iff.1 ((hc.eventually (gt_mem_nhds h0)).and hball)
  set η := min (η₀ / 2) (1/2) with hηdef
  have ηpos : 0 < η := by positivity
  have good : ∀ s ∈ Icc 0 η, W f (z + s • n) (v + ε • n) - W f (z + s • n) v < κ * ε / 2 ∧
      z + s • n ∈ ball z (min 1 δ) ∩ interior D := by
    intro s hs
    apply hη
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    have := hs.2.trans (min_le_left _ _)
    linarith
  have ib1 : ∀ s ∈ Icc 0 η, z + s • n ∈ ball z 1 := fun s hs =>
    ball_subset_ball (min_le_left _ _) (good s hs).2.1
  have ib2 : ∀ s ∈ Icc 0 η, z + s • n ∈ ball z δ := fun s hs =>
    ball_subset_ball (min_le_right _ _) (good s hs).2.1
  have fm := h.meas
  have I1 : Integrable (fun p : ℝ × ℝ => f (z + η • n + p.2 • (v + p.1 • n)) - f (z + p.2 • (v + p.1 • n)))
      ((volume.restrict (Ioc 0 ε)).prod volume) := by
    refine Integrable.sub (box_int (R := R') (B := M) (fm.comp (by fun_prop)) ?_)
      (box_int (R := R') (B := M) (fm.comp (by fun_prop)) ?_)
    · intro m hm r
      exact hs' _ (ib1 η ⟨ηpos.le, le_rfl⟩) _ (hnear m (Ioc_subset_Icc_self hm)).1 r
    · intro m hm r
      exact hs' _ (mem_ball_self one_pos) _ (hnear m (Ioc_subset_Icc_self hm)).1 r
  have I2 : Integrable (fun p : ℝ × ℝ => (f (z + p.1 • n + p.2 • (v + ε • n)) - f (z + p.1 • n + p.2 • v)) / p.2)
      ((volume.restrict (Ioc 0 η)).prod volume) := by
    refine box_int (R := R) (B := B) (((fm.comp (by fun_prop)).sub (fm.comp (by fun_prop))).div
      measurable_snd) ?_
    intro s hs1 r
    exact hs _ (ib2 s (Ioc_subset_Icc_self hs1)) _ _ (by linarith) (by linarith)
      (hnear ε hεm).1 (hnear ε hεm).2 r
  have key := h.fub z v n hε.le ηpos.le I1 I2
  have L : κ * η * ε ≤ ∫ m in Ioc 0 ε, ∫ r : ℝ, (f (z + η • n + r • (v + m • n)) - f (z + r • (v + m • n))) := by
    have : ∫ m in Ioc 0 ε, κ * η = κ * η * ε := by simp [hε.le, mul_comm]
    rw [← this]
    refine setIntegral_mono_on (integrableOn_const (by simp)) I1.integral_prod_left measurableSet_Ioc ?_
    intro m hm
    have hm' := Ioc_subset_Icc_self hm
    rw [integral_sub (h.line_integrable _ (nz m hm')) (h.line_integrable _ (nz m hm'))]
    exact hJ m ⟨hm'.1, hm'.2.trans hεε⟩ η ⟨ηpos, min_le_right _ _⟩
  have U : ∫ s in Ioc 0 η, ∫ r : ℝ, (f (z + s • n + r • (v + ε • n)) - f (z + s • n + r • v)) / r
      ≤ κ * ε / 2 * η := by
    have : ∫ m in Ioc 0 η, κ * ε / 2 = κ * ε / 2 * η := by simp [ηpos.le, mul_comm]
    rw [← this]
    refine setIntegral_mono_on I2.integral_prod_left (integrableOn_const (by simp)) measurableSet_Ioc ?_
    intro s hs1
    have hs2 := good s (Ioc_subset_Icc_self hs1)
    rw [h.W_sub hs2.2.2 hv (nz ε hεm)]
    exact hs2.1.le
  have : 0 < κ * ε * η := by positivity
  nlinarith

end OMA472913

end Part3

section Part4
open MeasureTheory Set Metric Filter Topology
open scoped Pointwise ENNReal

namespace OMA472913

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {D : Set V} {f : V → ℝ} {M : ℝ}

theorem Prof.near_max (h : Prof D f M) {zs : V} (hzs : f zs = M) (huniq : ∀ z, M ≤ f z → z = zs)
    {δ : ℝ} (hδ : 0 < δ) : ∃ t, 0 < t ∧ t < 1 ∧ ∀ y, t * M < f y → ‖y - zs‖ < δ := by
  by_contra hcon
  push Not at hcon
  have hM := h.Mpos
  have ht : ∀ k : ℕ, 0 < 1 - 1 / ((k:ℝ) + 2) ∧ 1 - 1 / ((k:ℝ) + 2) < 1 := by
    intro k
    have h2 : (1:ℝ) / ((k:ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have h3 : (0:ℝ) < 1 / ((k:ℝ) + 2) := by positivity
    constructor <;> linarith
  choose y hy1 hy2 using fun k : ℕ => hcon _ (ht k).1 (ht k).2
  have hyD : ∀ k, y k ∈ D := by
    intro k
    by_contra hk
    have := hy1 k
    rw [h.out _ hk] at this
    have := mul_pos (ht k).1 hM
    linarith
  obtain ⟨a, haD, φ, hφ, hlim⟩ := h.comp.tendsto_subseq hyD
  have hT : Tendsto (fun k : ℕ => 1 - 1 / ((k:ℝ) + 2)) atTop (𝓝 1) := by
    have : Tendsto (fun k : ℕ => ((k:ℝ) + 2)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have := (tendsto_const_nhds (x := (1:ℝ))).div_atTop this
    simpa using this.const_sub 1
  have ha : M ≤ f a := by
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨c', hc1, hc2⟩ := exists_between (max_lt hc hM)
    have hc0 : 0 < c' := lt_of_le_of_lt (le_max_right _ _) hc1
    have hcl := h.usc c' hc0
    have : a ∈ {z | c' ≤ f z} := by
      refine hcl.mem_of_tendsto hlim ?_
      have h1 : Tendsto (fun k : ℕ => (1 - 1 / ((k:ℝ) + 2)) * M) atTop (𝓝 (1 * M)) := hT.mul_const M
      rw [one_mul] at h1
      have h2 := hφ.tendsto_atTop.eventually (h1.eventually (lt_mem_nhds hc2))
      filter_upwards [h2] with k hk
      exact (hk.trans (hy1 (φ k))).le
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hc1) this
  have haz := huniq a ha
  subst haz
  have h3 : Tendsto (fun k => ‖y (φ k) - a‖) atTop (𝓝 0) := by
    have := (hlim.sub_const a).norm
    simpa using this
  obtain ⟨k, hk⟩ := (h3.eventually (gt_mem_nhds hδ)).exists
  exact absurd (hy2 (φ k)) (not_le.2 hk)

theorem Prof.line_closed [FiniteDimensional ℝ V] (h : Prof D f M) {zs : V} (hzs : f zs = M)
    (huniq : ∀ z, M ≤ f z → z = zs) {z v : V}
    (hs : ∀ t : ℝ, t < 1 → ∃ r : ℝ, t * M < f (z + r • v)) : ∃ r : ℝ, z + r • v = zs := by
  have hcl : IsClosed ((Submodule.span ℝ {v} : Submodule ℝ V) : Set V) :=
    Submodule.closed_of_finiteDimensional _
  have : zs - z ∈ closure ((Submodule.span ℝ {v} : Submodule ℝ V) : Set V) := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨t, _, ht1, ht⟩ := h.near_max hzs huniq hδ
    obtain ⟨r, hr⟩ := hs t ht1
    refine ⟨r • v, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v), ?_⟩
    have := ht _ hr
    have e : zs - z - r • v = -(z + r • v - zs) := by abel
    rw [dist_eq_norm, e, norm_neg]
    exact this
  rw [hcl.closure_eq] at this
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 this
  exact ⟨r, by rw [hr]; abel⟩

variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

theorem layer_J (h : Prof D f M) (z : V) {v : V} (hv : v ≠ 0) {m : ℝ} (hm : 0 < m)
    (hle : ∀ r : ℝ, f (z + r • v) ≤ m) :
    ∫⁻ t in Ioo (0:ℝ) 1, volume {r : ℝ | t * m < f (z + r • v)} = ENNReal.ofReal (J f v z / m) := by
  have h1 := IntegralGeometry.BMAux.layer_lt (h.meas.comp (line_meas z v)) (fun u => h.nonneg _) hm hle
  have h2 := ofReal_integral_eq_lintegral_ofReal (h.line_integrable z hv)
    (Eventually.of_forall fun u => h.nonneg _)
  simp only [Function.comp_apply] at h1
  rw [← h2] at h1
  rw [ENNReal.ofReal_div_of_pos hm]
  unfold J
  rw [h1, mul_comm, ENNReal.mul_div_cancel_right (by simpa using hm) ENNReal.ofReal_ne_top]

theorem Prof.bm (h : Prof D f M) {z0 z1 v : V} (hv : v ≠ 0) {m0 m1 : ℝ} (hm0 : 0 < m0) (hm1 : 0 < m1)
    (h0 : ∀ r : ℝ, f (z0 + r • v) ≤ m0) (h1 : ∀ r : ℝ, f (z1 + r • v) ≤ m1)
    (s0 : ∀ t : ℝ, t < 1 → ∃ r : ℝ, t * m0 < f (z0 + r • v))
    (s1 : ∀ t : ℝ, t < 1 → ∃ r : ℝ, t * m1 < f (z1 + r • v)) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    ((1 - l) * m0 + l * m1) * ((1 - l) * (J f v z0 / m0) + l * (J f v z1 / m1)) ≤
      J f v ((1 - l) • z0 + l • z1) := by
  have hl' : 0 < 1 - l := by linarith
  set c := (1 - l) * m0 + l * m1 with hc
  have cpos : 0 < c := by positivity
  set zl := (1 - l) • z0 + l • z1 with hzl
  have J0n : ∀ z, 0 ≤ J f v z := fun z => integral_nonneg fun r => h.nonneg _
  have hmeas : Measurable fun r : ℝ => min (f (zl + r • v)) c :=
    (h.meas.comp (line_meas zl v)).min measurable_const
  have L := IntegralGeometry.BMAux.layer_lt hmeas (fun u => le_min (h.nonneg _) cpos.le) cpos
    (fun u => min_le_right _ _)
  have L2 : ∫⁻ u : ℝ, ENNReal.ofReal (min (f (zl + u • v)) c) ≤ ENNReal.ofReal (J f v zl) := by
    unfold J
    rw [ofReal_integral_eq_lintegral_ofReal (h.line_integrable zl hv)
      (Eventually.of_forall fun u => h.nonneg _)]
    exact lintegral_mono fun u => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  rw [L] at L2
  have ms : ∀ (z : V) (t m : ℝ), MeasurableSet {r : ℝ | t * m < f (z + r • v)} := fun z t m =>
    measurableSet_lt measurable_const (h.meas.comp (line_meas z v))
  have L3 : ∀ t ∈ Ioo (0:ℝ) 1, ENNReal.ofReal (1 - l) * volume {r : ℝ | t * m0 < f (z0 + r • v)} +
      ENNReal.ofReal l * volume {r : ℝ | t * m1 < f (z1 + r • v)} ≤
      volume {u : ℝ | t * c < min (f (zl + u • v)) c} := by
    intro t ht
    have b := IntegralGeometry.bm1d_smul (ms z0 t m0) (ms z1 t m1) (s0 t ht.2) (s1 t ht.2) hl'
      (by linarith)
    rw [sub_sub_cancel] at b
    refine b.trans (measure_mono ?_)
    rintro _ ⟨_, ⟨r0, hr0, rfl⟩, _, ⟨r1, hr1, rfl⟩, rfl⟩
    have d0 : 0 < t * m0 := mul_pos ht.1 hm0
    have d1 : 0 < t * m1 := mul_pos ht.1 hm1
    have hr0' : t * m0 < f (z0 + r0 • v) := hr0
    have hr1' : t * m1 < f (z1 + r1 • v) := hr1
    have D0 : z0 + r0 • v ∈ D := by
      by_contra hk; rw [h.out _ hk] at hr0'; linarith
    have D1 : z1 + r1 • v ∈ D := by
      by_contra hk; rw [h.out _ hk] at hr1'; linarith
    have cc := h.conc.2 D0 D1 hl'.le hl0.le (by ring)
    have e : (1 - l) • (z0 + r0 • v) + l • (z1 + r1 • v) = zl + ((1 - l) * r0 + l * r1) • v := by
      rw [hzl]; module
    rw [e] at cc
    simp only [smul_eq_mul] at cc
    show t * c < min (f (zl + ((1 - l) * r0 + l * r1) • v)) c
    refine lt_min ?_ ?_
    · refine lt_of_lt_of_le ?_ cc
      have q1 := mul_lt_mul_of_pos_left hr0' hl'
      have q2 := mul_lt_mul_of_pos_left hr1' hl0
      rw [hc]; nlinarith
    · nlinarith [ht.2]
  have mono : ∀ (z : V) (m : ℝ), 0 < m → Measurable fun t : ℝ => volume {r : ℝ | t * m < f (z + r • v)} := by
    intro z m hm
    refine Antitone.measurable fun a b hab => measure_mono fun r hr => ?_
    have : a * m ≤ b * m := mul_le_mul_of_nonneg_right hab hm.le
    have hr' : b * m < f (z + r • v) := hr
    show a * m < f (z + r • v)
    exact this.trans_lt hr'
  have L4 : ENNReal.ofReal ((1 - l) * (J f v z0 / m0) + l * (J f v z1 / m1)) ≤
      ∫⁻ t in Ioo (0:ℝ) 1, volume {u : ℝ | t * c < min (f (zl + u • v)) c} := by
    refine le_trans (le_of_eq ?_) (setLIntegral_mono' measurableSet_Ioo L3)
    rw [lintegral_add_left ((mono z0 m0 hm0).const_mul _), lintegral_const_mul _ (mono z0 m0 hm0),
      lintegral_const_mul _ (mono z1 m1 hm1), layer_J h z0 hv hm0 h0, layer_J h z1 hv hm1 h1,
      ← ENNReal.ofReal_mul hl'.le, ← ENNReal.ofReal_mul hl0.le, ENNReal.ofReal_add]
    · have := J0n z0; positivity
    · have := J0n z1; positivity
  have L5 := (mul_le_mul_right L4 (ENNReal.ofReal c)).trans L2
  rw [← ENNReal.ofReal_mul cpos.le] at L5
  exact (ENNReal.ofReal_le_ofReal_iff (J0n _)).1 L5

/-- sup data on a line -/
theorem Prof.sup_line (h : Prof D f M) {z v : V} (hJ : 0 < J f v z) :
    ∃ m, 0 < m ∧ m ≤ M ∧ (∀ r : ℝ, f (z + r • v) ≤ m) ∧
      ∀ t : ℝ, t < 1 → ∃ r : ℝ, t * m < f (z + r • v) := by
  have hb : BddAbove (range fun r : ℝ => f (z + r • v)) := ⟨M, by rintro _ ⟨r, rfl⟩; exact h.le _⟩
  have hle : ∀ r : ℝ, f (z + r • v) ≤ ⨆ r : ℝ, f (z + r • v) := fun r => le_ciSup hb r
  have hpos : 0 < ⨆ r : ℝ, f (z + r • v) := by
    by_contra hcon
    have : J f v z ≤ 0 := integral_nonpos fun r => (hle r).trans (not_lt.1 hcon)
    linarith
  refine ⟨_, hpos, ciSup_le fun r => h.le _, hle, fun t ht => ?_⟩
  exact exists_lt_of_lt_ciSup (f := fun r : ℝ => f (z + r • v)) (by nlinarith)

theorem Prof.bm_sqrt (h : Prof D f M) {z0 z1 v : V} (hv : v ≠ 0) (h0 : 0 < J f v z0)
    (h1 : 0 < J f v z1) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    (1 - l) ^ 2 * J f v z0 + 2 * l * (1 - l) * √(J f v z0 * J f v z1) + l ^ 2 * J f v z1 ≤
      J f v ((1 - l) • z0 + l • z1) := by
  obtain ⟨m0, p0, -, a0, b0⟩ := h.sup_line h0
  obtain ⟨m1, p1, -, a1, b1⟩ := h.sup_line h1
  refine le_trans ?_ (h.bm hv p0 p1 a0 a1 b0 b1 hl0 hl1)
  set A := J f v z0
  set B := J f v z1
  have hl' : 0 < 1 - l := by linarith
  have key : 2 * √(A * B) ≤ m1 * A / m0 + m0 * B / m1 := by
    have e : A * B = (m1 * A / m0) * (m0 * B / m1) := by field_simp
    have hx : 0 < m1 * A / m0 := by positivity
    have hy : 0 < m0 * B / m1 := by positivity
    rw [e, Real.sqrt_mul hx.le]
    nlinarith [sq_nonneg (√(m1 * A / m0) - √(m0 * B / m1)), Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
  have e2 : ((1 - l) * m0 + l * m1) * ((1 - l) * (A / m0) + l * (B / m1)) =
      (1 - l) ^ 2 * A + l * (1 - l) * (m1 * A / m0 + m0 * B / m1) + l ^ 2 * B := by
    field_simp; ring
  rw [e2]
  have : 0 < l * (1 - l) := by positivity
  nlinarith

theorem Prof.bm_eq (h : Prof D f M) {z0 z1 v : V} (hv : v ≠ 0) (h0 : 0 < J f v z0)
    (hm0 : ∀ z, J f v z ≤ J f v z0) (hm1 : J f v z1 = J f v z0) {m0 m1 : ℝ} (p0 : 0 < m0) (p1 : 0 < m1)
    (a0 : ∀ r : ℝ, f (z0 + r • v) ≤ m0) (a1 : ∀ r : ℝ, f (z1 + r • v) ≤ m1)
    (s0 : ∀ t : ℝ, t < 1 → ∃ r : ℝ, t * m0 < f (z0 + r • v))
    (s1 : ∀ t : ℝ, t < 1 → ∃ r : ℝ, t * m1 < f (z1 + r • v)) : m0 = m1 := by
  have b := (h.bm hv p0 p1 a0 a1 s0 s1 (l := 1/2) (by norm_num) (by norm_num)).trans (hm0 _)
  rw [hm1] at b
  set A := J f v z0
  have e : ((1 - 1/2) * m0 + 1/2 * m1) * ((1 - 1/2) * (A / m0) + 1/2 * (A / m1)) =
      A * ((m0 + m1) ^ 2 / (4 * (m0 * m1))) := by field_simp; ring
  rw [e] at b
  have b2 : (m0 + m1) ^ 2 / (4 * (m0 * m1)) ≤ 1 := by
    by_contra hc
    nlinarith [not_le.1 hc]
  rw [div_le_one (by positivity)] at b2
  nlinarith [sq_nonneg (m0 - m1)]

end OMA472913

end Part4

section Part5
open MeasureTheory Set Metric Filter Topology
open scoped Pointwise ENNReal

namespace OMA472913

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {D : Set V} {f : V → ℝ} {M : ℝ}

theorem J_shift (f : V → ℝ) (v z : V) (a : ℝ) : J f v (z + a • v) = J f v z := by
  unfold J
  rw [← integral_add_left_eq_self (fun r : ℝ => f (z + r • v)) a]
  congr 1
  ext r
  congr 1
  module

theorem Prof.pos_int (h : Prof D f M) {zs : V} (hzD : zs ∈ D) (hzs : f zs = M) {z : V}
    (hz : z ∈ interior D) : 0 < f z := by
  have hc : ContinuousAt (fun e : ℝ => z + e • (z - zs)) 0 := by fun_prop
  have h1 : ∀ᶠ e : ℝ in 𝓝 0, z + e • (z - zs) ∈ D := by
    apply hc.eventually
    simp only [zero_smul, add_zero]
    exact mem_interior_iff_mem_nhds.1 hz
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 h1
  have h2 := hb (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  set e := δ / 2 with he
  have e0 : 0 < e := half_pos hδ
  have cc := (h.conc.2) hzD h2 (a := e / (1 + e)) (b := 1 / (1 + e)) (by positivity) (by positivity)
    (by field_simp; ring)
  have eq : (e / (1 + e)) • zs + (1 / (1 + e)) • (z + e • (z - zs)) = z := by
    have : (1 + e) ≠ 0 := by positivity
    have q : (1 / (1 + e)) + (1 / (1 + e)) * e = 1 := by field_simp
    calc _ = (e / (1 + e) - (1 / (1 + e)) * e) • zs + ((1 / (1 + e)) + (1 / (1 + e)) * e) • z := by module
      _ = z := by rw [q, one_smul, div_mul_eq_mul_div, one_mul, sub_self, zero_smul, zero_add]
  rw [eq, hzs] at cc
  simp only [smul_eq_mul] at cc
  have p1 : 0 < e / (1 + e) * M := mul_pos (by positivity) h.Mpos
  have p2 : 0 ≤ 1 / (1 + e) * f (z + e • (z - zs)) := mul_nonneg (by positivity) (h.nonneg _)
  linarith

variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

theorem Prof.J_pos (h : Prof D f M) {zs : V} (hzD : zs ∈ D) (hzs : f zs = M) {z v : V}
    (hz : z ∈ interior D) (hv : v ≠ 0) : 0 < J f v z := by
  unfold J
  rw [integral_pos_iff_support_of_nonneg (fun r => h.nonneg _) (h.line_integrable z hv)]
  have ho : IsOpen {r : ℝ | z + r • v ∈ interior D} := isOpen_interior.preimage (by fun_prop)
  refine lt_of_lt_of_le (ho.measure_pos volume ⟨0, by simpa using hz⟩) (measure_mono ?_)
  intro r hr
  exact (h.pos_int hzD hzs hr).ne'

variable [FiniteDimensional ℝ V]

theorem Prof.max_of_W (h : Prof D f M) {zs : V} (hzD : zs ∈ D) (hzs : f zs = M) {z v : V}
    (hz : z ∈ interior D) (hv : v ≠ 0) (hmax : ∀ w, w ≠ 0 → W f z w ≤ W f z v) (z' : V) :
    J f v z' ≤ J f v z := by
  by_contra hcon
  push Not at hcon
  have Jz := h.J_pos hzD hzs hz hv
  -- a line through the interior
  obtain ⟨z1, hz1, hJ1⟩ : ∃ z1 ∈ interior D, J f v z < J f v z1 := by
    have b := h.bm_sqrt hv Jz (Jz.trans hcon) (l := 1/2) (by norm_num) (by norm_num)
    have s : J f v z < √(J f v z * J f v z') := by
      rw [Real.lt_sqrt Jz.le]; nlinarith
    obtain ⟨r, hr⟩ : ∃ r : ℝ, z' + r • v ∈ D := by
      by_contra hk
      push Not at hk
      have : J f v z' = 0 := by
        unfold J
        simp [fun r : ℝ => h.out _ (hk r)]
      linarith
    refine ⟨(1/2 : ℝ) • z + (1/2 : ℝ) • (z' + r • v),
      h.conv.combo_interior_closure_mem_interior hz (subset_closure hr) (by norm_num) (by norm_num)
        (by norm_num), ?_⟩
    have e : (1/2 : ℝ) • z + (1/2 : ℝ) • (z' + r • v) =
        ((1 - 1/2 : ℝ) • z + (1/2 : ℝ) • z') + (r / 2) • v := by module
    rw [e, J_shift]
    nlinarith
  have cA : ContinuousAt (fun w => J f w z) v :=
    ContinuousAt.comp_of_eq (f := fun w : V => (z, w)) (h.J_cont hz hv) (by fun_prop) rfl
  have cB : ContinuousAt (fun w => J f w z1) v :=
    ContinuousAt.comp_of_eq (f := fun w : V => (z1, w)) (h.J_cont hz1 hv) (by fun_prop) rfl
  have cF : ContinuousAt (fun w => 2 * √(J f w z * J f w z1) - 2 * J f w z) v :=
    ((cA.mul cB).sqrt.const_mul 2).sub (cA.const_mul 2)
  obtain ⟨c0, hc0, hF⟩ : ∃ c0 > 0, c0 < 2 * √(J f v z * J f v z1) - 2 * J f v z := by
    have s : J f v z < √(J f v z * J f v z1) := by
      rw [Real.lt_sqrt Jz.le]; nlinarith
    obtain ⟨c, h1, h2⟩ := exists_between (show 0 < 2 * √(J f v z * J f v z1) - 2 * J f v z by linarith)
    exact ⟨c, h1, h2⟩
  have ev : ∀ᶠ w in 𝓝 v, c0 < 2 * √(J f w z * J f w z1) - 2 * J f w z ∧ 0 < J f w z ∧
      0 < J f w z1 - J f w z ∧ w ≠ 0 := by
    filter_upwards [cF.eventually (lt_mem_nhds hF), cA.eventually (lt_mem_nhds Jz),
      (cB.sub cA).eventually (lt_mem_nhds (sub_pos.2 hJ1)), isOpen_ne.mem_nhds hv] with w a b c d
    exact ⟨a, b, c, d⟩
  have cm : ContinuousAt (fun m : ℝ => v + m • (z1 - z)) 0 := by fun_prop
  have ev2 := cm.eventually (p := fun w => c0 < 2 * √(J f w z * J f w z1) - 2 * J f w z ∧
      0 < J f w z ∧ 0 < J f w z1 - J f w z ∧ w ≠ 0) (by simpa using ev)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 ev2
  refine h.vary (n := z1 - z) hz hv hmax (κ := c0 / 2) (ε₀ := δ / 2) (by positivity) (by positivity) ?_
  intro m hm l hl
  obtain ⟨a1, a2, a3, a4⟩ := hb (y := m) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hm.1]; linarith [hm.2])
  have b := h.bm_sqrt a4 a2 (by linarith : 0 < J f (v + m • (z1 - z)) z1) hl.1
    (by linarith [hl.2])
  have e : (1 - l) • z + l • z1 = z + l • (z1 - z) := by module
  rw [e] at b
  have q1 : 0 < l * (1 - l) := mul_pos hl.1 (by linarith [hl.2])
  have q2 := mul_lt_mul_of_pos_left a1 q1
  have q3 : l * (1/2) ≤ l * (1 - l) := mul_le_mul_of_nonneg_left (by linarith [hl.2]) hl.1.le
  have q4 := mul_le_mul_of_nonneg_right q3 hc0.le
  have q5 : 0 ≤ l ^ 2 * (J f (v + m • (z1 - z)) z1 - J f (v + m • (z1 - z)) z) := by positivity
  nlinarith

omit [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [FiniteDimensional ℝ V] in
theorem W_smul (f : V → ℝ) (z v : V) {l : ℝ} (hl : 0 < l) : W f z (l • v) = W f z v := by
  unfold W
  have := integral_comp_mul_left_Ioi (fun r : ℝ => (f (z + r • v) - f (z + r • (-v))) / r) 0 hl
  rw [mul_zero, smul_eq_mul] at this
  have h2 := congrArg (fun x => l * x) this
  rw [mul_inv_cancel_left₀ hl.ne', ← integral_const_mul] at h2
  rw [← h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : r ≠ 0 := (ne_of_gt hr)
  simp only [smul_neg, smul_smul, mul_comm l r]
  field_simp

omit [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [FiniteDimensional ℝ V] in
theorem W_neg (f : V → ℝ) (z v : V) : W f z (-v) = -W f z v := by
  unfold W
  rw [← integral_neg]
  congr 1
  ext r
  rw [neg_neg]; ring

theorem Prof.exists_Wmax (h : Prof D f M) {z v : V} (hz : z ∈ interior D) (hv : v ≠ 0) :
    ∃ w, ‖w‖ = 1 ∧ ∀ u, u ≠ 0 → W f z u ≤ W f z w := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  have nv := norm_pos_iff.2 hv
  have ne : (sphere (0:V) 1).Nonempty := ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nv.ne']⟩
  have cont : ContinuousOn (fun w => W f z w) (sphere (0:V) 1) := by
    intro w hw
    have : w ≠ 0 := by
      rintro rfl
      simp at hw
    exact (ContinuousAt.comp_of_eq (f := fun w : V => (z, w)) (h.W_cont hz this)
      (by fun_prop) rfl).continuousWithinAt
  obtain ⟨w, hw, hmax⟩ := (isCompact_sphere (0:V) 1).exists_isMaxOn ne cont
  refine ⟨w, by simpa using hw, fun u hu => ?_⟩
  have nu := norm_pos_iff.2 hu
  rw [← W_smul f z u (inv_pos.2 nu)]
  apply hmax
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nu.ne']

theorem Prof.T2_int (h : Prof D f M) {zs : V} (hzs : f zs = M) (huniq : ∀ z, M ≤ f z → z = zs)
    (hsym : ∀ v, v ≠ 0 → ∀ z, (∀ z', J f v z' ≤ J f v z) →
      ∃ a : ℝ, ∀ r : ℝ, f (z + (a + r) • v) = f (z + (a - r) • v))
    (hi : zs ∈ interior D) {v : V} (hv : v ≠ 0) (z' : V) : J f v z' ≤ J f v zs := by
  have hzD := interior_subset hi
  obtain ⟨w, hw1, hw⟩ := h.exists_Wmax hi hv
  have w0 : w ≠ 0 := by rintro rfl; simp at hw1
  obtain ⟨a, ha⟩ := hsym w w0 zs (h.max_of_W hzD hzs hi w0 hw)
  have a0 : a = 0 := by
    have h1 := ha a
    rw [sub_self, zero_smul, add_zero, hzs] at h1
    have h2 := huniq _ h1.ge
    have h3 : (a + a) • w = 0 := by simpa using h2
    rcases smul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exact absurd h4 w0
  have W0 : W f zs w = 0 := by
    unfold W
    have : ∀ r : ℝ, (f (zs + r • w) - f (zs + r • (-w))) / r = 0 := by
      intro r
      have := ha r
      rw [a0, zero_add, zero_sub, neg_smul] at this
      rw [smul_neg, this, sub_self, zero_div]
    simp only [this, integral_zero]
  have allz : ∀ u, u ≠ 0 → W f zs u = 0 := by
    intro u hu
    have h1 := hw u hu
    have h2 := hw (-u) (neg_ne_zero.2 hu)
    rw [W_neg] at h2
    linarith
  exact h.max_of_W hzD hzs hi hv (fun u hu => by rw [allz u hu, allz v hv]) z'

end OMA472913

end Part5

section Part6
open MeasureTheory Set Metric Filter Topology
open scoped Pointwise ENNReal

namespace OMA472913

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {D : Set V} {f : V → ℝ} {M : ℝ}
variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [FiniteDimensional ℝ V]

theorem Prof.W_integrable (h : Prof D f M) {z v : V} (hz : z ∈ interior D) (hv : v ≠ 0) :
    Integrable fun r : ℝ => (f (z + r • v) - f (z + r • (-v))) / r := by
  have p1 := norm_pos_iff.2 hv
  obtain ⟨δ, hδ, B, hB, R, hR, hs⟩ := h.quot_bound hz p1 p1
  exact (ind_int R B).mono' (((h.meas.comp (line_meas z v)).sub
      (h.meas.comp (line_meas z (-v)))).div measurable_id).aestronglyMeasurable
      (Eventually.of_forall fun r => hs z (mem_ball_self hδ) (-v) v (norm_neg v).ge (norm_neg v).le
        le_rfl le_rfl r)

/-- lower bound near a boundary maximum -/
theorem Prof.W_lower (h : Prof D f M) {zs z0 : V} (hzD : zs ∈ D) (hzs : f zs = M)
    (hni : zs ∉ interior D) (hz0 : z0 ∈ interior D) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1/4)
    (hzε : zs + ε • (z0 - zs) ∈ interior D) :
    M / 2 * Real.log (1 / 4 / ε) - 3 * M * ε ≤ W f (zs + ε • (z0 - zs)) (z0 - zs) := by
  have hM := h.Mpos
  set v := z0 - zs with hv
  have v0 : v ≠ 0 := by
    intro h0
    apply hni
    rwa [← sub_eq_zero.1 h0]
  have z0D := interior_subset hz0
  have out : ∀ s : ℝ, s < 0 → f (zs + s • v) = 0 := by
    intro s hs
    apply h.out
    intro hD
    apply hni
    have h1 : 0 < 1 - s := by linarith
    have := h.conv.combo_interior_closure_mem_interior hz0 (subset_closure hD)
      (a := -s / (1 - s)) (b := 1 / (1 - s)) (div_pos (by linarith) h1) (by positivity)
      (by field_simp; ring)
    convert this using 1
    have q : (1 - s) ≠ 0 := h1.ne'
    have q2 : (-s / (1 - s)) + 1 / (1 - s) = 1 := by field_simp; ring
    have e : (-s / (1 - s)) • z0 + (1 / (1 - s)) • (zs + s • v) =
      ((-s / (1 - s)) + 1 / (1 - s)) • zs := by
      rw [hv]; 
      have : z0 = zs + (z0 - zs) := by abel
      have q3 : -s / (1 - s) + 1 / (1 - s) * s = 0 := by field_simp; ring
      calc _ = ((-s / (1 - s)) + 1 / (1 - s)) • zs + (-s / (1 - s) + 1 / (1 - s) * s) • (z0 - zs) := by module
        _ = _ := by rw [q3, zero_smul, add_zero]
    rw [e, q2, one_smul]
  have low : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (1 - s) * M ≤ f (zs + s • v) := by
    intro s hs0 hs1
    have cc := (h.conc.2) hzD z0D (a := 1 - s) (b := s) (by linarith) hs0 (by ring)
    have e : (1 - s) • zs + s • z0 = zs + s • v := by rw [hv]; module
    rw [e, hzs] at cc
    simp only [smul_eq_mul] at cc
    have := mul_nonneg hs0 (h.nonneg z0)
    linarith
  have near : ∀ r : ℝ, 0 < r → r ≤ ε → -(3 * r * M) ≤ f (zs + (ε + r) • v) - f (zs + (ε - r) • v) := by
    intro r hr hrε
    have P : zs + (ε - r) • v ∈ D := by
      have := h.conv hzD z0D (a := 1 - (ε - r)) (b := ε - r) (by linarith) (by linarith) (by ring)
      convert this using 1
      rw [hv]; module
    have d : 0 < 1 - ε + r := by linarith
    have cc := (h.conc.2) P z0D (a := 1 - 2 * r / (1 - ε + r)) (b := 2 * r / (1 - ε + r))
      (by rw [sub_nonneg, div_le_one d]; linarith) (by positivity) (by ring)
    have q : (1 - 2 * r / (1 - ε + r)) * (ε - r) + 2 * r / (1 - ε + r) = ε + r := by
      field_simp; ring
    have e : (1 - 2 * r / (1 - ε + r)) • (zs + (ε - r) • v) + (2 * r / (1 - ε + r)) • z0 =
        zs + (ε + r) • v := by
      rw [← q, hv]; module
    rw [e] at cc
    simp only [smul_eq_mul] at cc
    have t1 : 2 * r / (1 - ε + r) ≤ 3 * r := by
      rw [div_le_iff₀ d]; nlinarith
    have t2 : 2 * r / (1 - ε + r) * f (zs + (ε - r) • v) ≤ 3 * r * M :=
      mul_le_mul t1 (h.le _) (h.nonneg _) (by positivity)
    have t3 : 0 ≤ 2 * r / (1 - ε + r) * f z0 := mul_nonneg (by positivity) (h.nonneg _)
    linarith
  have F := (h.W_integrable hzε v0)
  have e1 : ∀ r : ℝ, zs + ε • v + r • v = zs + (ε + r) • v := fun r => by module
  have e2 : ∀ r : ℝ, zs + ε • v + r • (-v) = zs + (ε - r) • v := fun r => by module
  simp only [e1, e2] at F
  unfold W
  simp only [e1, e2]
  set g := fun r : ℝ => (f (zs + (ε + r) • v) - f (zs + (ε - r) • v)) / r with hg
  have split1 : ∫ r in Ioi (0:ℝ), g r = (∫ r in Ioc 0 ε, g r) + ∫ r in Ioi ε, g r := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi F.integrableOn F.integrableOn,
      Ioc_union_Ioi_eq_Ioi hε.le]
  have split2 : ∫ r in Ioi ε, g r = (∫ r in Ioc ε (1/4), g r) + ∫ r in Ioi (1/4 : ℝ), g r := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi F.integrableOn F.integrableOn,
      Ioc_union_Ioi_eq_Ioi hε1.le]
  have I1 : -(3 * M) * ε ≤ ∫ r in Ioc 0 ε, g r := by
    have : ∫ r in Ioc 0 ε, (-(3 * M)) = -(3 * M) * ε := by simp [hε.le, mul_comm]
    rw [← this]
    refine setIntegral_mono_on (integrableOn_const (by simp)) F.integrableOn measurableSet_Ioc ?_
    intro r hr
    rw [hg]
    simp only
    rw [le_div_iff₀ hr.1]
    have := near r hr.1 hr.2
    linarith
  have I2 : M / 2 * Real.log (1 / 4 / ε) ≤ ∫ r in Ioc ε (1/4), g r := by
    have e : ∫ r in Ioc ε (1/4), M / 2 * r⁻¹ = M / 2 * Real.log (1 / 4 / ε) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hε1.le,
        integral_inv_of_pos hε (by norm_num)]
    rw [← e]
    refine setIntegral_mono_on ?_ F.integrableOn measurableSet_Ioc ?_
    · have : IntervalIntegrable (fun r : ℝ => r⁻¹) volume ε (1/4) := by
        rw [intervalIntegrable_inv_iff]
        right
        rw [uIcc_of_le hε1.le]
        intro hh; linarith [hh.1]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε1.le).1 this).const_mul _
    · intro r hr
      have r0 : 0 < r := hε.trans hr.1
      rw [hg]
      simp only
      rw [out (ε - r) (by linarith [hr.1]), sub_zero, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_right ?_ r0.le
      have := low (ε + r) (by linarith) (by linarith [hr.2])
      nlinarith [hr.2]
  have I3 : 0 ≤ ∫ r in Ioi (1/4 : ℝ), g r := by
    refine setIntegral_nonneg measurableSet_Ioi fun r hr => ?_
    have hr' : (1/4 : ℝ) < r := hr
    rw [hg]
    simp only
    rw [out (ε - r) (by linarith), sub_zero]
    exact div_nonneg (h.nonneg _) (by linarith)
  rw [split1, split2]
  linarith

theorem Prof.W_upper (h : Prof D f M) {zs z0 : V} (hzD : zs ∈ D) (hzs : f zs = M)
    (huniq : ∀ z, M ≤ f z → z = zs) (hz0 : z0 ∈ interior D)
    (hsym : ∀ v, v ≠ 0 → ∀ z, (∀ z', J f v z' ≤ J f v z) →
      ∃ a : ℝ, ∀ r : ℝ, f (z + (a + r) • v) = f (z + (a - r) • v)) :
    ∃ C : ℝ, ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ w : V, ‖w‖ = 1 →
      (∀ z', J f w z' ≤ J f w (zs + ε • (z0 - zs))) → W f (zs + ε • (z0 - zs)) w ≤ C := by
  have hM := h.Mpos
  have f0 := h.pos_int hzD hzs hz0
  have z0D := interior_subset hz0
  obtain ⟨m0, hm0, hm0'⟩ := exists_between f0
  have c0 : ContinuousAt f z0 := h.contAt (fun hh => hh.2 hz0)
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1 (c0.eventually (lt_mem_nhds hm0'))
  set L := ρ * m0 / (2 * M) with hL
  have Lpos : 0 < L := by positivity
  obtain ⟨t, ht0, ht1, ht⟩ := h.near_max hzs huniq (half_pos Lpos)
  obtain ⟨R, hR, hsupp⟩ := h.supp zs one_pos
  refine ⟨2 * M / L * R, min (min (1 - t) 1) (1 / (‖z0 - zs‖ + 1)) / 2, by
    have : 0 < 1 - t := by linarith
    positivity, ?_⟩
  intro ε hε hεle w hw hmax
  have w0 : w ≠ 0 := by rintro rfl; simp at hw
  have t1 : 0 < 1 - t := by linarith
  have mpos : 0 < min (min (1 - t) 1) (1 / (‖z0 - zs‖ + 1)) := by positivity
  have hε2 : ε < min (min (1 - t) 1) (1 / (‖z0 - zs‖ + 1)) := by linarith
  have a1 : ε < 1 - t := hε2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have a2 : ε < 1 := hε2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have a3 : ε * (‖z0 - zs‖ + 1) < 1 := by
    have := hε2.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity)] at this
  set z := zs + ε • (z0 - zs) with hz
  have zb : z ∈ ball zs 1 := by
    rw [mem_ball, dist_eq_norm, hz, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    nlinarith
  have fz : t * M < f z := by
    have cc := (h.conc.2) hzD z0D (a := 1 - ε) (b := ε) (by linarith) hε.le (by ring)
    have e : (1 - ε) • zs + ε • z0 = z := by rw [hz]; module
    rw [e, hzs] at cc
    simp only [smul_eq_mul] at cc
    have := mul_pos hε f0
    nlinarith
  obtain ⟨a, ha⟩ := hsym w w0 z hmax
  have aL : |a| < L / 2 := by
    have h1 := ha a
    rw [sub_self, zero_smul, add_zero] at h1
    have n1 := ht z fz
    have n2 := ht (z + (a + a) • w) (by rw [h1]; exact fz)
    have n3 := norm_sub_le (z + (a + a) • w - zs) (z - zs)
    have e : z + (a + a) • w - zs - (z - zs) = (2 * a) • w := by module
    rw [e, norm_smul, hw, mul_one, Real.norm_eq_abs, abs_mul, abs_two] at n3
    linarith
  -- lower bound for the integral
  have Jlow : 4 * M * L ≤ J f w z := by
    refine le_trans ?_ (hmax z0)
    have e : ∫ r : ℝ, (Ioo (-ρ) ρ).indicator (fun _ => m0) r = 4 * M * L := by
      rw [integral_indicator measurableSet_Ioo]
      simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
      rw [Real.volume_real_Ioo_of_le (by linarith), hL]
      field_simp; ring
    rw [← e]
    refine integral_mono ?_ (h.line_integrable z0 w0) ?_
    · rw [integrable_indicator_iff measurableSet_Ioo]
      exact integrableOn_const (by simp)
    · intro r
      by_cases hr : r ∈ Ioo (-ρ) ρ
      · simp only [indicator_of_mem hr]
        refine (hb ?_).le
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hw, mul_one, Real.norm_eq_abs]
        exact abs_lt.2 hr
      · simp only [indicator_of_notMem hr]
        exact h.nonneg _
  -- a far point of the support
  obtain ⟨r1, hr1, hr1'⟩ : ∃ r1 : ℝ, 3 / 2 * L ≤ |r1 - a| ∧ f (z + r1 • w) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : J f w z ≤ ∫ r : ℝ, (Ioo (a - 3 / 2 * L) (a + 3 / 2 * L)).indicator (fun _ => M) r := by
      refine integral_mono (h.line_integrable z w0) ?_ ?_
      · rw [integrable_indicator_iff measurableSet_Ioo]
        exact integrableOn_const (by simp)
      · intro r
        by_cases hr : r ∈ Ioo (a - 3 / 2 * L) (a + 3 / 2 * L)
        · simp only [indicator_of_mem hr]; exact h.le _
        · simp only [indicator_of_notMem hr]
          refine (hcon r ?_).le
          by_contra hk
          have := abs_lt.1 (not_le.1 hk)
          exact hr ⟨by linarith [this.1], by linarith [this.2]⟩
    rw [integral_indicator measurableSet_Ioo] at this
    simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at this
    rw [Real.volume_real_Ioo_of_le (by linarith)] at this
    have : 0 < M * L := by positivity
    nlinarith
  obtain ⟨b, hbL, hbD⟩ : ∃ b : ℝ, b ≤ -L ∧ z + b • w ∈ D := by
    have aL' := abs_lt.1 aL
    refine ⟨a - |r1 - a|, by linarith, ?_⟩
    by_contra hk
    have h1 := h.out _ hk
    rcases abs_cases (r1 - a) with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e, ← ha (r1 - a), add_sub_cancel] at h1
      exact hr1' h1
    · rw [e, sub_neg_eq_add, add_sub_cancel] at h1
      exact hr1' h1
  have pt : ∀ r : ℝ, 0 < r → (f (z + r • w) - f (z + r • (-w))) / r ≤
      (Ioc 0 R).indicator (fun _ => 2 * M / L) r := by
    intro r hr
    by_cases hrR : r ≤ R
    · rw [indicator_of_mem (show r ∈ Ioc 0 R from ⟨hr, hrR⟩), div_le_iff₀ hr]
      have hfm := h.le (z + r • w)
      have hfn := h.nonneg (z + r • (-w))
      have e0 : 2 * M / L * r = 2 * r / L * M := by ring
      by_cases hrL : r ≤ L
      · by_cases hD : z + r • w ∈ D
        · have d : 0 < r - b := by linarith
          have cc := (h.conc.2) hD hbD (a := 1 - 2 * r / (r - b)) (b := 2 * r / (r - b))
            (by rw [sub_nonneg, div_le_one d]; linarith) (by positivity) (by ring)
          have q : (1 - 2 * r / (r - b)) * r + 2 * r / (r - b) * b = -r := by
            field_simp; ring
          have e : (1 - 2 * r / (r - b)) • (z + r • w) + (2 * r / (r - b)) • (z + b • w) =
              z + r • (-w) := by
            have : r • (-w) = (-r) • w := by module
            rw [this, ← q]; module
          rw [e] at cc
          simp only [smul_eq_mul] at cc
          have k1 : 2 * r / (r - b) ≤ 2 * r / L :=
            div_le_div_of_nonneg_left (by positivity) Lpos (by linarith)
          have k2 : 2 * r / (r - b) * f (z + r • w) ≤ 2 * r / L * M :=
            mul_le_mul k1 hfm (h.nonneg _) (by positivity)
          have k3 : 0 ≤ 2 * r / (r - b) * f (z + b • w) := mul_nonneg (by positivity) (h.nonneg _)
          rw [e0]; linarith
        · rw [h.out _ hD]
          have : 0 < 2 * M / L * r := by positivity
          linarith
      · have k : 1 ≤ 2 * r / L := by rw [le_div_iff₀ Lpos]; linarith [not_le.1 hrL]
        rw [e0]; nlinarith
    · rw [indicator_of_notMem (fun hh => hrR hh.2)]
      have hr2 : R < |r| := by rw [abs_of_pos hr]; exact not_le.1 hrR
      rw [hsupp z zb w hw.ge r hr2, hsupp z zb (-w) (by rw [norm_neg, hw]) r hr2]
      simp
  have hInt : Integrable ((Ioc 0 R).indicator (fun _ => 2 * M / L) : ℝ → ℝ) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (by simp)
  have fin : ∫ r in Ioi (0:ℝ), (Ioc 0 R).indicator (fun _ => 2 * M / L) r = 2 * M / L * R := by
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right (Ioc_subset_Ioi_self : Ioc (0:ℝ) R ⊆ Ioi 0)]
    simp [hR.le, mul_comm]
  have Cpos : 0 ≤ 2 * M / L * R := by positivity
  rw [← fin] at Cpos ⊢
  unfold W
  by_cases hI : IntegrableOn (fun r : ℝ => (f (z + r • w) - f (z + r • (-w))) / r) (Ioi 0)
  · exact setIntegral_mono_on hI hInt.integrableOn measurableSet_Ioi fun r hr => pt r hr
  · rw [integral_undef hI]; exact Cpos

theorem Prof.T2 (h : Prof D f M) {zs : V} (hzs : f zs = M) (huniq : ∀ z, M ≤ f z → z = zs)
    (hne : (interior D).Nonempty)
    (hsym : ∀ v, v ≠ 0 → ∀ z, (∀ z', J f v z' ≤ J f v z) →
      ∃ a : ℝ, ∀ r : ℝ, f (z + (a + r) • v) = f (z + (a - r) • v))
    {v : V} (hv : v ≠ 0) (z' : V) : J f v z' ≤ J f v zs := by
  have hM := h.Mpos
  have hzD : zs ∈ D := by
    by_contra hk
    rw [h.out _ hk] at hzs
    linarith
  by_cases hi : zs ∈ interior D
  · exact h.T2_int hzs huniq hsym hi hv z'
  exfalso
  obtain ⟨z0, hz0⟩ := hne
  have u0 : z0 - zs ≠ 0 := by
    intro h0
    apply hi
    rwa [← sub_eq_zero.1 h0]
  obtain ⟨C, ε₁, hε₁, hC⟩ := h.W_upper hzD hzs huniq hz0 hsym
  have ev1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, Real.log ε < Real.log (1/4) - (C + 3 * M) / (M / 2) :=
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot _)
  have ev2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (min ε₁ (1/4)) :=
    Ioo_mem_nhdsGT (by positivity)
  obtain ⟨ε, h1, h2⟩ := (ev1.and ev2).exists
  have b1 : ε ≤ ε₁ := h2.2.le.trans (min_le_left _ _)
  have b2 : ε < 1/4 := h2.2.trans_le (min_le_right _ _)
  have hzε : zs + ε • (z0 - zs) ∈ interior D := by
    have := h.conv.combo_interior_closure_mem_interior hz0 (subset_closure hzD)
      (a := ε) (b := 1 - ε) h2.1 (by linarith) (by ring)
    convert this using 1
    module
  obtain ⟨w, hw1, hw⟩ := h.exists_Wmax hzε u0
  have w0 : w ≠ 0 := by rintro rfl; simp at hw1
  have U := hC ε h2.1 b1 w hw1 (h.max_of_W hzD hzs hzε w0 hw)
  have Lo := h.W_lower hzD hzs hi hz0 h2.1 b2 hzε
  have X := hw _ u0
  rw [Real.log_div (by norm_num) h2.1.ne'] at Lo
  have Y : C + 3 * M < M / 2 * (Real.log (1/4) - Real.log ε) := by
    have : (C + 3 * M) / (M / 2) < Real.log (1/4) - Real.log ε := by linarith
    rw [div_lt_iff₀ (by positivity)] at this
    linarith
  have : 3 * M * ε ≤ 3 * M := by nlinarith
  linarith

end OMA472913

end Part6

section Part7
open MeasureTheory Set Metric Filter Topology
open scoped Pointwise ENNReal

namespace OMA472913

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable abbrev Vx (x : E) : Submodule ℝ E := (Submodule.span ℝ {x})ᗮ

theorem mem_Vx {x y : E} : y ∈ Vx x ↔ inner ℝ x y = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

theorem inner_div_self {x : E} (hx : x ≠ 0) (a : ℝ) : a / ‖x‖ ^ 2 * inner ℝ x x = a := by
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [real_inner_self_eq_norm_sq]; field_simp

noncomputable def pr (x : E) (y : E) : Vx x :=
  ⟨y - (inner ℝ x y / ‖x‖ ^ 2) • x, by
    rw [mem_Vx, inner_sub_right, inner_smul_right]
    by_cases hx : x = 0
    · simp [hx]
    · rw [inner_div_self hx, sub_self]⟩

theorem pr_cont (x : E) : Continuous (pr x) := by
  unfold pr
  refine Continuous.subtype_mk ?_ _
  fun_prop

theorem pr_add {x : E} (hx : x ≠ 0) (z : Vx x) (s : ℝ) : pr x ((z : E) + s • x) = z := by
  apply Subtype.ext
  have h1 : inner ℝ x (z : E) = 0 := mem_Vx.1 z.2
  show (z : E) + s • x - (inner ℝ x ((z : E) + s • x) / ‖x‖ ^ 2) • x = z
  rw [inner_add_right, h1, zero_add, inner_smul_right, mul_div_right_comm, inner_div_self hx]
  abel

theorem pr_decomp (x y : E) : ((pr x y : Vx x) : E) + (inner ℝ x y / ‖x‖ ^ 2) • x = y := by
  show y - _ + _ = y
  abel

def fib (K : Set E) (x : E) (z : Vx x) : Set ℝ := {s | (z : E) + s • x ∈ K}

noncomputable def fK (K : Set E) (x : E) (z : Vx x) : ℝ := (volume (fib K x z)).toReal

def DK (K : Set E) (x : E) : Set (Vx x) := {z | (fib K x z).Nonempty}

variable {K : Set E} {x : E}

theorem fib_compact (hc : IsCompact K) (hx : x ≠ 0) (z : Vx x) : IsCompact (fib K x z) := by
  have nx := norm_pos_iff.2 hx
  refine Metric.isCompact_of_isClosed_isBounded (hc.isClosed.preimage (by fun_prop)) ?_
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  refine (isBounded_iff_forall_norm_le).2 ⟨(R + ‖(z : E)‖) / ‖x‖, fun s hs => ?_⟩
  have h1 := hR _ hs
  rw [le_div_iff₀ nx, ← norm_smul]
  have := norm_sub_le ((z : E) + s • x) z
  rw [add_sub_cancel_left] at this
  linarith

theorem fib_convex (hK : Convex ℝ K) (z : Vx x) : Convex ℝ (fib K x z) := by
  intro a ha b hb p q hp hq hpq
  have := hK ha hb hp hq hpq
  show (z : E) + (p • a + q • b) • x ∈ K
  convert this using 1
  have e : (z : E) = (p + q) • (z : E) := by rw [hpq, one_smul]
  nth_rewrite 1 [e]
  simp only [smul_eq_mul]
  module

theorem fib_fin (hc : IsCompact K) (hx : x ≠ 0) (z : Vx x) : volume (fib K x z) ≠ ⊤ :=
  (fib_compact hc hx z).measure_lt_top.ne

theorem fib_Icc (hK : Convex ℝ K) (hc : IsCompact K) (hx : x ≠ 0) {z : Vx x} (hz : z ∈ DK K x) :
    ∃ s1 s2, s1 ≤ s2 ∧ fib K x z = Icc s1 s2 := by
  have h1 := eq_Icc_of_connected_compact ⟨hz, (fib_convex hK z).isPreconnected⟩ (fib_compact hc hx z)
  refine ⟨_, _, ?_, h1⟩
  obtain ⟨s, hs⟩ := hz
  rw [h1] at hs
  exact hs.1.trans hs.2

theorem fK_ge (hK : Convex ℝ K) (hc : IsCompact K) (hx : x ≠ 0) {z : Vx x} {s a : ℝ} (ha : 0 ≤ a)
    (h1 : s ∈ fib K x z) (h2 : s + a ∈ fib K x z) : a ≤ fK K x z := by
  have hsub : Icc s (s + a) ⊆ fib K x z := (fib_convex hK z).ordConnected.out h1 h2
  have := ENNReal.toReal_mono (fib_fin hc hx z) (measure_mono (μ := volume) hsub)
  rw [Real.volume_Icc, add_sub_cancel_left, ENNReal.toReal_ofReal ha] at this
  exact this

theorem fK_len (hK : Convex ℝ K) (hc : IsCompact K) (hx : x ≠ 0) {z : Vx x} (hz : z ∈ DK K x) :
    ∃ s, s ∈ fib K x z ∧ s + fK K x z ∈ fib K x z := by
  obtain ⟨s1, s2, h, e⟩ := fib_Icc hK hc hx hz
  have : fK K x z = s2 - s1 := by
    unfold fK
    rw [e, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  rw [this, e]
  exact ⟨s1, ⟨le_rfl, h⟩, ⟨by linarith, by linarith⟩⟩

theorem fK_out {z : Vx x} (hz : z ∉ DK K x) : fK K x z = 0 := by
  unfold fK
  rw [not_nonempty_iff_eq_empty.1 hz]; simp

theorem fK_level (hK : Convex ℝ K) (hc : IsCompact K) (hx : x ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    {z | z ∈ DK K x ∧ a ≤ fK K x z} = pr x '' (K ∩ {y | y + a • x ∈ K}) := by
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨s, hs, hs'⟩ := fK_len hK hc hx h1
    have h3 : s + a ∈ fib K x z :=
      (fib_convex hK z).ordConnected.out hs hs' ⟨by linarith, by linarith⟩
    refine ⟨(z : E) + s • x, ⟨hs, ?_⟩, pr_add hx z s⟩
    have h4 : (z : E) + (s + a) • x ∈ K := h3
    show (z : E) + s • x + a • x ∈ K
    rwa [add_assoc, ← add_smul]
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    have e := pr_decomp x y
    have m1 : inner ℝ x y / ‖x‖ ^ 2 ∈ fib K x (pr x y) := by
      show ((pr x y : Vx x) : E) + _ ∈ K
      rwa [e]
    refine ⟨⟨_, m1⟩, fK_ge hK hc hx ha m1 ?_⟩
    show ((pr x y : Vx x) : E) + _ ∈ K
    rw [add_smul, ← add_assoc, e]
    exact h2

theorem fK_level_compact (hK : Convex ℝ K) (hc : IsCompact K) (hx : x ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    IsCompact {z | z ∈ DK K x ∧ a ≤ fK K x z} := by
  rw [fK_level hK hc hx ha]
  exact (hc.inter_right (hc.isClosed.preimage (by fun_prop))).image (pr_cont x)

theorem fK_conc (hK : Convex ℝ K) (hc : IsCompact K) (hx : x ≠ 0) :
    ConcaveOn ℝ (DK K x) (fK K x) := by
  have key : ∀ z0 ∈ DK K x, ∀ z1 ∈ DK K x, ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 →
      ∃ s, s ∈ fib K x (p • z0 + q • z1) ∧
        s + (p * fK K x z0 + q * fK K x z1) ∈ fib K x (p • z0 + q • z1) := by
    intro z0 h0 z1 h1 p q hp hq hpq
    obtain ⟨s0, a0, b0⟩ := fK_len hK hc hx h0
    obtain ⟨s1, a1, b1⟩ := fK_len hK hc hx h1
    refine ⟨p * s0 + q * s1, ?_, ?_⟩
    · have := hK a0 a1 hp hq hpq
      show ((p • z0 + q • z1 : Vx x) : E) + _ ∈ K
      convert this using 1
      push_cast
      module
    · have := hK b0 b1 hp hq hpq
      show ((p • z0 + q • z1 : Vx x) : E) + _ ∈ K
      convert this using 1
      push_cast
      module
  refine ⟨fun z0 h0 z1 h1 p q hp hq hpq => ?_, fun z0 h0 z1 h1 p q hp hq hpq => ?_⟩
  · obtain ⟨s, hs, _⟩ := key z0 h0 z1 h1 p q hp hq hpq
    exact ⟨s, hs⟩
  · obtain ⟨s, hs, hs'⟩ := key z0 h0 z1 h1 p q hp hq hpq
    have n0 : 0 ≤ fK K x z0 := ENNReal.toReal_nonneg
    have n1 : 0 ≤ fK K x z1 := ENNReal.toReal_nonneg
    exact fK_ge hK hc hx (by positivity) hs hs'

theorem fK_prof (hK : Convex ℝ K) (hc : IsCompact K) (hx : x ≠ 0)
    (hch : ∀ y ∈ K, ∀ s : ℝ, y + s • x ∈ K → s ≤ 2) : Prof (DK K x) (fK K x) 2 where
  conv := (fK_conc hK hc hx).1
  comp := by
    have := fK_level_compact hK hc hx le_rfl
    have e : DK K x = {z | z ∈ DK K x ∧ 0 ≤ fK K x z} := by
      ext z
      exact ⟨fun h => ⟨h, ENNReal.toReal_nonneg⟩, fun h => h.1⟩
    rw [e]
    exact this
  conc := fK_conc hK hc hx
  nonneg z := ENNReal.toReal_nonneg
  out z hz := fK_out hz
  le z := by
    by_cases hz : z ∈ DK K x
    · obtain ⟨s, h1, h2⟩ := fK_len hK hc hx hz
      refine hch _ h1 _ ?_
      rw [add_assoc, ← add_smul]
      exact h2
    · rw [fK_out hz]; norm_num
  Mpos := by norm_num
  usc a ha := by
    have := (fK_level_compact hK hc hx ha.le).isClosed
    have e : {z | a ≤ fK K x z} = {z | z ∈ DK K x ∧ a ≤ fK K x z} := by
      ext z
      refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
      by_contra hz
      have h' : a ≤ fK K x z := h
      rw [fK_out hz] at h'
      linarith
    rw [e]
    exact this

theorem DK_int (hi : (interior K).Nonempty) : (interior (DK K x)).Nonempty := by
  obtain ⟨k, hk⟩ := hi
  refine ⟨pr x k, mem_interior_iff_mem_nhds.2 ?_⟩
  have c : ContinuousAt (fun z : Vx x => (z : E) + (inner ℝ x k / ‖x‖ ^ 2) • x) (pr x k) := by
    fun_prop
  have := c.preimage_mem_nhds (t := K) (by rw [pr_decomp]; exact mem_interior_iff_mem_nhds.1 hk)
  exact mem_of_superset this fun z hz => ⟨_, hz⟩

theorem fK_max (hK : Convex ℝ K) (hc : IsCompact K) (hx : x ≠ 0)
    (hch : ∀ y ∈ K, ∀ s : ℝ, y + s • x ∈ K → s ≤ 2) {p : E} (h1 : p + x ∈ K) (h2 : p - x ∈ K) :
    fK K x (pr x p) = 2 := by
  refine le_antisymm ((fK_prof hK hc hx hch).le _) ?_
  have e := pr_decomp x p
  refine fK_ge hK hc hx (by norm_num) (s := inner ℝ x p / ‖x‖ ^ 2 - 1) ?_ ?_
  · show ((pr x p : Vx x) : E) + _ ∈ K
    rw [sub_smul, one_smul, ← add_sub_assoc, e]; exact h2
  · show ((pr x p : Vx x) : E) + _ ∈ K
    have : inner ℝ x p / ‖x‖ ^ 2 - 1 + 2 = inner ℝ x p / ‖x‖ ^ 2 + 1 := by ring
    rw [this, add_smul, one_smul, ← add_assoc, e]; exact h1

theorem fK_uniq (hK : Convex ℝ K) (hc : IsCompact K) (hx : x ≠ 0) {p : E}
    (hu : ∀ q, q + x ∈ K → q - x ∈ K → q = p) (z : Vx x) (hz : 2 ≤ fK K x z) : z = pr x p := by
  have hD : z ∈ DK K x := by
    by_contra h
    rw [fK_out h] at hz; linarith
  have : z ∈ pr x '' (K ∩ {y | y + (2:ℝ) • x ∈ K}) := by
    rw [← fK_level hK hc hx (by norm_num)]; exact ⟨hD, hz⟩
  obtain ⟨y, ⟨h1, h2⟩, rfl⟩ := this
  have h2' : y + (2:ℝ) • x ∈ K := h2
  have := hu (y + x) (by rw [add_assoc, ← two_smul ℝ x]; exact h2') (by rwa [add_sub_cancel_right])
  rw [← this]
  have e := pr_decomp x y
  have q := pr_add hx (pr x y) (inner ℝ x y / ‖x‖ ^ 2 + 1)
  rw [add_smul, one_smul, ← add_assoc, e] at q
  exact q.symm

end OMA472913

end Part7

section Part8
open MeasureTheory Set Metric Filter Topology
open scoped Pointwise ENNReal

namespace OMA472913

open OMA.S_mo_472913

theorem no4 {a b c d : E3} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h1 : inner ℝ a b = 0) (h2 : inner ℝ a c = 0) (h3 : inner ℝ a d = 0) (h4 : inner ℝ b c = 0)
    (h5 : inner ℝ b d = 0) (h6 : inner ℝ c d = 0) : False := by
  have g1 : inner ℝ b a = 0 := by rw [real_inner_comm]; exact h1
  have g2 : inner ℝ c a = 0 := by rw [real_inner_comm]; exact h2
  have g3 : inner ℝ d a = 0 := by rw [real_inner_comm]; exact h3
  have g4 : inner ℝ c b = 0 := by rw [real_inner_comm]; exact h4
  have g5 : inner ℝ d b = 0 := by rw [real_inner_comm]; exact h5
  have g6 : inner ℝ d c = 0 := by rw [real_inner_comm]; exact h6
  have li : LinearIndependent ℝ ![a, b, c, d] := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero ?_ ?_
    · intro i; fin_cases i <;> simpa
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption
  have := li.fintype_card_le_finrank
  simp at this

theorem decomp3 {x v u y : E3} (hx : x ≠ 0) (hv : v ≠ 0) (hu : u ≠ 0) (h1 : inner ℝ x v = 0)
    (h2 : inner ℝ x u = 0) (h3 : inner ℝ v u = 0) (hy : inner ℝ y u = 0) :
    ∃ a b : ℝ, y = a • x + b • v := by
  refine ⟨inner ℝ x y / ‖x‖ ^ 2, inner ℝ v y / ‖v‖ ^ 2, ?_⟩
  by_contra hne
  have hd := sub_ne_zero.2 hne
  have h1' : inner ℝ v x = 0 := by rw [real_inner_comm]; exact h1
  refine no4 hx hv hu hd h1 h2 ?_ h3 ?_ ?_
  · rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, inner_div_self hx, h1]
    ring
  · rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, inner_div_self hv, h1']
    ring
  · rw [real_inner_comm, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, hy, h2, h3]
    simp

theorem exists_orth (a b : E3) : ∃ c : E3, c ≠ 0 ∧ inner ℝ a c = 0 ∧ inner ℝ b c = 0 := by
  classical
  set W := Submodule.span ℝ (({a, b} : Finset E3) : Set E3) with hW
  have h1 : Module.finrank ℝ W ≤ 2 := (finrank_span_finset_le_card _).trans Finset.card_le_two
  have h2 := W.finrank_add_finrank_orthogonal
  have h3 : Module.finrank ℝ E3 = 3 := by simp
  have h4 : Wᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot, h3] at h2
    omega
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h4
  refine ⟨c, hc0, ?_, ?_⟩
  · exact (Submodule.mem_orthogonal _ _).1 hc a (Submodule.subset_span (by simp))
  · exact (Submodule.mem_orthogonal _ _).1 hc b (Submodule.subset_span (by simp))

theorem haus {x v : E3} (hx : x ≠ 0) (hv : v ≠ 0) (hxv : inner ℝ x v = 0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ (z : E3) (A : Set (ℝ × ℝ)),
      μH[2] ((fun p : ℝ × ℝ => z + p.1 • x + p.2 • v) '' A) = c * volume A := by
  let L : ℝ × ℝ →ₗ[ℝ] E3 :=
    (LinearMap.toSpanSingleton ℝ E3 x).coprod (LinearMap.toSpanSingleton ℝ E3 v)
  have Lap : ∀ p : ℝ × ℝ, L p = p.1 • x + p.2 • v := fun p => by simp [L]
  have hvx : inner ℝ v x = 0 := by rw [real_inner_comm]; exact hxv
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    rw [Lap] at hp
    have e1 := congrArg (fun y => inner ℝ x y) hp
    have e2 := congrArg (fun y => inner ℝ v y) hp
    simp only [inner_add_right, inner_smul_right, hxv, hvx, inner_zero_right, mul_zero, add_zero,
      zero_add, mul_eq_zero, inner_self_eq_zero, hx, hv, or_false] at e1 e2
    exact Prod.ext e1 e2
  let e0 : (ℝ × ℝ) ≃ₗ[ℝ] LinearMap.range L := LinearEquiv.ofInjective L inj
  let e : (ℝ × ℝ) ≃L[ℝ] LinearMap.range L := e0.toContinuousLinearEquiv
  have fr : Module.finrank ℝ (LinearMap.range L) = 2 := by
    rw [← e0.finrank_eq]; simp
  have H : (μH[2] : Measure (LinearMap.range L)).IsAddHaarMeasure := by
    have := isAddHaarMeasure_hausdorffMeasure (E := LinearMap.range L)
    rw [fr] at this
    exact_mod_cast this
  have H2 : (Measure.map e.symm (μH[2] : Measure (LinearMap.range L))).IsAddHaarMeasure :=
    e.symm.isAddHaarMeasure_map _
  have H3 := Measure.isAddLeftInvariant_eq_smul (Measure.map e.symm (μH[2] : Measure (LinearMap.range L)))
    (volume : Measure (ℝ × ℝ))
  set k := Measure.addHaarScalarFactor (Measure.map e.symm (μH[2] : Measure (LinearMap.range L)))
    (volume : Measure (ℝ × ℝ)) with hk
  have kpos : 0 < k := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  refine ⟨k, by exact_mod_cast kpos.ne', ENNReal.coe_ne_top, fun z A => ?_⟩
  have im : (fun p : ℝ × ℝ => z + p.1 • x + p.2 • v) '' A =
      (fun y : LinearMap.range L => z + (y : E3)) '' (e '' A) := by
    rw [image_image]
    refine image_congr fun p _ => ?_
    have : ((e p : LinearMap.range L) : E3) = L p := rfl
    rw [this, Lap, add_assoc]
  have iso : Isometry (fun y : LinearMap.range L => z + (y : E3)) :=
    (isometry_add_left z).comp isometry_subtype_coe
  rw [im, iso.hausdorffMeasure_image (Or.inl (by norm_num))]
  have e4 : (Measure.map e.symm (μH[2] : Measure (LinearMap.range L))) A = μH[2] (e '' A) := by
    have := e.symm.toHomeomorph.toMeasurableEquiv.map_apply (μ := (μH[2] : Measure (LinearMap.range L))) A
    refine (this.trans ?_)
    congr 1
    exact (e.toEquiv.image_eq_preimage_symm A).symm
  rw [← e4, H3]
  rfl

variable {K : Set E3} {x : E3}

/-- point of the base plane with given height -/
noncomputable def ht {x u : E3} (h : inner ℝ x u = 0) (t : ℝ) : Vx x :=
  ⟨(t / ‖u‖ ^ 2) • u, by rw [mem_Vx, inner_smul_right, h, mul_zero]⟩

theorem ht_inner {x u : E3} (h : inner ℝ x u = 0) (hu : u ≠ 0) (t : ℝ) :
    inner ℝ ((ht h t : Vx x) : E3) u = t := by
  show inner ℝ ((t / ‖u‖ ^ 2) • u) u = t
  rw [real_inner_smul_left, inner_div_self hu]

theorem sec_meas (hK : Convex ℝ K) (hc : IsCompact K) (hx : x ≠ 0)
    (hch : ∀ y ∈ K, ∀ s : ℝ, y + s • x ∈ K → s ≤ 2) {u : E3} (hu : u ≠ 0) (hxu : inner ℝ x u = 0)
    {v : Vx x} (hv : v ≠ 0) (hvu : inner ℝ (v : E3) u = 0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ z : Vx x, μH[2] (planeSection K u (inner ℝ (z : E3) u)) =
      c * ENNReal.ofReal (J (fK K x) v z) := by
  have hv' : (v : E3) ≠ 0 := fun h => hv (Subtype.ext h)
  have hxv : inner ℝ x (v : E3) = 0 := mem_Vx.1 v.2
  obtain ⟨c, c0, ct, H⟩ := haus hx hv' hxv
  refine ⟨c, c0, ct, fun z => ?_⟩
  set A : Set (ℝ × ℝ) := {p | (z : E3) + p.1 • x + p.2 • (v : E3) ∈ K} with hA
  have im : planeSection K u (inner ℝ (z : E3) u) =
      (fun p : ℝ × ℝ => (z : E3) + p.1 • x + p.2 • (v : E3)) '' A := by
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      have h2' : inner ℝ y u = inner ℝ (z : E3) u := h2
      obtain ⟨a, b, hab⟩ := decomp3 (y := y - z) hx hv' hu hxv hxu hvu
        (by rw [inner_sub_left, h2', sub_self])
      have e : (z : E3) + a • x + b • (v : E3) = y := by
        rw [add_assoc, ← hab]; abel
      exact ⟨(a, b), by show (z : E3) + a • x + b • (v : E3) ∈ K; rwa [e], e⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨hp, ?_⟩
      show inner ℝ ((z : E3) + p.1 • x + p.2 • (v : E3)) u = _
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hxu, hvu]
      ring
  have mA : MeasurableSet A := (hc.isClosed.preimage (by fun_prop)).measurableSet
  rw [im, H]
  congr 1
  have P := fK_prof hK hc hx hch
  unfold J
  rw [ofReal_integral_eq_lintegral_ofReal (P.line_integrable z hv)
    (Eventually.of_forall fun r => P.nonneg _), Measure.volume_eq_prod, Measure.prod_apply_symm mA]
  refine lintegral_congr fun r => ?_
  unfold fK
  rw [ENNReal.ofReal_toReal (fib_fin hc hx _)]
  congr 1
  ext s
  show (z : E3) + s • x + r • (v : E3) ∈ K ↔ ((z + r • v : Vx x) : E3) + s • x ∈ K
  have : ((z + r • v : Vx x) : E3) + s • x = (z : E3) + s • x + r • (v : E3) := by
    push_cast; abel
  rw [this]

theorem plane_max_iff (hK : Convex ℝ K) (hc : IsCompact K) (hx : x ≠ 0)
    (hch : ∀ y ∈ K, ∀ s : ℝ, y + s • x ∈ K → s ≤ 2) {u : E3} (hu : u ≠ 0) (hxu : inner ℝ x u = 0)
    {v : Vx x} (hv : v ≠ 0) (hvu : inner ℝ (v : E3) u = 0) (z : Vx x) :
    (∀ s : ℝ, μH[2] (planeSection K u s) ≤ μH[2] (planeSection K u (inner ℝ (z : E3) u))) ↔
      ∀ z', J (fK K x) v z' ≤ J (fK K x) v z := by
  obtain ⟨c, c0, ct, H⟩ := sec_meas hK hc hx hch hu hxu hv hvu
  have Jn : ∀ z, 0 ≤ J (fK K x) v z := fun z => integral_nonneg fun r => ENNReal.toReal_nonneg
  constructor
  · intro h z'
    have := h (inner ℝ (z' : E3) u)
    rw [H, H, ENNReal.mul_le_mul_iff_right c0 ct] at this
    exact (ENNReal.ofReal_le_ofReal_iff (Jn _)).1 this
  · intro h s
    rw [← ht_inner hxu hu s, H, H]
    gcongr
    exact h _

theorem fK_sym (hK : Convex ℝ K) (hc : IsCompact K) (hx : x ≠ 0) (hne : K.Nonempty)
    (hch : ∀ y ∈ K, ∀ s : ℝ, y + s • x ∈ K → s ≤ 2)
    (hyp : ∀ u : E3, u ≠ 0 → ∀ t : ℝ, (∀ s : ℝ, μH[2] (planeSection K u s) ≤ μH[2] (planeSection K u t)) →
      IsCentrallySymmetric (planeSection K u t)) (v : Vx x) (hv : v ≠ 0) (z : Vx x)
    (hz : ∀ z', J (fK K x) v z' ≤ J (fK K x) v z) :
    ∃ a : ℝ, ∀ r : ℝ, fK K x (z + (a + r) • v) = fK K x (z + (a - r) • v) := by
  have hv' : (v : E3) ≠ 0 := fun h => hv (Subtype.ext h)
  have hxv : inner ℝ x (v : E3) = 0 := mem_Vx.1 v.2
  obtain ⟨u, hu, hxu, hvu⟩ := exists_orth x v
  obtain ⟨c, hcs⟩ := hyp u hu _ ((plane_max_iff hK hc hx hch hu hxu hv hvu z).2 hz)
  by_cases hS : (planeSection K u (inner ℝ (z : E3) u)).Nonempty
  · obtain ⟨y, hy⟩ := hS
    have h1 : inner ℝ y u = inner ℝ (z : E3) u := hy.2
    have h2 : inner ℝ ((2:ℝ) • c - y) u = inner ℝ (z : E3) u := (hcs y hy).2
    rw [inner_sub_left, real_inner_smul_left] at h2
    obtain ⟨b, a, hab⟩ := decomp3 (y := c - z) hx hv' hu hxv hxu hvu
        (by rw [inner_sub_left]; linarith)
    have ec : c = z + b • x + a • (v : E3) := by rw [add_assoc, ← hab]; abel
    have step : ∀ r s : ℝ, s ∈ fib K x (z + (a + r) • v) → 2 * b - s ∈ fib K x (z + (a - r) • v) := by
      intro r s hs
      have hs' : ((z + (a + r) • v : Vx x) : E3) + s • x ∈ K := hs
      have m : ((z + (a + r) • v : Vx x) : E3) + s • x ∈ planeSection K u (inner ℝ (z : E3) u) := by
        refine ⟨hs', ?_⟩
        show inner ℝ (((z + (a + r) • v : Vx x) : E3) + s • x) u = _
        push_cast
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hxu, hvu]
        ring
      have := (hcs _ m).1
      show ((z + (a - r) • v : Vx x) : E3) + (2 * b - s) • x ∈ K
      convert this using 1
      rw [ec]
      push_cast
      module
    refine ⟨a, fun r => ?_⟩
    have e : fib K x (z + (a + r) • v) = (fun s => 2 * b - s) ⁻¹' (fib K x (z + (a - r) • v)) := by
      ext s
      refine ⟨step r s, fun hs => ?_⟩
      have h3 : 2 * b - s ∈ fib K x (z + (a + -r) • v) := by rw [← sub_eq_add_neg]; exact hs
      have := step (-r) _ h3
      rwa [sub_sub_cancel, sub_neg_eq_add] at this
    unfold fK
    rw [e, (Measure.measurePreserving_sub_left volume (2 * b)).measure_preimage
      (fib_compact hc hx _).measurableSet.nullMeasurableSet]
  · refine ⟨0, fun r => ?_⟩
    have : ∀ r : ℝ, fK K x (z + r • v) = 0 := by
      intro r
      apply fK_out
      rintro ⟨s, hs⟩
      refine hS ⟨_, hs, ?_⟩
      show inner ℝ (((z + r • v : Vx x) : E3) + s • x) u = _
      push_cast
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hxu, hvu]
      ring
    rw [this, this]

theorem center_eq (hK : Convex ℝ K) (hc : IsCompact K) (hi : (interior K).Nonempty) (hx : x ≠ 0)
    (hch : ∀ y ∈ K, ∀ s : ℝ, y + s • x ∈ K → s ≤ 2)
    (hyp : ∀ u : E3, u ≠ 0 → ∀ t : ℝ, (∀ s : ℝ, μH[2] (planeSection K u s) ≤ μH[2] (planeSection K u t)) →
      IsCentrallySymmetric (planeSection K u t)) {p : E3} (h1 : p + x ∈ K) (h2 : p - x ∈ K)
    (hun : ∀ q, q + x ∈ K → q - x ∈ K → q = p) {u : E3} (hu : u ≠ 0) (hxu : inner ℝ x u = 0) :
    (∀ s : ℝ, μH[2] (planeSection K u s) ≤ μH[2] (planeSection K u (inner ℝ p u))) ∧
    ∀ t : ℝ, (∀ s : ℝ, μH[2] (planeSection K u s) ≤ μH[2] (planeSection K u t)) →
      ∀ c : E3, (∀ y ∈ planeSection K u t, (2 : ℝ) • c - y ∈ planeSection K u t) → c = p := by
  obtain ⟨v', hv', hxv, huv⟩ := exists_orth x u
  let v : Vx x := ⟨v', mem_Vx.2 hxv⟩
  have hv : v ≠ 0 := fun h => hv' (congrArg Subtype.val h)
  have hvu : inner ℝ (v : E3) u = 0 := by rw [real_inner_comm]; exact huv
  have P := fK_prof hK hc hx hch
  have mx := fK_max hK hc hx hch h1 h2
  have uq := fK_uniq hK hc hx hun
  have T : ∀ z', J (fK K x) v z' ≤ J (fK K x) v (pr x p) := fun z' =>
    P.T2 mx uq (DK_int hi) (fK_sym hK hc hx (hi.mono interior_subset) hch hyp) hv z'
  have ip : inner ℝ ((pr x p : Vx x) : E3) u = inner ℝ p u := by
    conv_rhs => rw [← pr_decomp x p]
    rw [inner_add_left, real_inner_smul_left, hxu, mul_zero, add_zero]
  constructor
  · have := (plane_max_iff hK hc hx hch hu hxu hv hvu (pr x p)).2 T
    rwa [ip] at this
  · intro t ht0 c hcs
    have ht' := ht0
    rw [← ht_inner hxu hu t] at ht'
    have T' := (plane_max_iff hK hc hx hch hu hxu hv hvu _).1 ht'
    set z := ht hxu t with hz
    have eqJ : J (fK K x) v z = J (fK K x) v (pr x p) := le_antisymm (T z) (T' _)
    have hzD : pr x p ∈ DK K x := by
      by_contra h
      rw [fK_out h] at mx
      norm_num at mx
    have Jp : 0 < J (fK K x) v (pr x p) := by
      obtain ⟨z0, hz0⟩ := DK_int (x := x) hi
      exact (P.J_pos hzD mx hz0 hv).trans_le (T z0)
    obtain ⟨m1, pm1, _, a1, s1⟩ := P.sup_line (z := z) (v := v) (by rw [eqJ]; exact Jp)
    have e2 : (2:ℝ) = m1 := P.bm_eq hv Jp T eqJ (by norm_num) pm1 (fun r => P.le _) a1
      (fun t ht => ⟨0, by rw [zero_smul, add_zero, mx]; linarith⟩) s1
    rw [← e2] at s1
    obtain ⟨r, hr⟩ := P.line_closed mx uq s1
    have tp : inner ℝ p u = t := by
      rw [← ip, ← hr]
      push_cast
      rw [inner_add_left, real_inner_smul_left, hvu, mul_zero, add_zero, hz, ht_inner hxu hu]
    have k1 := (hcs (p + x) ⟨h1, by show inner ℝ (p + x) u = t; rw [inner_add_left, hxu, tp, add_zero]⟩).1
    have k2 := (hcs (p - x) ⟨h2, by show inner ℝ (p - x) u = t; rw [inner_sub_left, hxu, tp, sub_zero]⟩).1
    have k3 := hun ((2:ℝ) • c - p) (by convert k2 using 1; abel) (by convert k1 using 1; abel)
    have k4 : (2:ℝ) • c = (2:ℝ) • p := by
      rw [sub_eq_iff_eq_add] at k3
      rw [k3, two_smul]
    exact smul_right_injective E3 (two_ne_zero : (2:ℝ) ≠ 0) k4

theorem final (K : Set E3) (hK : Convex ℝ K) (hc : IsCompact K) (hi : (interior K).Nonempty)
    (hyp : ∀ u : E3, u ≠ 0 → ∀ t : ℝ, (∀ s : ℝ, μH[2] (planeSection K u s) ≤ μH[2] (planeSection K u t)) →
      IsCentrallySymmetric (planeSection K u t)) : IsCentrallySymmetric K := by
  set S : Set E3 := (fun q : E3 × E3 => (1/2 : ℝ) • (q.1 - q.2)) '' (K ×ˢ K) with hS
  have mem : ∀ a ∈ K, ∀ b ∈ K, (1/2 : ℝ) • (a - b) ∈ S := fun a ha b hb => ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  have Sc : IsCompact S := (hc.prod hc).image (by fun_prop)
  have Sv : Convex ℝ S := by
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ _ ⟨⟨a', b'⟩, ⟨ha', hb'⟩, rfl⟩ p q hp hq hpq
    refine ⟨(p • a + q • a', p • b + q • b'), ⟨hK ha ha' hp hq hpq, hK hb hb' hp hq hpq⟩, ?_⟩
    simp only
    module
  obtain ⟨k0, hk0⟩ := hi
  have k0K := interior_subset hk0
  have S0 : (0 : E3) ∈ S := by
    have := mem k0 k0K k0 k0K
    rwa [sub_self, smul_zero] at this
  -- a nonzero element
  obtain ⟨w, hw, hwS⟩ : ∃ w : E3, w ≠ 0 ∧ w ∈ S ∧ -w ∈ S := by
    obtain ⟨d, hd, -, -⟩ := exists_orth 0 0
    have cc : ContinuousAt (fun e : ℝ => k0 + e • d) 0 := by fun_prop
    have ev : ∀ᶠ e : ℝ in 𝓝 0, k0 + e • d ∈ K := cc.eventually (by
      simp only [zero_smul, add_zero]; exact mem_interior_iff_mem_nhds.1 hk0)
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 ev
    have h1 := hb (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
    have m1 := mem _ h1 _ k0K
    have m2 := mem _ k0K _ h1
    refine ⟨_, ?_, m1, by convert m2 using 1; module⟩
    rw [add_sub_cancel_left]
    have : δ / 2 ≠ 0 := (half_pos hδ).ne'
    simp [hd, this]
  -- extreme points
  have ext : ∀ x ∈ S.extremePoints ℝ, x ≠ 0 ∧ (∀ y ∈ K, ∀ s : ℝ, y + s • x ∈ K → s ≤ 2) ∧
      ∃ p, p + x ∈ K ∧ p - x ∈ K ∧ ∀ q, q + x ∈ K → q - x ∈ K → q = p := by
    intro x hxE
    have E1 : ∀ a ∈ S, ∀ b ∈ S, x ∈ openSegment ℝ a b → a = x := fun a ha b hb h => hxE.2 ha hb h
    have x0 : x ≠ 0 := by
      rintro rfl
      exact hw (E1 w hwS.1 (-w) hwS.2 ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by module⟩)
    refine ⟨x0, ?_, ?_⟩
    · intro y hy s hs
      by_contra hcon
      push Not at hcon
      have m := mem _ hs _ hy
      rw [add_sub_cancel_left] at m
      have s0 : s ≠ 0 := by linarith
      have := E1 0 S0 _ m ⟨1 - 2 / s, 2 / s, by
        rw [sub_pos, div_lt_one (by linarith)]; exact hcon, by
        have : 0 < s := by linarith
        positivity, by ring, by
        rw [smul_zero, zero_add, smul_smul, smul_smul]
        have : 2 / s * (1 / 2 * s) = 1 := by field_simp
        rw [← mul_assoc] at this
        rw [this, one_smul]⟩
      exact x0 this.symm
    · obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := hxE.1
      simp only at hab ha hb
      have ea : (1/2 : ℝ) • (a + b) + x = a := by rw [← hab]; module
      have eb : (1/2 : ℝ) • (a + b) - x = b := by rw [← hab]; module
      refine ⟨(1/2 : ℝ) • (a + b), by rw [ea]; exact ha, by rw [eb]; exact hb, fun q h1 h2 => ?_⟩
      set p := (1/2 : ℝ) • (a + b) with hp
      have pa : p + x ∈ K := by rw [ea]; exact ha
      have pb : p - x ∈ K := by rw [eb]; exact hb
      have := E1 _ (mem _ h1 _ pb) _ (mem _ pa _ h2)
        ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by module⟩
      have h3 : (1/2 : ℝ) • (q - p) = 0 := by
        have e : (1/2 : ℝ) • (q + x - (p - x)) = x + (1/2 : ℝ) • (q - p) := by module
        rw [e] at this
        simpa using this
      rcases smul_eq_zero.1 h3 with h | h
      · norm_num at h
      · exact sub_eq_zero.1 h
  obtain ⟨x1, hx1⟩ := Sc.extremePoints_nonempty ⟨0, S0⟩
  obtain ⟨n1, c1, p, p1, p2, pu⟩ := ext x1 hx1
  have all : ∀ x ∈ S.extremePoints ℝ, p + x ∈ K := by
    intro x hxE
    obtain ⟨n2, c2, q, q1, q2, qu⟩ := ext x hxE
    obtain ⟨u, hu, hu1, hu2⟩ := exists_orth x1 x
    obtain ⟨A, B⟩ := center_eq hK hc ⟨k0, hk0⟩ n1 c1 hyp p1 p2 pu hu hu1
    obtain ⟨_, B'⟩ := center_eq hK hc ⟨k0, hk0⟩ n2 c2 hyp q1 q2 qu hu hu2
    obtain ⟨c, hcs⟩ := hyp u hu _ A
    have e1 := B _ A c hcs
    have e2 := B' _ A c hcs
    rw [← e1, e2]; exact q1
  have sub : ∀ y ∈ S, p + y ∈ K := by
    have h1 := closure_convexHull_extremePoints Sc Sv
    have cl : IsClosed {y : E3 | p + y ∈ K} := hc.isClosed.preimage (by fun_prop)
    have cv : Convex ℝ {y : E3 | p + y ∈ K} := by
      intro a ha b hb s t hs ht hst
      have := hK ha hb hs ht hst
      show p + (s • a + t • b) ∈ K
      convert this using 1
      have e : p = (s + t) • p := by rw [hst, one_smul]
      nth_rewrite 1 [e]
      module
    intro y hy
    rw [← h1] at hy
    exact closure_minimal (convexHull_min all cv) cl hy
  refine ⟨p, fun k hk => ?_⟩
  have it : ∀ j : ℕ, ((2:ℝ) • p - k) + (1/2 : ℝ) ^ j • (k - ((2:ℝ) • p - k)) ∈ K := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero, one_smul, add_sub_cancel]; exact hk
    | succ j ih =>
      have := sub _ (mem _ ih _ hk)
      convert this using 1
      rw [pow_succ]
      module
  have lim : Tendsto (fun j : ℕ => ((2:ℝ) • p - k) + (1/2 : ℝ) ^ j • (k - ((2:ℝ) • p - k))) atTop
      (𝓝 (((2:ℝ) • p - k) + (0:ℝ) • (k - ((2:ℝ) • p - k)))) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).smul_const _)
  rw [zero_smul, add_zero] at lim
  exact hc.isClosed.mem_of_tendsto lim (Eventually.of_forall it)

end OMA472913

end Part8

theorem OMA.solution : type_of% @OMA.S_mo_472913.main := by
  intro K hK hc hi hyp
  exact OMA472913.final K hK hc hi hyp
