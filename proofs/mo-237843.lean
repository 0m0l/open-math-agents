import OMAStatements.S_mo_237843

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace OMA.Clock
variable {Ω : Type*}

noncomputable def grid (d : ℕ → ℝ≥0) (a b : ℝ≥0) (C : ℝ≥0 → Ω → ℝ) : ℕ → Ω → ℝ≥0 := by
  classical
  exact fun n => Nat.rec (fun _ => b) (fun i u ω =>
    min (u ω) (if a ≤ d i ∧ d i ≤ b ∧ C a ω < C (d i) ω then d i else b)) n

lemma grid_step (d : ℕ → ℝ≥0) (a b : ℝ≥0) (C : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    grid d a b C (n+1) ω = min (grid d a b C n ω)
      (if a ≤ d n ∧ d n ≤ b ∧ C a ω < C (d n) ω then d n else b) := rfl

lemma grid_spec (d : ℕ → ℝ≥0) (a b : ℝ≥0) (C : ℝ≥0 → Ω → ℝ) (hab : a ≤ b) (n : ℕ) (ω : Ω) :
    a ≤ grid d a b C n ω ∧ grid d a b C n ω ≤ b ∧
    (grid d a b C n ω = b ∨ C a ω < C (grid d a b C n ω) ω) ∧
    grid d a b C n ω ∈ insert b ((Finset.range n).image d) := by
  classical
  induction n with
  | zero => simp [grid, hab]
  | succ n ih =>
    have hp : grid d a b C n ω ∈ insert b ((Finset.range (n+1)).image d) := by
      rcases Finset.mem_insert.mp ih.2.2.2 with hh | hh
      · exact Finset.mem_insert.mpr (Or.inl hh)
      · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hh
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr
          ((Finset.mem_range.mp hi).trans (Nat.lt_succ_self n)), he⟩)
    by_cases h : a ≤ d n ∧ d n ≤ b ∧ C a ω < C (d n) ω
    · have hn : d n ∈ insert b ((Finset.range (n+1)).image d) := by
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self _)))
      rw [grid_step, if_pos h]
      rcases min_choice (grid d a b C n ω) (d n) with he | he
      · rw [he]; exact ⟨ih.1, ih.2.1, ih.2.2.1, hp⟩
      · rw [he]; exact ⟨h.1, h.2.1, Or.inr h.2.2, hn⟩
    · rw [grid_step, if_neg h, min_eq_left ih.2.1]
      exact ⟨ih.1, ih.2.1, ih.2.2.1, hp⟩

lemma grid_st (d : ℕ → ℝ≥0) (a b : ℝ≥0) {C : ℝ≥0 → Ω → ℝ}
    {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} (hC : StronglyAdapted 𝓕 C) (n : ℕ) :
    IsStoppingTime 𝓕 (fun ω => (grid d a b C n ω : WithTop ℝ≥0)) := by
  classical
  induction n with
  | zero => exact isStoppingTime_const 𝓕 b
  | succ n ih =>
    by_cases h : a ≤ d n ∧ d n ≤ b
    · let E : Set Ω := {ω | C a ω < C (d n) ω}
      have he : MeasurableSet[𝓕 (d n)] E :=
        measurableSet_lt ((hC a).measurable.mono (𝓕.mono h.1) le_rfl) (hC (d n)).measurable
      have hs := isStoppingTime_piecewise_const (𝒢 := 𝓕) (s := E) h.2 he
      convert ih.min hs using 1
      funext ω
      by_cases hh : C a ω < C (d n) ω <;> simp [grid_step, E, Set.piecewise, h.1, h.2, hh]
    · convert ih.min (isStoppingTime_const 𝓕 b) using 1
      funext ω
      have hh : ¬ (a ≤ d n ∧ d n ≤ b ∧ C a ω < C (d n) ω) := fun H => h ⟨H.1, H.2.1⟩
      simp [grid_step, hh]

lemma grid_succ_le (d : ℕ → ℝ≥0) (a b : ℝ≥0) (C : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    grid d a b C (n+1) ω ≤ grid d a b C n ω := by
  rw [grid_step]
  exact min_le_left _ _

lemma grid_le_hit (d : ℕ → ℝ≥0) (a b : ℝ≥0) (C : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω)
    (h : a ≤ d n ∧ d n ≤ b ∧ C a ω < C (d n) ω) : grid d a b C (n+1) ω ≤ d n := by
  rw [grid_step, if_pos h]
  exact min_le_right _ _

noncomputable def endpoint (c : ℝ≥0 → ℝ) (a b : ℝ≥0) : ℝ≥0 := sSup {s | s ≤ b ∧ c s = c a}

lemma endpoint_spec {c : ℝ≥0 → ℝ} (hc : Continuous c) {a b : ℝ≥0} (hab : a ≤ b) :
    IsGreatest {s | s ≤ b ∧ c s = c a} (endpoint c a b) :=
  (isClosed_Iic.inter (isClosed_eq hc continuous_const)).isGreatest_csSup ⟨a, hab, rfl⟩
    ⟨b, fun _ hs => hs.1⟩

lemma grid_limit {d : ℕ → ℝ≥0} (hd : Dense (range d)) {a b : ℝ≥0} (hab : a ≤ b)
    (C : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous (fun s => C s ω)) (hm : Monotone (fun s => C s ω)) :
    Tendsto (fun n => grid d a b C n ω) atTop (𝓝[Ici (endpoint (fun s => C s ω) a b)] (endpoint (fun s => C s ω) a b)) := by
  let r := endpoint (fun s => C s ω) a b
  have hr := endpoint_spec hc hab
  have hra : a ≤ r := hr.2 ⟨hab, rfl⟩
  have hb (n : ℕ) := grid_spec d a b C hab n ω
  have hle (n : ℕ) : r ≤ grid d a b C n ω := by
    rcases (hb n).2.2.1 with h | h
    · rw [h]; exact hr.1.1
    · exact le_of_not_gt (fun hn => h.not_ge ((hm hn.le).trans_eq hr.1.2))
  apply tendsto_nhdsWithin_iff.2
  refine ⟨tendsto_order.2 ⟨fun x hx => Eventually.of_forall (fun n => hx.trans_le (hle n)), ?_⟩,
    Eventually.of_forall hle⟩
  intro x hx
  by_cases hh : b < x
  · exact Eventually.of_forall (fun n => (hb n).2.1.trans_lt hh)
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hd.exists_between hx
  have hi' : C a ω < C (d i) ω := by
    apply lt_of_le_of_ne ((hm hi.1.le).trans_eq' hr.1.2)
    intro he
    exact hi.1.not_ge (hr.2 ⟨hi.2.le.trans (le_of_not_gt hh), he.symm⟩)
  have hanti : Antitone (fun n => grid d a b C n ω) :=
    antitone_nat_of_succ_le (fun n => grid_succ_le d a b C n ω)
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  exact ((hanti hn).trans (grid_le_hit d a b C i ω ⟨hra.trans hi.1.le, hi.2.le.trans (le_of_not_gt hh), hi'⟩)).trans_lt hi.2

lemma extend {d : ℕ → ℝ≥0} (hd : Dense (range d)) {c f : ℝ≥0 → ℝ}
    (hc : Continuous c) (hm : Monotone c)
    (hf : ∀ t, ContinuousWithinAt f (Ici t) t) {b : ℝ≥0}
    (h : ∀ n, d n ≤ b → f (d n) = f (endpoint c (d n) b)) (t : ℝ≥0) (ht : t ≤ b) :
    f t = f (endpoint c t b) := by
  let r := endpoint c t b
  have hs := endpoint_spec hc ht
  have htr : t ≤ r := hs.2 (show t ≤ b ∧ c t = c t from ⟨ht, rfl⟩)
  rcases htr.eq_or_lt with he | hlt
  · exact congrArg f he
  have hR : ∀ s ∈ Ioo t r, c s = c t := fun s hs' =>
    le_antisymm ((hm hs'.2.le).trans_eq hs.1.2) (hm hs'.1.le)
  let E := range d ∩ Ioo t r
  have hE : t ∈ closure E := by
    apply mem_closure_iff.2
    intro U hU htU
    have hu : U ∩ Ioo t r ∈ 𝓝[>] t :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds htU)) (Ioo_mem_nhdsGT hlt)
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hu
    obtain ⟨y, hy⟩ := hd.inter_open_nonempty _ (hU.inter isOpen_Ioo) ⟨x, hx⟩
    exact ⟨y, hy.1.1, hy.2, hy.1.2⟩
  have : (𝓝[E] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hE
  have htend := (hf t).mono (show E ⊆ Ici t from fun _ hs => hs.2.1.le)
  have hconst : f =ᶠ[𝓝[E] t] fun _ => f r := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rcases hx.1 with ⟨n, rfl⟩
    have he' : endpoint c (d n) b = r := by
      unfold r endpoint
      rw [hR _ hx.2]
    exact (h n (hx.2.2.le.trans hs.1.1)).trans (congrArg f he')
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hconst.symm)

lemma hit (C : ℝ≥0 → Ω → ℝ) {ω : Ω} (hc : Continuous (fun s => C s ω))
    (hm : Monotone (fun s => C s ω)) {t b : ℝ≥0} (ht : t ≤ b) (hb : C t ω < C b ω) :
    hittingAfter C (Ioi (C t ω)) 0 ω = (endpoint (fun s => C s ω) t b : WithTop ℝ≥0) := by
  let r := endpoint (fun s => C s ω) t b
  have hs := endpoint_spec hc ht
  have hrb : r < b := lt_of_le_of_ne hs.1.1 (fun h => (ne_of_gt hb) (h ▸ hs.1.2))
  have hex : ∃ j : ℝ≥0, 0 ≤ j ∧ C j ω ∈ Ioi (C t ω) := ⟨b, zero_le, hb⟩
  rw [hittingAfter_def]
  dsimp only
  rw [if_pos hex, WithTop.coe_eq_coe]
  apply le_antisymm
  · apply le_of_not_gt
    intro hlt
    obtain ⟨x, hrx, hxb⟩ := exists_between (lt_min hrb hlt)
    have hx : C t ω < C x ω := by
      apply lt_of_le_of_ne ((hm hrx.le).trans_eq' hs.1.2)
      intro he
      exact hrx.not_ge (hs.2 ⟨(lt_min_iff.mp hxb).1.le, he.symm⟩)
    exact (lt_min_iff.mp hxb).2.not_ge (csInf_le (OrderBot.bddBelow _) ⟨zero_le, hx⟩)
  · have hn : ({x : ℝ≥0 | 0 ≤ x ∧ C x ω ∈ Ioi (C t ω)} : Set ℝ≥0).Nonempty := hex
    refine le_csInf hn ?_
    intro x hx
    exact le_of_not_gt (fun h => (show C t ω < C x ω from hx.2).not_ge ((hm h.le).trans_eq hs.1.2))

lemma untop_coe (t : ℝ≥0) : (t : WithTop ℝ≥0).untopA = t := rfl

variable [m : MeasurableSpace Ω] {μ : Measure Ω}
variable {𝓕 : Filtration ℝ≥0 m} {M C : ℝ≥0 → Ω → ℝ}

lemma stopped_coe (U : ℝ≥0 → Ω → ℝ) (τ : Ω → ℝ≥0) :
    stoppedValue U (fun ω => (τ ω : WithTop ℝ≥0)) = fun ω => U (τ ω) ω := by
  funext ω
  simp only [stoppedValue, untop_coe]

lemma stop_integrable {a : Ω → ℝ≥0} {s : Finset ℝ≥0}
    (hs : IsStoppingTime 𝓕 (fun ω => (a ω : WithTop ℝ≥0))) (hm : ∀ ω, a ω ∈ s)
    {U : ℝ≥0 → Ω → ℝ} (hi : ∀ t, Integrable (U t) μ) :
    Integrable (fun ω => U (a ω) ω) μ := by
  rw [← stopped_coe U a]
  exact integrable_stoppedValue_of_mem_finset hs hi (fun ω => ⟨a ω, hm ω, rfl⟩)

lemma moment [IsFiniteMeasure μ] {k : ℝ} (hM : Martingale M 𝓕 μ)
    (h₂ : ∀ t, Integrable (fun ω => M t ω ^ 2) μ)
    (hL : Martingale (fun t ω => M t ω ^ 2 - k * C t ω) 𝓕 μ)
    (hC : ∀ t, Integrable (C t) μ)
    {a b : ℝ≥0} {τ : Ω → ℝ≥0} {s : Finset ℝ≥0}
    (hst : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)))
    (hmem : ∀ ω, τ ω ∈ s) (ha : ∀ ω, a ≤ τ ω) (hb : ∀ ω, τ ω ≤ b) :
    Integrable (fun ω => (M (τ ω) ω - M a ω)^2) μ ∧
    (∫ ω, (M (τ ω) ω - M a ω)^2 ∂μ) = k * (∫ ω, C (τ ω) ω - C a ω ∂μ) := by
  let τ' : Ω → WithTop ℝ≥0 := fun ω => ↑(τ ω)
  have hr : range τ' ⊆ WithTop.some '' (↑s : Set ℝ≥0) := by
    rintro _ ⟨ω, rfl⟩
    exact ⟨τ ω, hmem ω, rfl⟩
  have hc : (range τ').Countable := ((s.finite_toSet.image _).countable).mono hr
  have hca : (range (fun _ : Ω => (a : WithTop ℝ≥0))).Countable :=
    (countable_singleton _).mono (by rintro _ ⟨ω, rfl⟩; exact mem_singleton _)
  have hcond (U : ℝ≥0 → Ω → ℝ) (hU : Martingale U 𝓕 μ) :
      U a =ᵐ[μ] μ[fun ω => U (τ ω) ω | 𝓕 a] := by
    simpa only [stoppedValue_const, stopped_coe, IsStoppingTime.measurableSpace_const] using
      hU.stoppedValue_ae_eq_condExp_of_le_of_countable_range hst
        (isStoppingTime_const 𝓕 a) (fun ω => WithTop.coe_le_coe.mpr (ha ω))
        (fun ω => WithTop.coe_le_coe.mpr (hb ω)) hc hca
  let X : Ω → ℝ := M a
  let Y : Ω → ℝ := fun ω => M (τ ω) ω
  have hX : Integrable X μ := hM.integrable a
  have hY : Integrable Y μ := stop_integrable hst hmem hM.integrable
  have hX₂ : Integrable (fun ω => X ω ^ 2) μ := h₂ a
  have hY₂ : Integrable (fun ω => Y ω ^ 2) μ := stop_integrable hst hmem h₂
  have hXY : Integrable (X * Y) μ := by
    apply (hX₂.add hY₂).mono (hX.aestronglyMeasurable.mul hY.aestronglyMeasurable)
    filter_upwards with ω
    change |X ω * Y ω| ≤ |X ω ^ 2 + Y ω ^ 2|
    rw [abs_mul, abs_of_nonneg (add_nonneg (sq_nonneg (X ω)) (sq_nonneg (Y ω)))]
    nlinarith [sq_nonneg (|X ω| - |Y ω|), sq_abs (X ω), sq_abs (Y ω)]
  have hcross : (∫ ω, (X * Y) ω ∂μ) = ∫ ω, X ω ^ 2 ∂μ := by
    rw [← integral_condExp (𝓕.le a)]
    refine integral_congr_ae ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hM.stronglyAdapted a) hXY hY,
      hcond M hM] with ω hp hm
    rw [hp]
    change X ω * μ[Y | 𝓕 a] ω = X ω ^ 2
    rw [← hm]
    exact (pow_two _).symm
  have hcA := hC a
  have hcB := stop_integrable hst hmem hC
  have hlint := (integral_congr_ae (hcond _ hL)).trans (integral_condExp (𝓕.le a))
  have heq : (fun ω => (M (τ ω) ω - M a ω)^2) = fun ω => Y ω^2 - 2 * (X * Y) ω + X ω^2 := by
    funext ω
    dsimp [X, Y]
    ring
  have hi : Integrable (fun ω => Y ω ^ 2 - 2 * (X * Y) ω) μ := hY₂.sub (hXY.const_mul 2)
  constructor
  · rw [heq]; exact hi.add hX₂
  · rw [heq, integral_add hi hX₂, integral_sub hY₂ (hXY.const_mul 2), integral_const_mul,
      hcross, integral_sub hcB hcA]
    rw [integral_sub (h₂ a) (hcA.const_mul k), integral_sub hY₂ (hcB.const_mul k),
      integral_const_mul, integral_const_mul] at hlint
    change (∫ ω, X ω ^ 2 ∂μ) - k * (∫ ω, C a ω ∂μ) =
      (∫ ω, Y ω ^ 2 ∂μ) - k * (∫ ω, C (τ ω) ω ∂μ) at hlint
    linarith

lemma vanishing {F : ℕ → Ω → ℝ} {G : Ω → ℝ}
    (hm : ∀ n, Integrable (F n) μ) (hn : ∀ n ω, 0 ≤ F n ω)
    (hl : ∀ ω, Tendsto (fun n => F n ω) atTop (𝓝 (G ω)))
    (hi : Tendsto (fun n => ∫ ω, F n ω ∂μ) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, G ω = 0 := by
  have hg (ω : Ω) : 0 ≤ G ω := le_of_tendsto_of_tendsto' tendsto_const_nhds (hl ω) (fun n => hn n ω)
  have H := lintegral_liminf_le' (u := atTop) (μ := μ) (f := fun n : ℕ => fun ω => ENNReal.ofReal (F n ω))
    (fun n => (hm n).aemeasurable.ennreal_ofReal)
  have he (ω : Ω) : liminf (fun n => ENNReal.ofReal (F n ω)) atTop = ENNReal.ofReal (G ω) :=
    ((ENNReal.continuous_ofReal.tendsto (G ω)).comp (hl ω)).liminf_eq
  have hJ (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (F n ω) ∂μ) = ENNReal.ofReal (∫ ω, F n ω ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hm n) (ae_of_all _ (hn n))).symm
  simp_rw [he, hJ] at H
  have h0 : liminf (fun n => ENNReal.ofReal (∫ ω, F n ω ∂μ)) atTop = 0 := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using ((ENNReal.continuous_ofReal.tendsto 0).comp hi).liminf_eq
  rw [h0, le_zero_iff] at H
  have hmG : AEMeasurable G μ := aemeasurable_of_tendsto_metrizable_ae' (fun n => (hm n).aemeasurable) (ae_of_all _ hl)
  filter_upwards [(lintegral_eq_zero_iff' hmG.ennreal_ofReal).mp H] with ω hω
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp hω) (hg ω)

lemma flat [IsFiniteMeasure μ] {k : ℝ} (hM : Martingale M 𝓕 μ)
    (h₂ : ∀ t, Integrable (fun ω => M t ω ^ 2) μ)
    (hL : Martingale (fun t ω => M t ω ^ 2 - k * C t ω) 𝓕 μ)
    (hCi : ∀ t, Integrable (C t) μ) (hCa : StronglyAdapted 𝓕 C)
    (hCc : ∀ ω, Continuous (fun t => C t ω)) (hCm : ∀ ω, Monotone (fun t => C t ω))
    (hMr : ∀ ω t, ContinuousWithinAt (fun s => M s ω) (Ici t) t) :
    ∀ᵐ ω ∂μ, ∀ t u, C t ω = C u ω → M t ω = M u ω := by
  classical
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  have localEq (a b : ℝ≥0) (hab : a ≤ b) :
      ∀ᵐ ω ∂μ, M a ω = M (endpoint (fun t => C t ω) a b) ω := by
    let τ := grid d a b C
    let r (ω : Ω) := endpoint (fun t => C t ω) a b
    have hs (n : ℕ) (ω : Ω) := grid_spec d a b C hab n ω
    have hst (n : ℕ) := grid_st d a b hCa n
    have ht (ω : Ω) : Tendsto (fun n => τ n ω) atTop (𝓝[Ici (r ω)] (r ω)) :=
      grid_limit hd hab C ω (hCc ω) (hCm ω)
    have hmom (n : ℕ) := moment hM h₂ hL hCi (hst n) (fun ω => (hs n ω).2.2.2)
      (fun ω => (hs n ω).1) (fun ω => (hs n ω).2.1)
    have hCint : Tendsto (fun n => ∫ ω, C (τ n ω) ω - C a ω ∂μ) atTop (𝓝 0) := by
      rw [← integral_zero Ω ℝ (μ := μ)]
      apply tendsto_integral_of_dominated_convergence (fun ω => C b ω - C a ω)
      · intro n
        exact ((stop_integrable (hst n) (fun ω => (hs n ω).2.2.2) hCi).sub (hCi a)).aestronglyMeasurable
      · exact (hCi b).sub (hCi a)
      · intro n
        filter_upwards with ω
        change ‖C (τ n ω) ω - C a ω‖ ≤ C b ω - C a ω
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hCm ω (hs n ω).1))]
        exact sub_le_sub_right (hCm ω (hs n ω).2.1) _
      · filter_upwards with ω
        have he : C (r ω) ω = C a ω := (endpoint_spec (hCc ω) hab).1.2
        have hlim := (hCc ω).continuousAt.tendsto.comp ((ht ω).mono_right nhdsWithin_le_nhds)
        simpa [Function.comp_def, he] using (hlim.sub tendsto_const_nhds (b := C a ω))
    have hMlim (ω : Ω) : Tendsto (fun n => (M (τ n ω) ω - M a ω)^2) atTop
        (𝓝 ((M (r ω) ω - M a ω)^2)) :=
      (((hMr ω (r ω)).tendsto.comp (ht ω)).sub tendsto_const_nhds).pow 2
    have hI : Tendsto (fun n => ∫ ω, (M (τ n ω) ω - M a ω)^2 ∂μ) atTop (𝓝 0) := by
      have hK : Tendsto (fun _ : ℕ => k) atTop (𝓝 k) := tendsto_const_nhds
      have hh := hK.mul hCint
      rw [mul_zero] at hh
      exact hh.congr (fun n => (hmom n).2.symm)
    filter_upwards [vanishing (fun n => (hmom n).1) (fun n ω => sq_nonneg _) hMlim hI] with ω hω
    have hh : (M (r ω) ω - M a ω) * (M (r ω) ω - M a ω) = 0 := by
      simpa only [pow_two] using hω
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).elim id id)).symm
  have hcount : ∀ᵐ ω ∂μ, ∀ i j, d i ≤ d j → M (d i) ω = M (endpoint (fun t => C t ω) (d i) (d j)) ω := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases h : d i ≤ d j
    · filter_upwards [localEq (d i) (d j) h] with ω hω using fun _ => hω
    · exact ae_of_all _ (fun _ hh => (h hh).elim)
  filter_upwards [hcount] with ω hω
  intro t u he
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hd.exists_gt (max t u)
  have ht := extend hd (hCc ω) (hCm ω) (hMr ω) (fun j => hω j i) t ((le_max_left _ _).trans hi.le)
  have hu := extend hd (hCc ω) (hCm ω) (hMr ω) (fun j => hω j i) u ((le_max_right _ _).trans hi.le)
  have hi' : endpoint (fun s => C s ω) t (d i) = endpoint (fun s => C s ω) u (d i) := by
    simp only [endpoint, he]
  rw [hi'] at ht
  exact ht.trans hu.symm

end OMA.Clock

open OMA.Clock

theorem OMA.solution : type_of% @OMA.S_mo_237843.main := by
  intro Ω m 𝓕 P Q instP instQ θ κ κ₁ κ₂ A S _ _ _ hS hdiv hA _ M hM h₂ _ hL
  have hMr (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => M s ω) (Ici t) t :=
    (hA ω t).sub (continuous_const.mul (hS ω).1).continuousWithinAt
  have hflat : ∀ᵐ ω ∂Q, ∀ t u, S t ω = S u ω → M t ω = M u ω := by
    by_cases hk : κ₂ = 0
    · have hh : Martingale (fun t ω => M t ω ^ 2 - (0 : ℝ) * 0) 𝓕 Q := by
        simpa [hk] using hL
      have hh' := flat (C := fun _ _ => 0) hM h₂ hh (fun _ => integrable_zero _ _ _)
        (fun _ => stronglyMeasurable_const) (fun _ => continuous_const) (fun _ => monotone_const) hMr
      filter_upwards [hh'] with ω hω using fun t u _ => hω t u rfl
    · have he (t : ℝ≥0) : S t = fun ω => κ₂⁻¹ * (M t ω ^ 2 - (M t ω ^ 2 - κ₂ * S t ω)) := by
        funext ω
        field_simp
        ring
      have hSi (t : ℝ≥0) : Integrable (S t) Q := by
        rw [he t]
        exact ((h₂ t).sub (hL.integrable t)).const_mul _
      have hSa : StronglyAdapted 𝓕 S := by
        intro t
        rw [he t]
        exact (measurable_const.mul (((hM.stronglyAdapted t).measurable.pow_const 2).sub
          (hL.stronglyAdapted t).measurable)).stronglyMeasurable
      exact flat hM h₂ hL hSi hSa (fun ω => (hS ω).1) (fun ω => (hS ω).2.1) hMr
  filter_upwards [hdiv, hflat] with ω hω hf
  intro t
  obtain ⟨b, hb⟩ := (hω.eventually (eventually_gt_atTop (S t ω))).exists
  have htb : t ≤ b := le_of_not_gt (fun ht => hb.not_ge ((hS ω).2.1 ht.le))
  let r := endpoint (fun s => S s ω) t b
  have hr : S r ω = S t ω := (endpoint_spec (hS ω).1 htb).1.2
  have hhit := hit S (hS ω).1 (hS ω).2.1 htb hb
  unfold stoppedValue
  rw [hhit, untop_coe]
  have hh := hf t r hr.symm
  dsimp [M] at hh
  change A t ω = A r ω
  rw [hr] at hh
  linarith