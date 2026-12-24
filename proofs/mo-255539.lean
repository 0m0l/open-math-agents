import OMAStatements.S_mo_255539
import Mathlib

namespace OMA.P_mo_255539

open MeasureTheory Filter Topology NNReal Set
open OMA.S_mo_255539

/-- Local oscillation bound at a point: near `a` the oscillation is at most the jump at `a`
plus `ε`. -/
lemma local_osc {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (a : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ s ∈ Metric.ball a η, ∀ t ∈ Metric.ball a η,
      |f s - f t| ≤ |f a - Function.leftLim f a| + ε := by
  obtain ⟨hr, l, hl⟩ := hf a
  have h1 : ∀ᶠ s in 𝓝[<] a, |f s - Function.leftLim f a| < ε / 2 := by
    rcases eq_or_neBot (𝓝[<] a) with hbot | hne
    · rw [hbot]; exact Filter.eventually_bot
    · have hll : Function.leftLim f a = l := leftLim_eq_of_tendsto hl
      rw [hll]
      have h := Metric.tendsto_nhds.1 hl (ε / 2) (half_pos hε)
      simpa [Real.dist_eq] using h
  have h2 : ∀ᶠ s in 𝓝[≥] a, |f s - f a| < ε / 2 := by
    have h := Metric.tendsto_nhds.1 hr (ε / 2) (half_pos hε)
    simpa [Real.dist_eq] using h
  have h3 : ∀ᶠ s in 𝓝 a, (s < a ∧ |f s - Function.leftLim f a| < ε / 2) ∨
      (a ≤ s ∧ |f s - f a| < ε / 2) := by
    rw [← nhdsLT_sup_nhdsGE a, Filter.eventually_sup]
    constructor
    · filter_upwards [h1, self_mem_nhdsWithin] with s hs hs'
      exact Or.inl ⟨hs', hs⟩
    · filter_upwards [h2, self_mem_nhdsWithin] with s hs hs'
      exact Or.inr ⟨hs', hs⟩
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 h3
  refine ⟨η, hη, fun s hs t ht => ?_⟩
  have hs' := hball (Metric.mem_ball.1 hs)
  have ht' := hball (Metric.mem_ball.1 ht)
  have e1 := abs_nonneg (f a - Function.leftLim f a)
  have e2 := le_abs_self (f a - Function.leftLim f a)
  have e3 := neg_abs_le (f a - Function.leftLim f a)
  rcases hs' with ⟨_, hs'⟩ | ⟨_, hs'⟩ <;> rcases ht' with ⟨_, ht'⟩ | ⟨_, ht'⟩ <;>
  · rw [abs_lt] at hs' ht'
    rw [abs_le]
    constructor <;> linarith

/-- A càdlàg path is bounded on `[0,1]`. -/
lemma bdd_on {f : ℝ≥0 → ℝ} (hf : IsCadlag f) : ∃ C, ∀ s : ℝ≥0, s ≤ 1 → |f s| ≤ C := by
  have key : ∃ C, ∀ s ∈ Icc (0 : ℝ≥0) 1, |f s| ≤ C := by
    refine isCompact_Icc.induction_on (p := fun S => ∃ C, ∀ s ∈ S, |f s| ≤ C) ⟨0, by simp⟩
      ?_ ?_ ?_
    · rintro S T hST ⟨C, hC⟩
      exact ⟨C, fun s hs => hC s (hST hs)⟩
    · rintro S T ⟨C, hC⟩ ⟨C', hC'⟩
      refine ⟨max C C', fun s hs => ?_⟩
      rcases hs with hs | hs
      · exact (hC s hs).trans (le_max_left _ _)
      · exact (hC' s hs).trans (le_max_right _ _)
    · intro a _
      obtain ⟨η, hη, h⟩ := local_osc hf a one_pos
      refine ⟨Metric.ball a η, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hη),
        |f a| + (|f a - Function.leftLim f a| + 1), fun s hs => ?_⟩
      have h1 := h s hs a (Metric.mem_ball_self hη)
      have h2 := abs_sub_abs_le_abs_sub (f s) (f a)
      linarith
  obtain ⟨C, hC⟩ := key
  exact ⟨C, fun s hs => hC s ⟨zero_le, hs⟩⟩

/-- Triangle inequality in the form used below. -/
lemma abs_sub_le_add (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  have := abs_add_le x (-y)
  rwa [abs_neg, ← sub_eq_add_neg] at this

lemma jump_le {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {C : ℝ} (hC : ∀ s : ℝ≥0, s ≤ 1 → |f s| ≤ C)
    (t : ℝ≥0) (ht : t ≤ 1) : |f t - Function.leftLim f t| ≤ 2 * C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC t ht)
  rcases eq_or_neBot (𝓝[<] t) with hbot | hne
  · rw [leftLim_eq_of_eq_bot f hbot]
    simp only [sub_self, abs_zero]
    linarith
  · obtain ⟨_, l, hl⟩ := hf t
    rw [leftLim_eq_of_tendsto hl]
    have hl' : |l| ≤ C := by
      refine le_of_tendsto hl.abs ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hC s ((le_of_lt hs).trans ht)
    have := abs_sub_le_add (f t) l
    linarith [hC t ht]

lemma bdd_jump {f : ℝ≥0 → ℝ} (hf : IsCadlag f) :
    BddAbove {r : ℝ | ∃ t : ℝ≥0, t ≤ 1 ∧ r = |f t - Function.leftLim f t|} := by
  obtain ⟨C, hC⟩ := bdd_on hf
  refine ⟨2 * C, ?_⟩
  rintro r ⟨t, ht, rfl⟩
  exact jump_le hf hC t ht

lemma bdd_mod {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (δ : ℝ) :
    BddAbove {r : ℝ | ∃ s₁ s₂ : ℝ≥0, s₁ ≤ 1 ∧ s₂ ≤ 1 ∧ |(s₁ : ℝ) - (s₂ : ℝ)| < δ ∧
      r = |f s₁ - f s₂|} := by
  obtain ⟨C, hC⟩ := bdd_on hf
  refine ⟨2 * C, ?_⟩
  rintro r ⟨s, t, hs, ht, -, rfl⟩
  have := abs_sub_le_add (f s) (f t)
  linarith [hC s hs, hC t ht]

lemma ne_mod (f : ℝ≥0 → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    {r : ℝ | ∃ s₁ s₂ : ℝ≥0, s₁ ≤ 1 ∧ s₂ ≤ 1 ∧ |(s₁ : ℝ) - (s₂ : ℝ)| < δ ∧
      r = |f s₁ - f s₂|}.Nonempty :=
  ⟨0, 0, 0, zero_le_one, zero_le_one, by simpa using hδ, by simp⟩

/-- The deterministic lemma: for small `δ` the modulus is at most the largest jump plus `ε`. -/
lemma mod_le {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, modulus f δ ≤ supJump f + ε := by
  choose η hη h using fun a => local_osc hf a hε
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1))
    (c := fun a : Icc (0 : ℝ≥0) 1 => Metric.ball a.1 (η a.1)) (fun _ => Metric.isOpen_ball)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hη x)⟩)
  refine ⟨δ, hδ, ?_⟩
  refine csSup_le (ne_mod f hδ) ?_
  rintro r ⟨s, t, hs, ht, hst, rfl⟩
  obtain ⟨a, ha⟩ := hL s ⟨zero_le, hs⟩
  have h1 : s ∈ Metric.ball a.1 (η a.1) := ha (Metric.mem_ball_self hδ)
  have h2 : t ∈ Metric.ball a.1 (η a.1) :=
    ha (by rw [Metric.mem_ball, NNReal.dist_eq, abs_sub_comm]; exact hst)
  have h3 := h a.1 s h1 t h2
  have h4 : |f a.1 - Function.leftLim f a.1| ≤ supJump f :=
    le_csSup (bdd_jump hf) ⟨a.1, a.2.2, rfl⟩
  linarith

lemma mod_mono {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {δ δ' : ℝ} (hδ : 0 < δ) (h : δ ≤ δ') :
    modulus f δ ≤ modulus f δ' := by
  refine csSup_le_csSup (bdd_mod hf δ') (ne_mod f hδ) ?_
  rintro r ⟨s, t, hs, ht, hst, rfl⟩
  exact ⟨s, t, hs, ht, hst.trans_le h, rfl⟩

/-- Approximation from the right inside `[0,1]` by points of a countable set. -/
lemma approx {f : ℝ≥0 → ℝ} {D : Set ℝ≥0} (hD : Dense D) {s : ℝ≥0} (hs : s ≤ 1)
    (hr : ContinuousWithinAt f (Ici s) s) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ s' ∈ insert (1 : ℝ≥0) (D ∩ Iic 1), dist s' s < η ∧ |f s' - f s| < ε := by
  rcases hs.eq_or_lt with rfl | hlt
  · exact ⟨1, mem_insert _ _, by simpa using hη, by simpa using hε⟩
  · have h1 : {x | |f x - f s| < ε} ∈ 𝓝[≥] s := by
      have h : ∀ᶠ x in 𝓝[≥] s, |f x - f s| < ε := by
        simpa [Real.dist_eq] using Metric.tendsto_nhds.1 hr ε hε
      exact h
    have h2 : Metric.ball s η ∈ 𝓝[≥] s :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hη)
    have h3 : Iic (1 : ℝ≥0) ∈ 𝓝[≥] s := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hlt)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (inter_mem (inter_mem h1 h2) h3)
    obtain ⟨z, hzD, hz⟩ := hD.exists_between hu
    have hz' := hsub ⟨hz.1.le, hz.2⟩
    exact ⟨z, mem_insert_of_mem _ ⟨hzD, hz'.2⟩, hz'.1.2, hz'.1.1⟩

lemma lt_mod_iff {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {D : Set ℝ≥0} (hD : Dense D) {δ : ℝ}
    (hδ : 0 < δ) (c : ℝ) :
    c < modulus f δ ↔ ∃ s ∈ insert (1 : ℝ≥0) (D ∩ Iic 1), ∃ t ∈ insert (1 : ℝ≥0) (D ∩ Iic 1),
      |(s : ℝ) - (t : ℝ)| < δ ∧ c < |f s - f t| := by
  have hD1 : ∀ s ∈ insert (1 : ℝ≥0) (D ∩ Iic 1), s ≤ 1 := by
    rintro s (rfl | ⟨-, h⟩)
    exacts [le_rfl, h]
  constructor
  · intro h
    obtain ⟨r, ⟨s, t, hs, ht, hst, rfl⟩, hr⟩ := (lt_csSup_iff (bdd_mod hf δ) (ne_mod f hδ)).1 h
    obtain ⟨s', hs'D, hs'1, hs'2⟩ := approx hD hs (hf s).1 (ε := (|f s - f t| - c) / 2)
      (η := (δ - |(s : ℝ) - (t : ℝ)|) / 2) (by linarith) (by linarith)
    obtain ⟨t', ht'D, ht'1, ht'2⟩ := approx hD ht (hf t).1 (ε := (|f s - f t| - c) / 2)
      (η := (δ - |(s : ℝ) - (t : ℝ)|) / 2) (by linarith) (by linarith)
    refine ⟨s', hs'D, t', ht'D, ?_, ?_⟩
    · rw [NNReal.dist_eq] at hs'1 ht'1
      have e : (s' : ℝ) - (t' : ℝ) = ((s' : ℝ) - s + (s - t)) - (t' - t) := by ring
      rw [e]
      have g1 := abs_sub_le_add ((s' : ℝ) - s + (s - t)) (t' - t)
      have g2 := abs_add_le ((s' : ℝ) - s) (s - t)
      linarith
    · have e : f s - f t = ((f s' - f t') - (f s' - f s)) + (f t' - f t) := by ring
      have g1 := abs_add_le ((f s' - f t') - (f s' - f s)) (f t' - f t)
      have g2 := abs_sub_le_add (f s' - f t') (f s' - f s)
      rw [← e] at g1
      linarith
  · rintro ⟨s, hs, t, ht, hst, hc⟩
    exact hc.trans_le (le_csSup (bdd_mod hf δ) ⟨s, t, hD1 s hs, hD1 t ht, hst, rfl⟩)

/-- The events `{c < w(Y, δ)}` are measurable for a càdlàg process `Y`. -/
lemma meas_set {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ≥0 → ℝ}
    (hm : ∀ t, Measurable fun ω => Y ω t) (hc : ∀ ω, IsCadlag (Y ω)) {δ : ℝ} (hδ : 0 < δ)
    (c : ℝ) : MeasurableSet {ω | c < modulus (Y ω) δ} := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hcount : (insert (1 : ℝ≥0) (D ∩ Iic 1)).Countable := (hDc.mono inter_subset_left).insert 1
  have hset : {ω | c < modulus (Y ω) δ} = ⋃ s ∈ insert (1 : ℝ≥0) (D ∩ Iic 1),
      ⋃ t ∈ insert (1 : ℝ≥0) (D ∩ Iic 1),
        {ω | |(s : ℝ) - (t : ℝ)| < δ ∧ c < |Y ω s - Y ω t|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_iUnion, exists_prop]
    exact lt_mod_iff (hc ω) hD hδ c
  rw [hset]
  refine MeasurableSet.biUnion hcount fun s _ => MeasurableSet.biUnion hcount fun t _ => ?_
  by_cases hst : |(s : ℝ) - (t : ℝ)| < δ
  · simp only [hst, true_and]
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((hm s).sub (hm t)))
  · simp [hst]

lemma mod_nonneg (f : ℝ≥0 → ℝ) (δ : ℝ) : 0 ≤ modulus f δ := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨_, _, _, _, _, rfl⟩
  exact abs_nonneg _

end OMA.P_mo_255539

open MeasureTheory Filter Topology NNReal Set OMA.S_mo_255539 OMA.P_mo_255539

theorem OMA.solution : type_of% @OMA.S_mo_255539.main := by
  intro Ω _ P _ X hm hc hJ
  let B : ℕ → ℕ → ℕ → Set Ω := fun n m k =>
    {ω | 1 / ((m : ℝ) + 1) < modulus (X n ω) (1 / ((k : ℝ) + 1))}
  let C : ℕ → ℕ → Set Ω := fun n m =>
    {ω | ENNReal.ofReal (1 / (2 * ((m : ℝ) + 1))) ≤ edist (supJump (X n ω)) 0}
  have hBm : ∀ n m k, MeasurableSet (B n m k) := fun n m k =>
    meas_set (hm n) (hc n) (by positivity) _
  have hBanti : ∀ n m, Antitone (B n m) := by
    intro n m k k' hkk' ω hω
    have hkk : (k : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hkk'
    exact lt_of_lt_of_le hω (mod_mono (hc n ω) (by positivity)
      (one_div_le_one_div_of_le (by positivity) (by linarith)))
  have hBC : ∀ n m, ⋂ k, B n m k ⊆ C n m := by
    intro n m ω hω
    rw [mem_iInter] at hω
    obtain ⟨δ, hδ, hle⟩ := mod_le (hc n ω) (ε := 1 / (2 * ((m : ℝ) + 1))) (by positivity)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    have h1 : 1 / ((m : ℝ) + 1) < modulus (X n ω) (1 / ((k : ℝ) + 1)) := hω k
    have h2 := mod_mono (hc n ω) (δ := 1 / ((k : ℝ) + 1)) (by positivity) hk.le
    have h3 : 1 / (2 * ((m : ℝ) + 1)) ≤ supJump (X n ω) := by
      have e : 1 / ((m : ℝ) + 1) = 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) := by
        field_simp
        ring
      linarith
    show ENNReal.ofReal _ ≤ edist (supJump (X n ω)) 0
    rw [edist_dist, Real.dist_eq, sub_zero]
    exact ENNReal.ofReal_le_ofReal (h3.trans (le_abs_self _))
  have hex : ∀ n, ∃ k, ∀ m ≤ n,
      P (B n m k) ≤ P (C n m) + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    have hev : ∀ m, ∀ᶠ k in atTop,
        P (B n m k) < P (C n m) + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      intro m
      have ht := tendsto_measure_iInter_atTop (μ := P)
        (fun k => (hBm n m k).nullMeasurableSet) (hBanti n m) ⟨0, measure_ne_top P _⟩
      have hlt : P (⋂ k, B n m k) < P (C n m) + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        calc P (⋂ k, B n m k) ≤ P (C n m) := measure_mono (hBC n m)
          _ < _ := ENNReal.lt_add_right (measure_ne_top P _)
            (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)
      exact ht.eventually_lt_const hlt
    have hall := (Filter.eventually_all_finset (Finset.range (n + 1))).2 (fun m _ => hev m)
    obtain ⟨k, hk⟩ := hall.exists
    exact ⟨k, fun m hmn => (hk m (Finset.mem_range.2 (Nat.lt_succ_of_le hmn))).le⟩
  choose k hk using hex
  let K : ℕ → ℕ := fun n => n + ∑ i ∈ Finset.range (n + 1), k i
  have hKk : ∀ n, k n ≤ K n := by
    intro n
    have := Finset.single_le_sum (f := k) (fun i _ => Nat.zero_le _)
      (Finset.self_mem_range_succ n)
    exact this.trans (Nat.le_add_left _ _)
  have hKmono : StrictMono K := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    show n + ∑ i ∈ Finset.range (n + 1), k i < n + 1 + ∑ i ∈ Finset.range (n + 1 + 1), k i
    rw [Finset.sum_range_succ _ (n + 1)]
    omega
  have hKn : ∀ n, n ≤ K n := fun n => Nat.le_add_right _ _
  refine ⟨fun n => 1 / ((K n : ℝ) + 1), fun n => by positivity, ?_, ?_, ?_⟩
  · intro a b hab
    have h1 : (K a : ℝ) < (K b : ℝ) := by exact_mod_cast hKmono hab
    show 1 / ((K b : ℝ) + 1) < 1 / ((K a : ℝ) + 1)
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h1 : (n : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hKn n
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · intro ε hε
    obtain ⟨m, hmε⟩ : ∃ m : ℕ, ENNReal.ofReal (1 / ((m : ℝ) + 1)) < ε := by
      rcases eq_or_ne ε ⊤ with rfl | hne
      · exact ⟨0, ENNReal.ofReal_lt_top⟩
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hε.ne' hne)
        exact ⟨m, (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hne).2 hm⟩
    have hJm : Tendsto (fun n => P (C n m)) atTop (𝓝 0) :=
      hJ (ENNReal.ofReal (1 / (2 * ((m : ℝ) + 1))))
        (by simp only [ENNReal.ofReal_pos]; positivity)
    have hn : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using h
    have hsum : Tendsto (fun n => P (C n m) + ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop
        (𝓝 0) := by
      simpa using hJm.add hn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop m] with n hmn
    refine (measure_mono ?_).trans (hk n m hmn)
    intro ω hω
    have hω' : ε ≤ edist (modulus (X n ω) (1 / ((K n : ℝ) + 1))) 0 := hω
    have h3 : 0 ≤ modulus (X n ω) (1 / ((K n : ℝ) + 1)) := mod_nonneg _ _
    rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg h3] at hω'
    have h2 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 (hmε.trans_le hω')
    have h4 : (k n : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hKk n
    show 1 / ((m : ℝ) + 1) < modulus (X n ω) (1 / ((k n : ℝ) + 1))
    exact h2.trans_le (mod_mono (hc n ω) (by positivity)
      (one_div_le_one_div_of_le (by positivity) (by linarith)))
