import OMAStatements.S_mo_168954

namespace OMA.S_mo_168954.Proof

open Set Topology Filter

-- Attachment points a n = (1/(n+1), 0) and b n = (1/(n+1), 1/(n+1)) in ℝ × ℝ
private noncomputable def ptA (n : ℕ) : ℝ × ℝ := (1 / ((n : ℝ) + 1), 0)
private noncomputable def ptB (n : ℕ) : ℝ × ℝ := (1 / ((n : ℝ) + 1), 1 / ((n : ℝ) + 1))

private lemma ptA_ne_ptB (n : ℕ) : ptA n ≠ ptB n := by
  intro h
  have h2 := congrArg Prod.snd h
  simp only [ptA, ptB] at h2
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

-- Carrier type: ℝ² with a countable family of open intervals (0, 1) attached at (ptA n, ptB n)
private abbrev X := (ℝ × ℝ) ⊕ (ℕ × Set.Ioo (0 : ℝ) 1)

private def isOpenX (U : Set X) : Prop :=
  IsOpen (Sum.inl ⁻¹' U) ∧
  (∀ n : ℕ, IsOpen ((fun t : Set.Ioo (0 : ℝ) 1 => Sum.inr (n, t)) ⁻¹' U)) ∧
  (∀ n : ℕ, Sum.inl (ptA n) ∈ U → ∃ δ : ℝ, 0 < δ ∧ ∀ t : Set.Ioo (0 : ℝ) 1, t.1 < δ → Sum.inr (n, t) ∈ U) ∧
  (∀ n : ℕ, Sum.inl (ptB n) ∈ U → ∃ δ : ℝ, 0 < δ ∧ ∀ t : Set.Ioo (0 : ℝ) 1, 1 - δ < t.1 → Sum.inr (n, t) ∈ U)

private instance instTopX : TopologicalSpace X where
  IsOpen := isOpenX
  isOpen_univ := ⟨isOpen_univ, fun _ => isOpen_univ,
    fun _ _ => ⟨1, zero_lt_one, fun _ _ => trivial⟩,
    fun _ _ => ⟨1, zero_lt_one, fun _ _ => trivial⟩⟩
  isOpen_inter U V hU hV := by
    refine ⟨hU.1.inter hV.1, fun n => (hU.2.1 n).inter (hV.2.1 n), ?_, ?_⟩
    · intro n hn
      obtain ⟨δ₁, hδ₁, h1⟩ := hU.2.2.1 n hn.1
      obtain ⟨δ₂, hδ₂, h2⟩ := hV.2.2.1 n hn.2
      exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht =>
        ⟨h1 t (lt_of_lt_of_le ht (min_le_left _ _)), h2 t (lt_of_lt_of_le ht (min_le_right _ _))⟩⟩
    · intro n hn
      obtain ⟨δ₁, hδ₁, h1⟩ := hU.2.2.2 n hn.1
      obtain ⟨δ₂, hδ₂, h2⟩ := hV.2.2.2 n hn.2
      exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht =>
        ⟨h1 t (by have := min_le_left δ₁ δ₂; linarith), h2 t (by have := min_le_right δ₁ δ₂; linarith)⟩⟩
  isOpen_sUnion 𝒮 h𝒮 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Set.preimage_sUnion]
      exact isOpen_biUnion fun U hU => (h𝒮 U hU).1
    · intro n
      rw [Set.preimage_sUnion]
      exact isOpen_biUnion fun U hU => (h𝒮 U hU).2.1 n
    · intro n hn
      rcases Set.mem_sUnion.mp hn with ⟨U, hU, ha⟩
      obtain ⟨δ, hδ, h⟩ := (h𝒮 U hU).2.2.1 n ha
      exact ⟨δ, hδ, fun t ht => Set.mem_sUnion.mpr ⟨U, hU, h t ht⟩⟩
    · intro n hn
      rcases Set.mem_sUnion.mp hn with ⟨U, hU, hb⟩
      obtain ⟨δ, hδ, h⟩ := (h𝒮 U hU).2.2.2 n hb
      exact ⟨δ, hδ, fun t ht => Set.mem_sUnion.mpr ⟨U, hU, h t ht⟩⟩

-- Basic continuity lemmas
private lemma continuous_inl : Continuous (Sum.inl : ℝ × ℝ → X) :=
  continuous_def.mpr fun _ hU => hU.1

private lemma continuous_inr_n (n : ℕ) : Continuous (fun t : Set.Ioo (0 : ℝ) 1 => (Sum.inr (n, t) : X)) :=
  continuous_def.mpr fun _ hU => hU.2.1 n

-- Map [0, 1) → X sending 0 ↦ inl (ptA n) and t ∈ (0, 1) ↦ inr (n, t)
private noncomputable def attachA (n : ℕ) (t : Set.Ico (0 : ℝ) 1) : X :=
  if h : 0 < t.1 then Sum.inr (n, ⟨t.1, h, t.2.2⟩) else Sum.inl (ptA n)

private lemma continuous_attachA (n : ℕ) : Continuous (attachA n) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : 0 < t.1
  · -- Near t > 0, attachA n agrees with inr (n, ·) on {s | 0 < s.1}
    have hopen : IsOpen {s : Set.Ico (0 : ℝ) 1 | 0 < s.1} :=
      isOpen_lt continuous_const continuous_subtype_val
    have hcont : ContinuousOn (attachA n) {s : Set.Ico (0 : ℝ) 1 | 0 < s.1} := by
      intro s hs
      rw [ContinuousWithinAt, Filter.Tendsto]
      intro U hU
      rw [Filter.mem_map, mem_nhdsWithin]
      obtain ⟨V, hVsub, hVopen, hVmem⟩ := mem_nhds_iff.mp hU
      have hV_ioo : IsOpen ((fun u : Set.Ioo (0 : ℝ) 1 => Sum.inr (n, u)) ⁻¹' V) := hVopen.2.1 n
      have hs' : 0 < s.1 := hs
      have hs_ioo : (⟨s.1, hs', s.2.2⟩ : Set.Ioo (0 : ℝ) 1) ∈ (fun u : Set.Ioo (0 : ℝ) 1 => Sum.inr (n, u)) ⁻¹' V := by
        simpa [attachA, hs'] using hVmem
      obtain ⟨W, hWopen, hWeq⟩ := isOpen_induced_iff.mp hV_ioo
      refine ⟨(Subtype.val ⁻¹' W) ∩ {u : Set.Ico (0 : ℝ) 1 | 0 < u.1},
        (hWopen.preimage continuous_subtype_val).inter hopen, ?_, ?_⟩
      · refine ⟨?_, hs⟩
        have : (⟨s.1, hs, s.2.2⟩ : Set.Ioo (0 : ℝ) 1) ∈ Subtype.val ⁻¹' W := hWeq.symm ▸ hs_ioo
        exact this
      · intro u hu
        have huW : u.1 ∈ W := hu.1.1
        have hu0 : 0 < u.1 := hu.1.2
        have huV : (⟨u.1, hu0, u.2.2⟩ : Set.Ioo (0 : ℝ) 1) ∈ (fun r : Set.Ioo (0 : ℝ) 1 => Sum.inr (n, r)) ⁻¹' V := by
          rw [← hWeq]; exact huW
        exact hVsub (by simpa [attachA, hu0] using huV)
    exact hcont.continuousAt (hopen.mem_nhds ht)
  · -- At t.1 = 0
    rw [ContinuousAt, Filter.Tendsto]
    intro U hU
    rw [Filter.mem_map]
    obtain ⟨V, hVsub, hVopen, hVmem⟩ := mem_nhds_iff.mp hU
    have haV : Sum.inl (ptA n) ∈ V := by simpa [attachA, ht] using hVmem
    obtain ⟨δ, hδ, hδV⟩ := hVopen.2.2.1 n haV
    have ht0 : t.1 = 0 := le_antisymm (not_lt.mp ht) t.2.1
    have hnhds : {s : Set.Ico (0 : ℝ) 1 | s.1 < δ} ∈ 𝓝 t :=
      (isOpen_lt continuous_subtype_val continuous_const).mem_nhds (by change t.1 < δ; linarith)
    refine Filter.mem_of_superset hnhds fun s hs => hVsub ?_
    dsimp only [attachA]
    split_ifs with hs0
    · exact hδV ⟨s.1, hs0, s.2.2⟩ hs
    · exact haV

-- Map (0, 1] → X sending 1 ↦ inl (ptB n) and t ∈ (0, 1) ↦ inr (n, t)
private noncomputable def attachB (n : ℕ) (t : Set.Ioc (0 : ℝ) 1) : X :=
  if h : t.1 < 1 then Sum.inr (n, ⟨t.1, t.2.1, h⟩) else Sum.inl (ptB n)

private lemma continuous_attachB (n : ℕ) : Continuous (attachB n) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t.1 < 1
  · have hopen : IsOpen {s : Set.Ioc (0 : ℝ) 1 | s.1 < 1} :=
      isOpen_lt continuous_subtype_val continuous_const
    have hcont : ContinuousOn (attachB n) {s : Set.Ioc (0 : ℝ) 1 | s.1 < 1} := by
      intro s hs
      rw [ContinuousWithinAt, Filter.Tendsto]
      intro U hU
      rw [Filter.mem_map, mem_nhdsWithin]
      obtain ⟨V, hVsub, hVopen, hVmem⟩ := mem_nhds_iff.mp hU
      have hV_ioo : IsOpen ((fun u : Set.Ioo (0 : ℝ) 1 => Sum.inr (n, u)) ⁻¹' V) := hVopen.2.1 n
      have hs' : s.1 < 1 := hs
      have hs_ioo : (⟨s.1, s.2.1, hs'⟩ : Set.Ioo (0 : ℝ) 1) ∈ (fun u : Set.Ioo (0 : ℝ) 1 => Sum.inr (n, u)) ⁻¹' V := by
        simpa [attachB, hs'] using hVmem
      obtain ⟨W, hWopen, hWeq⟩ := isOpen_induced_iff.mp hV_ioo
      refine ⟨(Subtype.val ⁻¹' W) ∩ {u : Set.Ioc (0 : ℝ) 1 | u.1 < 1},
        (hWopen.preimage continuous_subtype_val).inter hopen, ?_, ?_⟩
      · refine ⟨?_, hs⟩
        have : (⟨s.1, s.2.1, hs⟩ : Set.Ioo (0 : ℝ) 1) ∈ Subtype.val ⁻¹' W := hWeq.symm ▸ hs_ioo
        exact this
      · intro u hu
        have huW : u.1 ∈ W := hu.1.1
        have hu1 : u.1 < 1 := hu.1.2
        have huV : (⟨u.1, u.2.1, hu1⟩ : Set.Ioo (0 : ℝ) 1) ∈ (fun r : Set.Ioo (0 : ℝ) 1 => Sum.inr (n, r)) ⁻¹' V := by
          rw [← hWeq]; exact huW
        exact hVsub (by simpa [attachB, hu1] using huV)
    exact hcont.continuousAt (hopen.mem_nhds ht)
  · rw [ContinuousAt, Filter.Tendsto]
    intro U hU
    rw [Filter.mem_map]
    obtain ⟨V, hVsub, hVopen, hVmem⟩ := mem_nhds_iff.mp hU
    have hbV : Sum.inl (ptB n) ∈ V := by simpa [attachB, ht] using hVmem
    obtain ⟨δ, hδ, hδV⟩ := hVopen.2.2.2 n hbV
    have ht1 : t.1 = 1 := le_antisymm t.2.2 (not_lt.mp ht)
    have hnhds : {s : Set.Ioc (0 : ℝ) 1 | 1 - δ < s.1} ∈ 𝓝 t :=
      (isOpen_lt continuous_const continuous_subtype_val).mem_nhds (by change 1 - δ < t.1; linarith)
    refine Filter.mem_of_superset hnhds fun s hs => hVsub ?_
    dsimp only [attachB]
    split_ifs with hs1
    · exact hδV ⟨s.1, s.2.1, hs1⟩ hs
    · exact hbV

-- Property 1: Infinite X
private instance instInfiniteX : Infinite X :=
  Infinite.of_injective (Sum.inl : ℝ × ℝ → X) Sum.inl_injective

-- Property 2: T1Space X
private instance instT1X : T1Space X := by
  refine ⟨fun x => ?_⟩
  rw [← isOpen_compl_iff]
  cases x with
  | inl q =>
    refine ⟨by convert isOpen_compl_singleton (x := q); ext p; simp,
      fun _ => by convert isOpen_univ; ext t; simp, ?_, ?_⟩
    · intro n _; exact ⟨1, zero_lt_one, fun _ _ => by simp⟩
    · intro n _; exact ⟨1, zero_lt_one, fun _ _ => by simp⟩
  | inr nt =>
    rcases nt with ⟨n₀, t₀⟩
    refine ⟨by convert isOpen_univ; ext p; simp, ?_, ?_, ?_⟩
    · intro n
      by_cases hn : n = n₀
      · subst hn
        have : (fun t : Set.Ioo (0 : ℝ) 1 => (Sum.inr (n, t) : X)) ⁻¹' {Sum.inr (n, t₀)}ᶜ = {t₀}ᶜ := by
          ext t; simp
        rw [this]; exact isOpen_compl_singleton
      · have : (fun t : Set.Ioo (0 : ℝ) 1 => (Sum.inr (n, t) : X)) ⁻¹' {Sum.inr (n₀, t₀)}ᶜ = Set.univ := by
          ext t; simp [hn]
        rw [this]; exact isOpen_univ
    · intro n _
      refine ⟨t₀.1, t₀.2.1, fun t ht => ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Sum.inr.injEq, Prod.mk.injEq, not_and]
      intro _ heq; rw [heq] at ht; linarith
    · intro n _
      refine ⟨1 - t₀.1, by linarith [t₀.2.2], fun t ht => ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Sum.inr.injEq, Prod.mk.injEq, not_and]
      intro _ heq; rw [heq] at ht; linarith

-- Helper: open ball in ℝ² with small attached half-intervals
private noncomputable def nbhdInl (q : ℝ × ℝ) (r : ℝ) (εA εB : ℕ → ℝ) : Set X :=
  {x | match x with
    | Sum.inl p => p ∈ Metric.ball q r
    | Sum.inr (n, t) => (ptA n ∈ Metric.ball q r ∧ t.1 < εA n) ∨ (ptB n ∈ Metric.ball q r ∧ 1 - εB n < t.1)}

private lemma isOpen_nbhdInl (q : ℝ × ℝ) (r : ℝ) (εA εB : ℕ → ℝ)
    (hεA : ∀ n, 0 < εA n) (hεB : ∀ n, 0 < εB n) :
    IsOpen (nbhdInl q r εA εB) := by
  refine ⟨Metric.isOpen_ball, ?_, ?_, ?_⟩
  · intro n
    have h1 : IsOpen {t : Set.Ioo (0 : ℝ) 1 | ptA n ∈ Metric.ball q r ∧ t.1 < εA n} := by
      by_cases h : ptA n ∈ Metric.ball q r
      · simpa [h] using isOpen_lt continuous_subtype_val continuous_const
      · simp [h]
    have h2 : IsOpen {t : Set.Ioo (0 : ℝ) 1 | ptB n ∈ Metric.ball q r ∧ 1 - εB n < t.1} := by
      by_cases h : ptB n ∈ Metric.ball q r
      · simpa [h] using isOpen_lt continuous_const continuous_subtype_val
      · simp [h]
    exact h1.union h2
  · intro n ha
    exact ⟨εA n, hεA n, fun t ht => Or.inl ⟨ha, ht⟩⟩
  · intro n hb
    exact ⟨εB n, hεB n, fun t ht => Or.inr ⟨hb, ht⟩⟩

-- Property 3: RegularSpace X (hence T3Space X)
private instance instRegularX : RegularSpace X := by
  refine ((regularSpace_TFAE X).out 0 3).mpr ?_
  intro x S hS
  obtain ⟨U, hUS, hU, hxU⟩ := mem_nhds_iff.mp hS
  suffices h : ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ closure W ⊆ U by
    obtain ⟨W, hW, hxW, hcl⟩ := h
    exact ⟨closure W, Filter.mem_of_superset (hW.mem_nhds hxW) subset_closure, isClosed_closure,
      Subset.trans hcl hUS⟩
  cases x with
  | inr nt =>
    rcases nt with ⟨n₀, t₀⟩
    have hopen : IsOpen ((fun t : Set.Ioo (0 : ℝ) 1 => (Sum.inr (n₀, t) : X)) ⁻¹' U) := hU.2.1 n₀
    obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp hopen
    have ht0V : t₀.1 ∈ V := by
      have : t₀ ∈ Subtype.val ⁻¹' V := by rw [hVeq]; exact hxU
      exact this
    have htV : t₀.1 ∈ V ∩ Set.Ioo (0 : ℝ) 1 := ⟨ht0V, t₀.2⟩
    obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp (hVopen.inter isOpen_Ioo) t₀.1 htV
    let r' := r / 2
    have hr'pos : 0 < r' := by positivity
    have hr'lt : r' < r := by dsimp only [r']; linarith
    let W : Set X := {x | ∃ t : Set.Ioo (0 : ℝ) 1, x = Sum.inr (n₀, t) ∧ dist t.1 t₀.1 < r'}
    let F : Set X := {x | ∃ t : Set.Ioo (0 : ℝ) 1, x = Sum.inr (n₀, t) ∧ dist t.1 t₀.1 ≤ r'}
    have hW_open : IsOpen W := by
      refine ⟨by convert isOpen_empty; ext p; simp [W], ?_, ?_, ?_⟩
      · intro n
        by_cases hn : n = n₀
        · subst hn
          have heq : (fun t : Set.Ioo (0 : ℝ) 1 => (Sum.inr (n, t) : X)) ⁻¹' W =
              {t : Set.Ioo (0 : ℝ) 1 | dist t.1 t₀.1 < r'} := by
            ext t
            simp only [W, Set.mem_preimage, Set.mem_ofPred_eq, Sum.inr.injEq, Prod.mk.injEq, true_and]
            exact ⟨fun ⟨t', ht', hd⟩ => ht' ▸ hd, fun hd => ⟨t, rfl, hd⟩⟩
          rw [heq]; exact isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
        · have heq : (fun t : Set.Ioo (0 : ℝ) 1 => (Sum.inr (n, t) : X)) ⁻¹' W = ∅ := by ext t; simp [W, hn]
          rw [heq]; exact isOpen_empty
      · intro n hn; simp [W] at hn
      · intro n hn; simp [W] at hn
    have hF_closed : IsClosed F := by
      rw [← isOpen_compl_iff]
      refine ⟨by convert isOpen_univ; ext p; simp [F], ?_, ?_, ?_⟩
      · intro n
        by_cases hn : n = n₀
        · subst hn
          have heq : (fun t : Set.Ioo (0 : ℝ) 1 => (Sum.inr (n, t) : X)) ⁻¹' Fᶜ =
              {t : Set.Ioo (0 : ℝ) 1 | r' < dist t.1 t₀.1} := by
            ext t
            simp only [F, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, Sum.inr.injEq,
              Prod.mk.injEq, true_and, not_exists, not_and, not_le]
            exact ⟨fun h => h t rfl, fun h t' ht' => ht' ▸ h⟩
          rw [heq]; exact isOpen_lt continuous_const (continuous_subtype_val.dist continuous_const)
        · have heq : (fun t : Set.Ioo (0 : ℝ) 1 => (Sum.inr (n, t) : X)) ⁻¹' Fᶜ = Set.univ := by ext t; simp [F, hn]
          rw [heq]; exact isOpen_univ
      · intro n _
        have h0_not : (0 : ℝ) ∉ Metric.closedBall t₀.1 r' := by
          intro hmem
          have hlt : (0 : ℝ) ∈ Metric.ball t₀.1 r := by
            simp only [Metric.mem_closedBall, Metric.mem_ball] at hmem ⊢; linarith
          have := (hrsub hlt).2.1; linarith
        have hpos : 0 < t₀.1 - r' := by
          simp only [Metric.mem_closedBall, Real.dist_eq, zero_sub, abs_neg, abs_of_pos t₀.2.1, not_le] at h0_not
          linarith
        refine ⟨t₀.1 - r', hpos, fun t ht hmem => ?_⟩
        rcases hmem with ⟨t', ht'eq, hdist⟩
        have : t = t' := by injection ht'eq with h; exact (Prod.mk.inj h).2
        subst this
        rw [Real.dist_eq] at hdist
        have := (abs_le.mp hdist).1
        linarith
      · intro n _
        have h1_not : (1 : ℝ) ∉ Metric.closedBall t₀.1 r' := by
          intro hmem
          have hlt : (1 : ℝ) ∈ Metric.ball t₀.1 r := by
            simp only [Metric.mem_closedBall, Metric.mem_ball] at hmem ⊢; linarith
          have := (hrsub hlt).2.2; linarith
        have hpos : 0 < 1 - (t₀.1 + r') := by
          simp only [Metric.mem_closedBall, Real.dist_eq, not_le] at h1_not
          have : 0 < 1 - t₀.1 := by linarith [t₀.2.2]
          rw [abs_of_pos this] at h1_not
          linarith
        refine ⟨1 - (t₀.1 + r'), hpos, fun t ht hmem => ?_⟩
        rcases hmem with ⟨t', ht'eq, hdist⟩
        have : t = t' := by injection ht'eq with h; exact (Prod.mk.inj h).2
        subst this
        rw [Real.dist_eq] at hdist
        have := (abs_le.mp hdist).2
        linarith
    refine ⟨W, hW_open, ⟨t₀, rfl, by simp [hr'pos]⟩, ?_⟩
    have hWF : W ⊆ F := fun x ⟨t, ht, hd⟩ => ⟨t, ht, hd.le⟩
    refine Subset.trans (closure_minimal hWF hF_closed) ?_
    rintro x ⟨t, rfl, hd⟩
    have ht_ball : t.1 ∈ Metric.ball t₀.1 r := by
      simp only [Metric.mem_ball]; linarith
    have ht_V : t.1 ∈ V := (hrsub ht_ball).1
    have : t ∈ (fun u : Set.Ioo (0 : ℝ) 1 => (Sum.inr (n₀, u) : X)) ⁻¹' U := by
      rw [← hVeq]; exact ht_V
    exact this
  | inl q =>
    obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hU.1 q hxU
    let r' := r / 2
    have hr'pos : 0 < r' := by positivity
    have hr'lt : r' < r := by dsimp only [r']; linarith
    have hcb_sub : Metric.closedBall q r' ⊆ Sum.inl ⁻¹' U := fun p hp =>
      hrsub (by simp only [Metric.mem_closedBall, Metric.mem_ball] at hp ⊢; linarith)
    -- Choose εA n and εB n in (0, 1/4]
    have hexA : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
        (ptA n ∈ Metric.closedBall q r' → ∀ t : Set.Ioo (0 : ℝ) 1, t.1 ≤ ε → Sum.inr (n, t) ∈ U) := by
      intro n
      by_cases h : ptA n ∈ Metric.closedBall q r'
      · obtain ⟨δ, hδ, hδU⟩ := hU.2.2.1 n (hcb_sub h)
        refine ⟨min (δ / 2) (1 / 4), lt_min (by positivity) (by norm_num), min_le_right _ _, fun _ t ht => ?_⟩
        exact hδU t (lt_of_le_of_lt ht (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
      · exact ⟨1 / 4, by norm_num, le_rfl, fun h' => False.elim (h h')⟩
    have hexB : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
        (ptB n ∈ Metric.closedBall q r' → ∀ t : Set.Ioo (0 : ℝ) 1, 1 - ε ≤ t.1 → Sum.inr (n, t) ∈ U) := by
      intro n
      by_cases h : ptB n ∈ Metric.closedBall q r'
      · obtain ⟨δ, hδ, hδU⟩ := hU.2.2.2 n (hcb_sub h)
        refine ⟨min (δ / 2) (1 / 4), lt_min (by positivity) (by norm_num), min_le_right _ _, fun _ t ht => ?_⟩
        exact hδU t (by have := min_le_left (δ / 2) (1 / 4); linarith)
      · exact ⟨1 / 4, by norm_num, le_rfl, fun h' => False.elim (h h')⟩
    choose εA hεA_pos hεA_le hεA_U using hexA
    choose εB hεB_pos hεB_le hεB_U using hexB
    let W := nbhdInl q r' εA εB
    let F : Set X := {x | match x with
      | Sum.inl p => p ∈ Metric.closedBall q r'
      | Sum.inr (n, t) =>
        (ptA n ∈ Metric.closedBall q r' ∧ t.1 ≤ εA n) ∨
        (ptB n ∈ Metric.closedBall q r' ∧ 1 - εB n ≤ t.1)}
    have hW_open : IsOpen W := isOpen_nbhdInl q r' εA εB hεA_pos hεB_pos
    have hF_closed : IsClosed F := by
      rw [← isOpen_compl_iff]
      refine ⟨Metric.isClosed_closedBall.isOpen_compl, ?_, ?_, ?_⟩
      · intro n
        have h1 : IsClosed {t : Set.Ioo (0 : ℝ) 1 | ptA n ∈ Metric.closedBall q r' ∧ t.1 ≤ εA n} := by
          by_cases h : ptA n ∈ Metric.closedBall q r'
          · simpa [h] using isClosed_le continuous_subtype_val continuous_const
          · simp [h]
        have h2 : IsClosed {t : Set.Ioo (0 : ℝ) 1 | ptB n ∈ Metric.closedBall q r' ∧ 1 - εB n ≤ t.1} := by
          by_cases h : ptB n ∈ Metric.closedBall q r'
          · simpa [h] using isClosed_le continuous_const (continuous_subtype_val.add continuous_const)
          · simp [h]
        exact (h1.union h2).isOpen_compl
      · intro n ha
        refine ⟨1 / 4, by norm_num, fun t ht hmem => ?_⟩
        rcases hmem with ⟨ha', _⟩ | ⟨_, hle⟩
        · exact ha ha'
        · have := hεB_le n; linarith
      · intro n hb
        refine ⟨1 / 4, by norm_num, fun t ht hmem => ?_⟩
        rcases hmem with ⟨_, hle⟩ | ⟨hb', _⟩
        · have := hεA_le n; linarith
        · exact hb hb'
    have hWF : W ⊆ F := by
      intro x hx
      cases x with
      | inl p => exact Metric.ball_subset_closedBall hx
      | inr nt =>
        rcases hx with ⟨ha, ht⟩ | ⟨hb, ht⟩
        · exact Or.inl ⟨Metric.ball_subset_closedBall ha, ht.le⟩
        · exact Or.inr ⟨Metric.ball_subset_closedBall hb, ht.le⟩
    have hFU : F ⊆ U := by
      intro x hx
      cases x with
      | inl p => exact hcb_sub hx
      | inr nt =>
        rcases hx with ⟨ha, ht⟩ | ⟨hb, ht⟩
        · exact hεA_U nt.1 ha nt.2 ht
        · exact hεB_U nt.1 hb nt.2 ht
    exact ⟨W, hW_open, Metric.mem_ball_self hr'pos, Subset.trans (closure_minimal hWF hF_closed) hFU⟩

private instance instT3X : T3Space X := ⟨⟩

-- Property 4: LocallyConnectedSpace X
private lemma isConnected_nbhdInl (q : ℝ × ℝ) {r : ℝ} (hr : 0 < r) (εA εB : ℕ → ℝ)
    (_hεA : ∀ n, 0 < εA n) (_hεB : ∀ n, 0 < εB n) :
    IsConnected (nbhdInl q r εA εB) := by
  let B : Set X := Sum.inl '' Metric.ball q r
  have hB_conn : IsConnected B :=
    (convex_ball q r).isConnected (Metric.nonempty_ball.mpr hr) |>.image _ continuous_inl.continuousOn
  have hB_sub : B ⊆ nbhdInl q r εA εB := by
    rintro _ ⟨p, hp, rfl⟩; exact hp
  refine ⟨⟨Sum.inl q, Metric.mem_ball_self hr⟩, ?_⟩
  -- Every point x ∈ nbhdInl lies in a connected subset of nbhdInl meeting B!
  have hcover : ∀ x ∈ nbhdInl q r εA εB, ∃ C : Set X, IsConnected C ∧ C ⊆ nbhdInl q r εA εB ∧ x ∈ C ∧ (C ∩ B).Nonempty := by
    intro x hx
    cases x with
    | inl p => exact ⟨B, hB_conn, hB_sub, ⟨p, hx, rfl⟩, ⟨Sum.inl p, ⟨p, hx, rfl⟩, ⟨p, hx, rfl⟩⟩⟩
    | inr nt =>
      rcases nt with ⟨n, t⟩
      rcases hx with ⟨ha, ht⟩ | ⟨hb, ht⟩
      · -- Connect inr (n, t) to inl (ptA n) via attachA n on [0, t.1]
        let I : Set (Set.Ico (0 : ℝ) 1) := {s | s.1 ≤ t.1}
        have hI_conn : IsConnected I := by
          have hsub : Subtype.val '' I = Set.Icc (0 : ℝ) t.1 := by
            ext u; simp only [Set.mem_image, I, Set.mem_Icc, Subtype.exists, Set.mem_Ico]
            constructor
            · rintro ⟨u, ⟨h0, _⟩, hle, rfl⟩; exact ⟨h0, hle⟩
            · rintro ⟨h0, hle⟩; exact ⟨u, ⟨h0, lt_of_le_of_lt hle t.2.2⟩, hle, rfl⟩
          have h1 : IsConnected (Set.Icc (0 : ℝ) t.1) := isConnected_Icc t.2.1.le
          have h2 : IsInducing (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) := IsInducing.subtypeVal
          refine ⟨⟨⟨0, le_rfl, zero_lt_one⟩, t.2.1.le⟩, ?_⟩
          exact (h2.isPreconnected_image (s := I)).mp (hsub ▸ h1.isPreconnected)
        refine ⟨attachA n '' I, hI_conn.image _ (continuous_attachA n).continuousOn, ?_, ?_, ?_⟩
        · rintro _ ⟨s, hs, rfl⟩
          dsimp only [attachA]
          split_ifs with hs0
          · exact Or.inl ⟨ha, lt_of_le_of_lt hs ht⟩
          · exact ha
        · refine ⟨⟨t.1, t.2.1.le, t.2.2⟩, show t.1 ≤ t.1 from le_rfl, ?_⟩
          simp [attachA, t.2.1]
        · refine ⟨Sum.inl (ptA n), ⟨⟨0, le_rfl, zero_lt_one⟩, t.2.1.le, by simp [attachA]⟩, ⟨ptA n, ha, rfl⟩⟩
      · -- Connect inr (n, t) to inl (ptB n) via attachB n on [t.1, 1]
        let I : Set (Set.Ioc (0 : ℝ) 1) := {s | t.1 ≤ s.1}
        have hI_conn : IsConnected I := by
          have hsub : Subtype.val '' I = Set.Icc t.1 1 := by
            ext u; simp only [Set.mem_image, I, Set.mem_Icc, Subtype.exists, Set.mem_Ioc]
            constructor
            · rintro ⟨u, ⟨_, h1⟩, hle, rfl⟩; exact ⟨hle, h1⟩
            · rintro ⟨hle, h1⟩; exact ⟨u, ⟨lt_of_lt_of_le t.2.1 hle, h1⟩, hle, rfl⟩
          have h1 : IsConnected (Set.Icc t.1 1) := isConnected_Icc t.2.2.le
          have h2 : IsInducing (Subtype.val : Set.Ioc (0 : ℝ) 1 → ℝ) := IsInducing.subtypeVal
          refine ⟨⟨⟨1, zero_lt_one, le_rfl⟩, t.2.2.le⟩, ?_⟩
          exact (h2.isPreconnected_image (s := I)).mp (hsub ▸ h1.isPreconnected)
        refine ⟨attachB n '' I, hI_conn.image _ (continuous_attachB n).continuousOn, ?_, ?_, ?_⟩
        · rintro _ ⟨s, hs, rfl⟩
          dsimp only [attachB]
          split_ifs with hs1
          · exact Or.inr ⟨hb, lt_of_lt_of_le ht hs⟩
          · exact hb
        · refine ⟨⟨t.1, t.2.1, t.2.2.le⟩, show t.1 ≤ t.1 from le_rfl, ?_⟩
          simp [attachB, t.2.2]
        · refine ⟨Sum.inl (ptB n), ⟨⟨1, zero_lt_one, le_rfl⟩, t.2.2.le, by simp [attachB]⟩, ⟨ptB n, hb, rfl⟩⟩
  -- A union of connected sets all meeting a connected set B is preconnected
  intro U V hU hV hsub hneU hneV
  rcases hneU with ⟨x, hx, hxU⟩
  rcases hneV with ⟨y, hy, hyV⟩
  obtain ⟨Cx, hCx_conn, hCx_sub, hxCx, ⟨bx, hbxCx, hbxB⟩⟩ := hcover x hx
  obtain ⟨Cy, hCy_conn, hCy_sub, hyCy, ⟨by_, hbyCy, hbyB⟩⟩ := hcover y hy
  have h1 : IsPreconnected (Cx ∪ B) := hCx_conn.isPreconnected.union' ⟨bx, hbxCx, hbxB⟩ hB_conn.isPreconnected
  have h2 : IsPreconnected ((Cx ∪ B) ∪ Cy) :=
    h1.union' ⟨by_, Or.inr hbyB, hbyCy⟩ hCy_conn.isPreconnected
  have hsub2 : (Cx ∪ B) ∪ Cy ⊆ U ∪ V := by
    refine Subset.trans ?_ hsub
    exact Set.union_subset (Set.union_subset hCx_sub hB_sub) hCy_sub
  obtain ⟨z, hz, hzUV⟩ := h2 U V hU hV hsub2 ⟨x, Or.inl (Or.inl hxCx), hxU⟩ ⟨y, Or.inr hyCy, hyV⟩
  exact ⟨z, (Set.union_subset (Set.union_subset hCx_sub hB_sub) hCy_sub) hz, hzUV⟩

private instance instLocallyConnectedX : LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x S hS
  obtain ⟨U, hUS, hU, hxU⟩ := mem_nhds_iff.mp hS
  suffices h : ∃ W : Set X, IsOpen W ∧ IsConnected W ∧ x ∈ W ∧ W ⊆ U by
    obtain ⟨W, hW, hWc, hxW, hWU⟩ := h
    exact ⟨W, Subset.trans hWU hUS, hW, hxW, hWc⟩
  cases x with
  | inr nt =>
    rcases nt with ⟨n₀, t₀⟩
    obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp (hU.2.1 n₀)
    have ht0V : t₀.1 ∈ V := by
      have : t₀ ∈ Subtype.val ⁻¹' V := by rw [hVeq]; exact hxU
      exact this
    obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp (hVopen.inter isOpen_Ioo) t₀.1 ⟨ht0V, t₀.2⟩
    let W : Set X := {x | ∃ t : Set.Ioo (0 : ℝ) 1, x = Sum.inr (n₀, t) ∧ dist t.1 t₀.1 < r}
    have hW_open : IsOpen W := by
      refine ⟨by convert isOpen_empty; ext p; simp [W], ?_, ?_, ?_⟩
      · intro n
        by_cases hn : n = n₀
        · subst hn
          have heq : (fun t : Set.Ioo (0 : ℝ) 1 => (Sum.inr (n, t) : X)) ⁻¹' W =
              {t : Set.Ioo (0 : ℝ) 1 | dist t.1 t₀.1 < r} := by
            ext t
            simp only [W, Set.mem_preimage, Set.mem_ofPred_eq, Sum.inr.injEq, Prod.mk.injEq, true_and]
            exact ⟨fun ⟨t', ht', hd⟩ => ht' ▸ hd, fun hd => ⟨t, rfl, hd⟩⟩
          rw [heq]; exact isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
        · have heq : (fun t : Set.Ioo (0 : ℝ) 1 => (Sum.inr (n, t) : X)) ⁻¹' W = ∅ := by ext t; simp [W, hn]
          rw [heq]; exact isOpen_empty
      · intro n hn; simp [W] at hn
      · intro n hn; simp [W] at hn
    have hW_conn : IsConnected W := by
      let I : Set (Set.Ioo (0 : ℝ) 1) := {t | dist t.1 t₀.1 < r}
      have hI_img : Subtype.val '' I = Metric.ball t₀.1 r := by
        ext u; simp only [Set.mem_image, I, Metric.mem_ball, Subtype.exists, Set.mem_Ioo]
        constructor
        · rintro ⟨u, _, hd, rfl⟩; exact hd
        · intro hd; exact ⟨u, (hrsub hd).2, hd, rfl⟩
      have hI_conn : IsConnected I := by
        refine ⟨⟨t₀, by simp [I, hrpos]⟩, ?_⟩
        have h1 : IsConnected (Metric.ball t₀.1 r) := (convex_ball t₀.1 r).isConnected (Metric.nonempty_ball.mpr hrpos)
        exact ((IsInducing.subtypeVal : IsInducing (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ)).isPreconnected_image (s := I)).mp
          (hI_img ▸ h1.isPreconnected)
      have hW_eq : W = (fun t : Set.Ioo (0 : ℝ) 1 => (Sum.inr (n₀, t) : X)) '' I := by
        ext x
        simp only [W, I, Set.mem_image, Set.mem_ofPred_eq]
        exact ⟨fun ⟨t, h1, h2⟩ => ⟨t, h2, h1.symm⟩, fun ⟨t, h2, h1⟩ => ⟨t, h1.symm, h2⟩⟩
      rw [hW_eq]
      exact hI_conn.image _ (continuous_inr_n n₀).continuousOn
    refine ⟨W, hW_open, hW_conn, ⟨t₀, rfl, by simp [hrpos]⟩, ?_⟩
    rintro _ ⟨t, rfl, hd⟩
    have : t ∈ (fun u : Set.Ioo (0 : ℝ) 1 => (Sum.inr (n₀, u) : X)) ⁻¹' U := by
      rw [← hVeq]; exact (hrsub hd).1
    exact this
  | inl q =>
    obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hU.1 q hxU
    have hexA : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧
        (ptA n ∈ Metric.ball q r → ∀ t : Set.Ioo (0 : ℝ) 1, t.1 < ε → Sum.inr (n, t) ∈ U) := by
      intro n
      by_cases h : ptA n ∈ Metric.ball q r
      · obtain ⟨δ, hδ, hδU⟩ := hU.2.2.1 n (hrsub h)
        exact ⟨δ, hδ, fun _ => hδU⟩
      · exact ⟨1, zero_lt_one, fun h' => False.elim (h h')⟩
    have hexB : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧
        (ptB n ∈ Metric.ball q r → ∀ t : Set.Ioo (0 : ℝ) 1, 1 - ε < t.1 → Sum.inr (n, t) ∈ U) := by
      intro n
      by_cases h : ptB n ∈ Metric.ball q r
      · obtain ⟨δ, hδ, hδU⟩ := hU.2.2.2 n (hrsub h)
        exact ⟨δ, hδ, fun _ => hδU⟩
      · exact ⟨1, zero_lt_one, fun h' => False.elim (h h')⟩
    choose εA hεA_pos hεA_U using hexA
    choose εB hεB_pos hεB_U using hexB
    refine ⟨nbhdInl q r εA εB, isOpen_nbhdInl q r εA εB hεA_pos hεB_pos,
      isConnected_nbhdInl q hrpos εA εB hεA_pos hεB_pos, Metric.mem_ball_self hrpos, ?_⟩
    intro y hy
    cases y with
    | inl p => exact hrsub hy
    | inr nt =>
      rcases hy with ⟨ha, ht⟩ | ⟨hb, ht⟩
      · exact hεA_U nt.1 ha nt.2 ht
      · exact hεB_U nt.1 hb nt.2 ht

-- Property 5: ConnectedSpace X and no cut points (∀ x, IsConnected {x}ᶜ)
private lemma isConnected_compl_pt_R2 (q : ℝ × ℝ) : IsConnected ({q}ᶜ : Set (ℝ × ℝ)) := by
  -- Every point p ≠ q connects to q + (1, 0) via a 1- or 2-segment polygonal path avoiding q!
  let base : ℝ × ℝ := (q.1 + 1, q.2)
  have hbase : base ∈ ({q}ᶜ : Set (ℝ × ℝ)) := by
    intro h; have := congrArg Prod.fst h; simp only [base] at this; linarith
  -- Any segment [u, v] in ℝ × ℝ avoiding q is connected
  have hseg : ∀ u v : ℝ × ℝ, (∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → (1 - s) • u + s • v ≠ q) →
      ∃ C : Set (ℝ × ℝ), IsConnected C ∧ C ⊆ {q}ᶜ ∧ u ∈ C ∧ v ∈ C := by
    intro u v havoid
    let γ : ℝ → ℝ × ℝ := fun s => (1 - s) • u + s • v
    have hcont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
    refine ⟨γ '' Set.Icc 0 1, (isConnected_Icc zero_le_one).image γ hcont.continuousOn, ?_, ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩; exact havoid s hs
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ]⟩
  -- Every p ≠ q connects to a point with p.2 ≠ q.2 (or directly to base)
  have hconn_to_base : ∀ p : ℝ × ℝ, p ≠ q →
      ∃ C : Set (ℝ × ℝ), IsConnected C ∧ C ⊆ {q}ᶜ ∧ p ∈ C ∧ base ∈ C := by
    intro p hp
    by_cases hy : p.2 ≠ q.2
    · -- Segment p → (base.1, p.2) has constant y = p.2 ≠ q.2, then (base.1, p.2) → base has constant x = q.1 + 1 ≠ q.1!
      let mid : ℝ × ℝ := (q.1 + 1, p.2)
      obtain ⟨C1, hC1, hC1sub, hp1, hm1⟩ := hseg p mid fun s _ h => by
        have h2 := congrArg Prod.snd h
        simp only [mid, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at h2
        apply hy; linarith
      obtain ⟨C2, hC2, hC2sub, hm2, hb2⟩ := hseg mid base fun s _ h => by
        have h1 := congrArg Prod.fst h
        simp only [mid, base, Prod.smul_fst, Prod.fst_add, smul_eq_mul] at h1
        linarith
      exact ⟨C1 ∪ C2, ⟨hC1.nonempty.mono Set.subset_union_left, hC1.isPreconnected.union' ⟨mid, hm1, hm2⟩ hC2.isPreconnected⟩,
        Set.union_subset hC1sub hC2sub, Or.inl hp1, Or.inr hb2⟩
    · push Not at hy
      have hx : p.1 ≠ q.1 := fun h => hp (Prod.ext h hy)
      -- Move vertically from p to (p.1, q.2 + 1), then horizontally to (q.1 + 1, q.2 + 1), then down to base!
      let m1 : ℝ × ℝ := (p.1, q.2 + 1)
      let m2 : ℝ × ℝ := (q.1 + 1, q.2 + 1)
      obtain ⟨C1, hC1, hC1sub, hp1, hm1⟩ := hseg p m1 fun s _ h => by
        have h1 := congrArg Prod.fst h
        simp only [m1, Prod.smul_fst, Prod.fst_add, smul_eq_mul] at h1
        apply hx; linarith
      obtain ⟨C2, hC2, hC2sub, hm1', hm2⟩ := hseg m1 m2 fun s _ h => by
        have h2 := congrArg Prod.snd h
        simp only [m1, m2, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at h2
        linarith
      obtain ⟨C3, hC3, hC3sub, hm2', hb3⟩ := hseg m2 base fun s _ h => by
        have h1 := congrArg Prod.fst h
        simp only [m2, base, Prod.smul_fst, Prod.fst_add, smul_eq_mul] at h1
        linarith
      have h12 : IsConnected (C1 ∪ C2) :=
        ⟨hC1.nonempty.mono Set.subset_union_left, hC1.isPreconnected.union' ⟨m1, hm1, hm1'⟩ hC2.isPreconnected⟩
      exact ⟨(C1 ∪ C2) ∪ C3,
        ⟨h12.nonempty.mono Set.subset_union_left, h12.isPreconnected.union' ⟨m2, Or.inr hm2, hm2'⟩ hC3.isPreconnected⟩,
        Set.union_subset (Set.union_subset hC1sub hC2sub) hC3sub, Or.inl (Or.inl hp1), Or.inr hb3⟩
  refine ⟨⟨base, hbase⟩, fun U V hU hV hsub ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩ => ?_⟩
  obtain ⟨Cx, hCx, hCxsub, hxCx, hbCx⟩ := hconn_to_base x hx
  obtain ⟨Cy, hCy, hCysub, hyCy, hbCy⟩ := hconn_to_base y hy
  have hU' := (hCx.isPreconnected.union' ⟨base, hbCx, hbCy⟩ hCy.isPreconnected) U V hU hV
    (Subset.trans (Set.union_subset hCxsub hCysub) hsub) ⟨x, Or.inl hxCx, hxU⟩ ⟨y, Or.inr hyCy, hyV⟩
  rcases hU' with ⟨z, hz, hzUV⟩
  exact ⟨z, (Set.union_subset hCxsub hCysub) hz, hzUV⟩

private lemma isConnected_attachA_range (n : ℕ) : IsConnected (Set.range (attachA n)) := by
  have hI : IsConnected (Set.univ : Set (Set.Ico (0 : ℝ) 1)) := by
    refine ⟨⟨⟨0, le_rfl, zero_lt_one⟩, trivial⟩, ?_⟩
    have h1 : IsConnected (Set.Ico (0 : ℝ) 1) := isConnected_Ico zero_lt_one
    have himg : Subtype.val '' (Set.univ : Set (Set.Ico (0 : ℝ) 1)) = Set.Ico (0 : ℝ) 1 := by
      ext u; simp
    exact ((IsInducing.subtypeVal : IsInducing (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ)).isPreconnected_image
      (s := Set.univ)).mp (himg.symm ▸ h1.isPreconnected)
  rw [← Set.image_univ]
  exact hI.image _ (continuous_attachA n).continuousOn

private lemma isConnected_attachB_range (n : ℕ) : IsConnected (Set.range (attachB n)) := by
  have hI : IsConnected (Set.univ : Set (Set.Ioc (0 : ℝ) 1)) := by
    refine ⟨⟨⟨1, zero_lt_one, le_rfl⟩, trivial⟩, ?_⟩
    have h1 : IsConnected (Set.Ioc (0 : ℝ) 1) := isConnected_Ioc zero_lt_one
    have himg : Subtype.val '' (Set.univ : Set (Set.Ioc (0 : ℝ) 1)) = Set.Ioc (0 : ℝ) 1 := by
      ext u; simp
    exact ((IsInducing.subtypeVal : IsInducing (Subtype.val : Set.Ioc (0 : ℝ) 1 → ℝ)).isPreconnected_image
      (s := Set.univ)).mp (himg.symm ▸ h1.isPreconnected)
  rw [← Set.image_univ]
  exact hI.image _ (continuous_attachB n).continuousOn

private lemma union_meeting_connected {S B : Set X} (hB : IsConnected B) (hBS : B ⊆ S)
    (hcover : ∀ x ∈ S, ∃ C : Set X, IsConnected C ∧ C ⊆ S ∧ x ∈ C ∧ (C ∩ B).Nonempty) :
    IsConnected S := by
  refine ⟨hB.nonempty.mono hBS, fun U V hU hV hsub ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩ => ?_⟩
  obtain ⟨Cx, hCx, hCxsub, hxCx, ⟨bx, hbxCx, hbxB⟩⟩ := hcover x hx
  obtain ⟨Cy, hCy, hCysub, hyCy, ⟨by_, hbyCy, hbyB⟩⟩ := hcover y hy
  have h1 : IsPreconnected ((Cx ∪ B) ∪ Cy) :=
    (hCx.isPreconnected.union' ⟨bx, hbxCx, hbxB⟩ hB.isPreconnected).union' ⟨by_, Or.inr hbyB, hbyCy⟩ hCy.isPreconnected
  have hsub' : (Cx ∪ B) ∪ Cy ⊆ S := Set.union_subset (Set.union_subset hCxsub hBS) hCysub
  obtain ⟨z, hz, hzUV⟩ := h1 U V hU hV (Subset.trans hsub' hsub)
    ⟨x, Or.inl (Or.inl hxCx), hxU⟩ ⟨y, Or.inr hyCy, hyV⟩
  exact ⟨z, hsub' hz, hzUV⟩

private instance instConnectedX : ConnectedSpace X := by
  rw [connectedSpace_iff_univ]
  let B : Set X := Set.range Sum.inl
  have hB : IsConnected B := by
    dsimp only [B]; rw [← Set.image_univ]
    exact isConnected_univ.image _ continuous_inl.continuousOn
  refine union_meeting_connected hB (Set.subset_univ _) fun x _ => ?_
  cases x with
  | inl p => exact ⟨B, hB, Set.subset_univ _, ⟨p, rfl⟩, ⟨Sum.inl p, ⟨p, rfl⟩, ⟨p, rfl⟩⟩⟩
  | inr nt =>
    rcases nt with ⟨n, t⟩
    refine ⟨Set.range (attachA n), isConnected_attachA_range n, Set.subset_univ _,
      ⟨⟨t.1, t.2.1.le, t.2.2⟩, by simp [attachA, t.2.1]⟩,
      ⟨Sum.inl (ptA n), ⟨⟨0, le_rfl, zero_lt_one⟩, by simp [attachA]⟩, ⟨ptA n, rfl⟩⟩⟩

private lemma no_cut_points (x : X) : IsConnected ({x}ᶜ : Set X) := by
  cases x with
  | inl q =>
    let B : Set X := Sum.inl '' ({q}ᶜ : Set (ℝ × ℝ))
    have hB : IsConnected B := (isConnected_compl_pt_R2 q).image _ continuous_inl.continuousOn
    have hBsub : B ⊆ {Sum.inl q}ᶜ := by
      rintro _ ⟨p, hp, rfl⟩ h; exact hp (Sum.inl.inj h)
    refine union_meeting_connected hB hBsub fun y hy => ?_
    cases y with
    | inl p =>
      have hp : p ∈ ({q}ᶜ : Set (ℝ × ℝ)) := fun h => hy (by rw [Set.mem_singleton_iff.mp h]; rfl)
      exact ⟨B, hB, hBsub, ⟨p, hp, rfl⟩, ⟨Sum.inl p, ⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩⟩
    | inr nt =>
      rcases nt with ⟨n, t⟩
      by_cases hA : ptA n ≠ q
      · refine ⟨Set.range (attachA n), isConnected_attachA_range n, ?_,
          ⟨⟨t.1, t.2.1.le, t.2.2⟩, by simp [attachA, t.2.1]⟩,
          ⟨Sum.inl (ptA n), ⟨⟨0, le_rfl, zero_lt_one⟩, by simp [attachA]⟩, ⟨ptA n, hA, rfl⟩⟩⟩
        rintro _ ⟨s, rfl⟩ h
        dsimp only [attachA] at h
        split_ifs at h
        · exact Sum.inr_ne_inl h
        · exact hA (Sum.inl.inj h)
      · push Not at hA
        have hBne : ptB n ≠ q := hA ▸ (ptA_ne_ptB n).symm
        refine ⟨Set.range (attachB n), isConnected_attachB_range n, ?_,
          ⟨⟨t.1, t.2.1, t.2.2.le⟩, by simp [attachB, t.2.2]⟩,
          ⟨Sum.inl (ptB n), ⟨⟨1, zero_lt_one, le_rfl⟩, by simp [attachB]⟩, ⟨ptB n, hBne, rfl⟩⟩⟩
        rintro _ ⟨s, rfl⟩ h
        dsimp only [attachB] at h
        split_ifs at h
        · exact Sum.inr_ne_inl h
        · exact hBne (Sum.inl.inj h)
  | inr nt₀ =>
    rcases nt₀ with ⟨n₀, t₀⟩
    let B : Set X := Set.range Sum.inl
    have hB : IsConnected B := by
      dsimp only [B]; rw [← Set.image_univ]; exact isConnected_univ.image _ continuous_inl.continuousOn
    have hBsub : B ⊆ {Sum.inr (n₀, t₀)}ᶜ := by
      rintro _ ⟨p, rfl⟩ h; exact Sum.inl_ne_inr h
    refine union_meeting_connected hB hBsub fun y hy => ?_
    cases y with
    | inl p => exact ⟨B, hB, hBsub, ⟨p, rfl⟩, ⟨Sum.inl p, ⟨p, rfl⟩, ⟨p, rfl⟩⟩⟩
    | inr nt =>
      rcases nt with ⟨n, t⟩
      by_cases hn : n ≠ n₀
      · refine ⟨Set.range (attachA n), isConnected_attachA_range n, ?_,
          ⟨⟨t.1, t.2.1.le, t.2.2⟩, by simp [attachA, t.2.1]⟩,
          ⟨Sum.inl (ptA n), ⟨⟨0, le_rfl, zero_lt_one⟩, by simp [attachA]⟩, ⟨ptA n, rfl⟩⟩⟩
        rintro _ ⟨s, rfl⟩ h
        dsimp only [attachA] at h
        split_ifs at h
        · exact hn (Prod.mk.inj (Sum.inr.inj h)).1
        · exact Sum.inl_ne_inr h
      · push Not at hn; subst hn
        have htne : t.1 ≠ t₀.1 := fun h => hy (by congr 2; exact Subtype.ext h)
        rcases lt_or_gt_of_ne htne with hlt | hgt
        · -- t < t₀: connect to inl (ptA n) via attachA n on [0, t.1]
          let I : Set (Set.Ico (0 : ℝ) 1) := {s | s.1 ≤ t.1}
          have hI_conn : IsConnected I := by
            have hsub : Subtype.val '' I = Set.Icc (0 : ℝ) t.1 := by
              ext u; simp only [Set.mem_image, I, Set.mem_Icc, Subtype.exists, Set.mem_Ico]
              constructor
              · rintro ⟨u, ⟨h0, _⟩, hle, rfl⟩; exact ⟨h0, hle⟩
              · rintro ⟨h0, hle⟩; exact ⟨u, ⟨h0, lt_of_le_of_lt hle t.2.2⟩, hle, rfl⟩
            refine ⟨⟨⟨0, le_rfl, zero_lt_one⟩, t.2.1.le⟩, ?_⟩
            exact ((IsInducing.subtypeVal : IsInducing (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ)).isPreconnected_image
              (s := I)).mp (hsub ▸ (isConnected_Icc t.2.1.le).isPreconnected)
          refine ⟨attachA n '' I, hI_conn.image _ (continuous_attachA n).continuousOn, ?_,
            ⟨⟨t.1, t.2.1.le, t.2.2⟩, show t.1 ≤ t.1 from le_rfl, by simp [attachA, t.2.1]⟩,
            ⟨Sum.inl (ptA n), ⟨⟨0, le_rfl, zero_lt_one⟩, t.2.1.le, by simp [attachA]⟩, ⟨ptA n, rfl⟩⟩⟩
          rintro _ ⟨s, hs, rfl⟩ h
          dsimp only [attachA] at h
          split_ifs at h
          · have hst := (Prod.mk.inj (Sum.inr.inj h)).2
            have hval := congrArg Subtype.val hst
            have hs' : s.1 ≤ t.1 := hs
            dsimp only at hval; linarith
          · exact Sum.inl_ne_inr h
        · -- t > t₀: connect to inl (ptB n) via attachB n on [t.1, 1]
          let I : Set (Set.Ioc (0 : ℝ) 1) := {s | t.1 ≤ s.1}
          have hI_conn : IsConnected I := by
            have hsub : Subtype.val '' I = Set.Icc t.1 1 := by
              ext u; simp only [Set.mem_image, I, Set.mem_Icc, Subtype.exists, Set.mem_Ioc]
              constructor
              · rintro ⟨u, ⟨_, h1⟩, hle, rfl⟩; exact ⟨hle, h1⟩
              · rintro ⟨hle, h1⟩; exact ⟨u, ⟨lt_of_lt_of_le t.2.1 hle, h1⟩, hle, rfl⟩
            refine ⟨⟨⟨1, zero_lt_one, le_rfl⟩, t.2.2.le⟩, ?_⟩
            exact ((IsInducing.subtypeVal : IsInducing (Subtype.val : Set.Ioc (0 : ℝ) 1 → ℝ)).isPreconnected_image
              (s := I)).mp (hsub ▸ (isConnected_Icc t.2.2.le).isPreconnected)
          refine ⟨attachB n '' I, hI_conn.image _ (continuous_attachB n).continuousOn, ?_,
            ⟨⟨t.1, t.2.1, t.2.2.le⟩, show t.1 ≤ t.1 from le_rfl, by simp [attachB, t.2.2]⟩,
            ⟨Sum.inl (ptB n), ⟨⟨1, zero_lt_one, le_rfl⟩, t.2.2.le, by simp [attachB]⟩, ⟨ptB n, rfl⟩⟩⟩
          rintro _ ⟨s, hs, rfl⟩ h
          dsimp only [attachB] at h
          split_ifs at h
          · have hst := (Prod.mk.inj (Sum.inr.inj h)).2
            have hval := congrArg Subtype.val hst
            have hs' : t.1 ≤ s.1 := hs
            dsimp only at hval; linarith
          · exact Sum.inl_ne_inr h

-- Property 6: No basis of connected open sets with connected complements
private lemma no_good_basis :
    ¬ ∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧
        ∀ U ∈ B, IsPreconnected U ∧ IsPreconnected Uᶜ := by
  rintro ⟨B, hB, hBconn⟩
  let mid : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let V : Set X := {x | ∀ n : ℕ, x ≠ Sum.inr (n, mid)}
  have hV_open : IsOpen V := by
    refine ⟨by convert isOpen_univ; ext p; simp [V], ?_, ?_, ?_⟩
    · intro n
      have heq : (fun t : Set.Ioo (0 : ℝ) 1 => (Sum.inr (n, t) : X)) ⁻¹' V = {mid}ᶜ := by
        ext t; simp [V]
      rw [heq]; exact isOpen_compl_singleton
    · intro n _
      refine ⟨1 / 2, by norm_num, fun t ht m h => ?_⟩
      have := (Prod.mk.inj (Sum.inr.inj h)).2
      have hval := congrArg Subtype.val this
      simp only [mid] at hval; linarith
    · intro n _
      refine ⟨1 / 2, by norm_num, fun t ht m h => ?_⟩
      have := (Prod.mk.inj (Sum.inr.inj h)).2
      have hval := congrArg Subtype.val this
      simp only [mid] at hval; linarith
  have h0V : Sum.inl (0, 0) ∈ V := fun _ h => Sum.inl_ne_inr h
  obtain ⟨U, hUB, h0U, hUV⟩ := hB.exists_subset_of_mem_open h0V hV_open
  have hU_open : IsOpen U := hB.isOpen hUB
  -- Since (0, 0) ∈ inl⁻¹ U (open in ℝ²), pick N large enough that ptA N, ptB N ∈ inl⁻¹ U
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hU_open.1 (0, 0) h0U
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
  have hNr : 1 / ((N : ℝ) + 1) < r := by
    have h1 : 1 / r < (N : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hrpos).mp h1
    linarith
  have haU : Sum.inl (ptA N) ∈ U := by
    apply hrsub
    simp only [Metric.mem_ball, Prod.dist_eq, ptA, Real.dist_eq, sub_zero, abs_zero]
    rw [max_eq_left (abs_nonneg _), abs_of_pos (by positivity)]
    exact hNr
  have hbU : Sum.inl (ptB N) ∈ U := by
    apply hrsub
    simp only [Metric.mem_ball, Prod.dist_eq, ptB, Real.dist_eq, sub_zero]
    rw [max_self, abs_of_pos (by positivity)]
    exact hNr
  -- Separate Uᶜ into O₁ = I_N and O₂ = (ℝ² \ {ptA N, ptB N}) ∪ ⋃_{m ≠ N} I_m
  let O₁ : Set X := {x | ∃ t : Set.Ioo (0 : ℝ) 1, x = Sum.inr (N, t)}
  let O₂ : Set X := {x | match x with
    | Sum.inl p => p ≠ ptA N ∧ p ≠ ptB N
    | Sum.inr (m, _) => m ≠ N}
  have hO₁_open : IsOpen O₁ := by
    refine ⟨by convert isOpen_empty; ext p; simp [O₁], ?_, ?_, ?_⟩
    · intro n
      by_cases hn : n = N
      · subst hn; convert isOpen_univ; ext t; simp only [O₁, Set.mem_preimage, Set.mem_univ, iff_true]; exact ⟨t, rfl⟩
      · convert isOpen_empty; ext t; simp [O₁, hn]
    · intro n hn; simp [O₁] at hn
    · intro n hn; simp [O₁] at hn
  have hO₂_open : IsOpen O₂ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have heq : Sum.inl ⁻¹' O₂ = ({ptA N}ᶜ : Set (ℝ × ℝ)) ∩ {ptB N}ᶜ := by ext p; simp [O₂]
      rw [heq]; exact isOpen_compl_singleton.inter isOpen_compl_singleton
    · intro n
      by_cases hn : n = N
      · subst hn; convert isOpen_empty; ext t; simp [O₂]
      · convert isOpen_univ; ext t; simp [O₂, hn]
    · intro n hn
      have hne : n ≠ N := fun h => by subst h; exact hn.1 rfl
      exact ⟨1, zero_lt_one, fun _ _ => hne⟩
    · intro n hn
      have hne : n ≠ N := fun h => by subst h; exact hn.2 rfl
      exact ⟨1, zero_lt_one, fun _ _ => hne⟩
  have hsub : Uᶜ ⊆ O₁ ∪ O₂ := by
    intro x hx
    cases x with
    | inl p =>
      right
      exact ⟨fun h => hx (h ▸ haU), fun h => hx (h ▸ hbU)⟩
    | inr nt =>
      by_cases hn : nt.1 = N
      · left; exact ⟨nt.2, by rw [← hn]⟩
      · right; exact hn
  have hne1 : (Uᶜ ∩ O₁).Nonempty :=
    ⟨Sum.inr (N, mid), fun h => (hUV h) N rfl, ⟨mid, rfl⟩⟩
  have hne2 : (Uᶜ ∩ O₂).Nonempty :=
    ⟨Sum.inr (N + 1, mid), fun h => (hUV h) (N + 1) rfl, Nat.succ_ne_self N⟩
  obtain ⟨z, _, hz1, hz2⟩ := (hBconn U hUB).2 O₁ O₂ hO₁_open hO₂_open hsub hne1 hne2
  rcases hz1 with ⟨t, rfl⟩
  exact hz2 rfl

end OMA.S_mo_168954.Proof

theorem OMA.solution : type_of% @OMA.S_mo_168954.main := by
  intro hall
  exact OMA.S_mo_168954.Proof.no_good_basis
    (hall OMA.S_mo_168954.Proof.X OMA.S_mo_168954.Proof.no_cut_points)
