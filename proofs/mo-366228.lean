import OMAStatements.S_mo_366228

open scoped BigOperators ENNReal
open MeasureTheory Set OMA.S_mo_366228

noncomputable section

variable {lam : ℝ} {Ω : Type*} [MeasurableSpace Ω]

private theorem fiber_eq (m : SwitchingWalk lam Ω) (n : ℕ) (d : ℝ) (a : Data n) :
    {ω | encode m.walk m.sign m.flips n d ω = a} =
      {ω | (∀ i : Fin n, m.walk (grid d i) ω = a.1 i) ∧
        ∀ z : sites a.1, m.sign z ω = (a.2 z).1 ∧
          ∀ i : Fin n, m.flips z (grid d i) ω = (a.2 z).2 i} := by
  ext ω
  change encode m.walk m.sign m.flips n d ω = a ↔ _
  constructor
  · rintro rfl
    simp [encode]
  · rcases a with ⟨a, b⟩
    rintro ⟨hw, hb⟩
    have he : (fun i : Fin n => m.walk (grid d i) ω) = a := funext hw
    subst a
    have he' : (fun z : sites (fun i : Fin n => m.walk (grid d i) ω) =>
        (m.sign z ω, fun i : Fin n => m.flips z (grid d i) ω)) = b := by
      funext z
      exact Prod.ext (hb z).1 (funext (hb z).2)
    unfold encode
    rw [he']

private theorem fiber_measurable (m : SwitchingWalk lam Ω) (n : ℕ) (d : ℝ) (a : Data n) :
    MeasurableSet {ω | encode m.walk m.sign m.flips n d ω = a} := by
  rw [fiber_eq]
  have he : {ω | (∀ i : Fin n, m.walk (grid d i) ω = a.1 i) ∧
      ∀ z : sites a.1, m.sign z ω = (a.2 z).1 ∧
        ∀ i : Fin n, m.flips z (grid d i) ω = (a.2 z).2 i} =
    (⋂ i : Fin n, {ω | m.walk (grid d i) ω = a.1 i}) ∩
      ⋂ z : sites a.1, {ω | m.sign z ω = (a.2 z).1} ∩
        ⋂ i : Fin n, {ω | m.flips z (grid d i) ω = (a.2 z).2 i} := by
    ext ω
    simp
  rw [he]
  exact (MeasurableSet.iInter fun i => m.walk_measurable _ (measurableSet_singleton _)).inter
    (MeasurableSet.iInter fun z => (m.sign_measurable _ (measurableSet_singleton _)).inter
      (MeasurableSet.iInter fun i => m.flips_measurable _ _ (measurableSet_singleton _)))

private def liveOn (m : SwitchingWalk lam Ω) (n : ℕ) (d : ℝ) : Set Ω :=
  {ω | ∀ i : Fin n, ¬ different m.walk m.sign m.flips (grid d i) ω}

private def atom (m : SwitchingWalk lam Ω) (n : ℕ) (d : ℝ) (a : Data n) : Set Ω :=
  if survives a then {ω | encode m.walk m.sign m.flips n d ω = a} else ∅

private theorem liveOn_union (m : SwitchingWalk lam Ω) (n : ℕ) (d : ℝ) :
    liveOn m n d = ⋃ a : Data n, atom m n d a := by
  classical
  ext ω
  rw [Set.mem_iUnion]
  change (∀ i : Fin n, ¬ different m.walk m.sign m.flips (grid d i) ω) ↔ _
  have he : survives (encode m.walk m.sign m.flips n d ω) ↔
      ∀ i : Fin n, ¬ different m.walk m.sign m.flips (grid d i) ω := by
    simp [survives, different, encode, sampleSite, startSite, position, positionAt]
  constructor
  · intro hw
    exact ⟨encode m.walk m.sign m.flips n d ω, by simp [atom, he.mpr hw]⟩
  · rintro ⟨a, ha⟩
    by_cases hs : survives a
    · simp only [atom, if_pos hs, mem_ofPred_eq] at ha
      exact he.mp (ha ▸ hs)
    · simp [atom, hs] at ha

private theorem atom_measurable (m : SwitchingWalk lam Ω) (n : ℕ) (d : ℝ) (a : Data n) :
    MeasurableSet (atom m n d a) := by
  classical
  unfold atom
  split
  · exact fiber_measurable m n d a
  · exact MeasurableSet.empty

private theorem liveOn_measurable (m : SwitchingWalk lam Ω) (n : ℕ) (d : ℝ) :
    MeasurableSet (liveOn m n d) := by
  rw [liveOn_union]
  exact MeasurableSet.iUnion (atom_measurable m n d)

private theorem liveOn_mass (m : SwitchingWalk lam Ω) (n : ℕ) (d : ℝ) (hd : 0 < d) :
    m.μ (liveOn m n d) = gridSurvival lam d n := by
  classical
  rw [liveOn_union, measure_iUnion, gridSurvival]
  · congr 1
    funext a
    by_cases hs : survives a
    · simp only [atom, if_pos hs, fiber_eq]
      exact m.joint_counts n d hd a.1 (sites a.1) a.2
    · simp [atom, hs]
  · intro a b hab
    change Disjoint (atom m n d a) (atom m n d b)
    rw [Set.disjoint_left]
    intro ω ha hb
    by_cases h₁ : survives a <;> by_cases h₂ : survives b <;>
      simp [atom, h₁, h₂] at ha hb
    exact hab (ha.symm.trans hb)
  · exact atom_measurable m n d

private theorem different_right (m : SwitchingWalk lam Ω) (ω : Ω) (s : ℝ)
    (hs : 0 ≤ s) (hb : different m.walk m.sign m.flips s ω) :
    ∃ e > 0, ∀ u ∈ Ico s (s + e), different m.walk m.sign m.flips u ω := by
  obtain ⟨e, he, hw⟩ := m.walk_right ω s hs
  obtain ⟨f, hf, hc⟩ := m.flips_right (positionAt m.walk s ω) ω s hs
  refine ⟨min e f, lt_min he hf, ?_⟩
  intro u hu
  have hpos : positionAt m.walk u ω = positionAt m.walk s ω := by
    unfold positionAt
    rw [hw u ⟨hu.1, hu.2.trans_le (add_le_add_right (min_le_left e f) s)⟩]
  simpa only [different, hpos, hc u
    ⟨hu.1, hu.2.trans_le (add_le_add_right (min_le_right e f) s)⟩] using hb

private theorem pow_nat_le (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

private theorem dense_grid {s u t : ℝ} (hs : 0 ≤ s) (hsu : s < u) (hut : u ≤ t) :
    ∃ n : ℕ, ∃ i : Fin (2 ^ n - 1), s < grid (mesh t n) i ∧ grid (mesh t n) i < u := by
  have ht : 0 < t := lt_of_le_of_lt hs (hsu.trans_le hut)
  obtain ⟨n, hn⟩ := exists_nat_gt (t / (u - s))
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hnp : (n : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (Nat.le_succ n).trans (pow_nat_le n)
  have hd : 0 < mesh t n := div_pos ht hp
  have hsmall : mesh t n < u - s := by
    unfold mesh
    have hlt := hn.trans_le hnp
    have he := (div_lt_iff₀ (sub_pos.mpr hsu)).mp hlt
    exact (div_lt_iff₀ hp).mpr (by simpa [mul_comm] using he)
  let k : ℕ := ⌊s / mesh t n⌋₊
  have h₁ : (k : ℝ) * mesh t n ≤ s :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hs hd.le))
  have h₂ : s < ((k : ℝ) + 1) * mesh t n :=
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have h₃ : ((k : ℝ) + 1) * mesh t n < u := by nlinarith
  have h₄ : ((k : ℝ) + 1) < 2 ^ n := by
    apply (lt_of_mul_lt_mul_right _ hd.le)
    calc
      ((k : ℝ) + 1) * mesh t n < u := h₃
      _ ≤ t := hut
      _ = (2 : ℝ) ^ n * mesh t n := by unfold mesh; field_simp
  have hk : k + 1 < 2 ^ n := by exact_mod_cast h₄
  exact ⟨n, ⟨k, by omega⟩, by simpa [grid] using h₂, by simpa [grid] using h₃⟩

private def layer (m : SwitchingWalk lam Ω) (t : ℝ) (n : ℕ) : Set Ω :=
  liveOn m (2 ^ n - 1) (mesh t n)

private theorem grid_bounds {t : ℝ} (ht : 0 < t) {n : ℕ} (i : Fin (2 ^ n - 1)) :
    0 < grid (mesh t n) i ∧ grid (mesh t n) i < t := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hi : i.val + 1 < (2 : ℕ) ^ n := by
    have := i.isLt
    omega
  have hic : ((i.val + 1 : ℕ) : ℝ) < 2 ^ n := by exact_mod_cast hi
  constructor
  · unfold grid mesh
    positivity
  · unfold grid mesh
    calc
      _ < (2 : ℝ) ^ n * (t / 2 ^ n) := mul_lt_mul_of_pos_right hic (div_pos ht hp)
      _ = t := by field_simp

private theorem layer_antitone (m : SwitchingWalk lam Ω) (t : ℝ) :
    Antitone (layer m t) := by
  apply antitone_nat_of_succ_le
  intro n ω hω i
  have hi : i.val + 1 < (2 : ℕ) ^ n := by
    have := i.isLt
    omega
  let j : Fin (2 ^ (n + 1) - 1) := ⟨2 * i.val + 1, by rw [pow_succ]; omega⟩
  have hj : grid (mesh t (n + 1)) j = grid (mesh t n) i := by
    simp only [grid, mesh, j, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, pow_succ]
    ring
  have hh := hω j
  rwa [hj] at hh

private theorem layer_event (m : SwitchingWalk lam Ω) (t : ℝ) (ht : 0 < t) :
    {ω | ENNReal.ofReal t ≤ firstEncounter m ω} = ⋂ n, layer m t n := by
  ext ω
  simp only [mem_ofPred_eq, mem_iInter, firstEncounter, le_iInf_iff]
  constructor
  · intro h n i hb
    obtain ⟨hpos, hlt⟩ := grid_bounds ht i
    exact (not_le_of_gt hlt) ((ENNReal.ofReal_le_ofReal_iff hpos.le).mp
      (h ⟨_, hpos, hb⟩))
  · intro h ⟨s, hs, hb⟩
    apply ENNReal.ofReal_le_ofReal
    by_contra! hst
    obtain ⟨e, he, hright⟩ := different_right m ω s hs.le hb
    obtain ⟨n, i, hlo, hhi⟩ := dense_grid hs.le
      (lt_min hst (by linarith : s < s + e)) (min_le_left t (s + e))
    exact h n i (hright _ ⟨hlo.le, hhi.trans_le (min_le_right _ _)⟩)

private theorem encounter_measurable (m : SwitchingWalk lam Ω) :
    Measurable (firstEncounter m) := by
  apply measurable_of_Iio
  intro a
  have h : (firstEncounter m) ⁻¹' Iio a =
      ⋃ q : ℚ, if 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < a then
        (⋂ n, layer m q n)ᶜ else ∅ := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_iUnion]
    constructor
    · intro hw
      rw [firstEncounter, iInf_lt_iff] at hw
      obtain ⟨⟨s, hs, hb⟩, hs'⟩ := hw
      obtain ⟨r, hr, hra⟩ : ∃ r : ℝ, s < r ∧ ENNReal.ofReal r < a := by
        by_cases ha : a = ∞
        · exact ⟨s + 1, by linarith, by simp [ha]⟩
        · have han : 0 < a := zero_le.trans_lt hs'
          have har := ENNReal.toReal_pos han.ne' ha
          have hat : s < a.toReal := (ENNReal.ofReal_lt_ofReal_iff har).mp
            (hs'.trans_eq (ENNReal.ofReal_toReal ha).symm)
          refine ⟨(s + a.toReal) / 2, by linarith, ?_⟩
          exact ((ENNReal.ofReal_lt_ofReal_iff har).mpr (by linarith)).trans_eq
            (ENNReal.ofReal_toReal ha)
      obtain ⟨q, hsq, hqr⟩ := exists_rat_btwn hr
      have hq : 0 < (q : ℝ) := hs.trans hsq
      refine ⟨q, ?_⟩
      rw [if_pos ⟨hq, (ENNReal.ofReal_le_ofReal hqr.le).trans_lt hra⟩, ← layer_event m q hq]
      change ¬ ENNReal.ofReal (q : ℝ) ≤ firstEncounter m ω
      intro hh
      have hle : firstEncounter m ω ≤ ENNReal.ofReal s :=
        iInf_le (fun p : {p : ℝ // 0 < p ∧ different m.walk m.sign m.flips p ω} =>
          ENNReal.ofReal p.val) ⟨s, hs, hb⟩
      exact (not_le_of_gt hsq) ((ENNReal.ofReal_le_ofReal_iff hs.le).mp (hh.trans hle))
    · rintro ⟨q, hq⟩
      split_ifs at hq with hc
      · obtain ⟨hpos, hlt⟩ := hc
        rw [← layer_event m q hpos] at hq
        change ¬ ENNReal.ofReal (q : ℝ) ≤ firstEncounter m ω at hq
        exact (lt_of_not_ge hq).trans hlt
      · exact False.elim hq
  rw [h]
  refine MeasurableSet.iUnion fun q => ?_
  split_ifs
  · exact (MeasurableSet.iInter fun n => liveOn_measurable m _ _).compl
  · exact MeasurableSet.empty

private theorem tail_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f ω ∂μ) = ∫⁻ t in Ioi (0 : ℝ), μ {ω | ENNReal.ofReal t ≤ f ω} := by
  let A : Set (Ω × ℝ) := {p | ENNReal.ofReal p.2 ≤ f p.1}
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  have hA : MeasurableSet A :=
    measurableSet_le measurable_snd.ennreal_ofReal (hf.comp measurable_fst)
  calc
    _ = ∫⁻ ω, ∫⁻ t, A.indicator 1 (ω, t) ∂ν ∂μ := by
      apply lintegral_congr
      intro ω
      let B : Set ℝ := {t | ENNReal.ofReal t ≤ f ω}
      have hB : MeasurableSet B :=
        measurableSet_le measurable_id.ennreal_ofReal measurable_const
      have hh : (∫⁻ t, A.indicator 1 (ω, t) ∂ν) = ν B := lintegral_indicator_one hB
      rw [hh, show ν B = volume (B ∩ Ioi (0 : ℝ)) from Measure.restrict_apply hB]
      by_cases h : f ω = ∞
      · simp [B, h, Real.volume_Ioi]
      · have hEq : B ∩ Ioi (0 : ℝ) = Ioc 0 (f ω).toReal := by
          ext t
          change ENNReal.ofReal t ≤ f ω ∧ 0 < t ↔ 0 < t ∧ t ≤ (f ω).toReal
          rw [and_comm, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal h]
        rw [hEq, Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal h]
    _ = ∫⁻ t, ∫⁻ ω, A.indicator 1 (ω, t) ∂μ ∂ν :=
      lintegral_lintegral_swap ((measurable_const.indicator hA).aemeasurable)
    _ = _ := by
      apply lintegral_congr
      intro t
      have hm : MeasurableSet {ω | ENNReal.ofReal t ≤ f ω} :=
        measurableSet_le measurable_const hf
      exact lintegral_indicator_one hm

private theorem survival_formula (m : SwitchingWalk lam Ω) (t : ℝ) (ht : 0 < t) :
    m.μ {ω | ENNReal.ofReal t ≤ firstEncounter m ω} =
      ⨅ n : ℕ, gridSurvival lam (mesh t n) (2 ^ n - 1) := by
  have := m.probability
  rw [layer_event m t ht]
  have hmass : ∀ n : ℕ, m.μ (layer m t n) =
      gridSurvival lam (mesh t n) (2 ^ n - 1) := fun n =>
    liveOn_mass m _ _ (div_pos ht (by positivity))
  simp only [← hmass]
  have hmeas : ∀ n, MeasurableSet (layer m t n) := fun n => liveOn_measurable m _ _
  have hanti := layer_antitone m t
  apply tendsto_nhds_unique (l := Filter.atTop) (f := fun n : ℕ => m.μ (layer m t n))
  · exact tendsto_measure_iInter_atTop (fun n => (hmeas n).nullMeasurableSet)
      hanti ⟨0, measure_ne_top _ _⟩
  · exact tendsto_atTop_iInf (fun i j hij => measure_mono (hanti hij))

theorem OMA.solution : type_of% @OMA.S_mo_366228.main := by
  intro lam hlam Ω inst m
  refine ⟨survival_formula m, ?_⟩
  have := m.probability
  rw [tail_integral m.μ (encounter_measurable m), answer]
  exact setLIntegral_congr_fun measurableSet_Ioi (survival_formula m)
