import OMAStatements.S_mo_156193
import Mathlib

/-!
# Visibility and ray-survival reduction for MO 156193

Reduction `mo-156193.R4` of `OMA.S_mo_156193.main`: the conjectured `O(1 / k)` upper bound
on the conditional extension probability of a random noncrossing polygonal path in `[0, 1]^2`.

Credit: @emirhanbakir
Acknowledgment: the compact-window measurability technique for open-segment disjointness
builds on `@DoyeonKim3604` (desk note 2412568).

## Unconditional results proved here

1. `measurable_noncrossing`: the noncrossing event `{x | Noncrossing x}` is measurable for
   every `n`.
2. `simpleProbability_pos`: `0 < simpleProbability n` via a vertical-strip lower bound
   `1 ≤ (n + 1) ^ (n + 1) * simpleProbability n`.
3. `simpleProbability_succ_eq_lintegral_visibility`: exact Fubini representation expressing
   `simpleProbability (n + 1)` as the integral of `visibilityArea` over `Noncrossing`.
4. `uniformSquare_le_rayLintegral`: 4-quadrant `L∞`-polar bound relating the `uniformSquare`
   measure of any measurable set to a radial integral of 1D ray survival lengths (using only
   1D Fubini, translation, and Lebesgue scaling, without trigonometry).
5. `extendProbability_succ_le_rayIntegral` and `raySurvival_antitone`: the conditional
   extension probability is bounded by `8 * ∫ r ∈ (0, 1], r * raySurvival n r`, and
   `raySurvival n r` is antitone in `r > 0`.
6. Unconditional microscopic bound `4 / (n + 1)` on the ball `0 < r ≤ (n + 1) ^ (-1/2)`.

## Remaining hypotheses

Splitting the remaining radial integral `(r₀, 1]` at the intermediate scale
`r₁ = (n + 1) ^ (-1/4)` gives two independent ray-blocking hypotheses:

- `H1`: mesoscopic cubic ray-survival decay `raySurvival n r ≤ C₁ / (r * √(n + 1)) ^ 3` on
  `(n + 1) ^ (-1/2) ≤ r ≤ (n + 1) ^ (-1/4)`.
- `H2`: macroscopic ray-survival tail `raySurvival n ((n + 1) ^ (-1/4)) ≤ C₂ / (n + 1)`.
-/

namespace OMA.R_mo_156193_R4

open OMA.S_mo_156193 MeasureTheory Set

/-- Product measure of `n + 1` i.i.d. uniform points in `[0, 1]^2`. -/
private noncomputable def pathMeasure (n : ℕ) : Measure (Fin (n + 1) → Plane) :=
  Measure.pi fun _ : Fin (n + 1) => uniformSquare

/-- Points in the plane visible from the last vertex `x (Fin.last n)` of an `n`-edge path
without crossing any open edge of `x`. -/
private def visibleRegion {n : ℕ} (x : Fin (n + 1) → Plane) : Set Plane :=
  {y : Plane | ∀ i : Fin n,
    Disjoint (openSegment ℝ (x (Fin.last n)) y)
      (openSegment ℝ (x i.castSucc) (x i.succ))}

/-- The four unit-`L∞` perimeter directions parametrized by `s : Fin 4` and `u ∈ [-1, 1]`. -/
private def rayDir (s : Fin 4) (u : ℝ) : Plane :=
  match s with
  | ⟨0, _⟩ => ![1, u]
  | ⟨1, _⟩ => ![-1, u]
  | ⟨2, _⟩ => ![u, 1]
  | ⟨3, _⟩ => ![u, -1]

/-- The ray segment from `x (Fin.last n)` in `L∞`-direction `(s, u)` of `L∞`-length `r`
misses every open edge of the `n`-edge path `x`. -/
private def rayFree {n : ℕ} (x : Fin (n + 1) → Plane) (s : Fin 4) (r u : ℝ) : Prop :=
  ∀ i : Fin n,
    Disjoint (openSegment ℝ (x (Fin.last n)) (x (Fin.last n) + r • rayDir s u))
      (openSegment ℝ (x i.castSucc) (x i.succ))

/-- Conditional probability that a uniform `L∞`-perimeter direction from the endpoint of a
random noncrossing `n`-edge path avoids all `n` edges up to `L∞`-distance `r`. -/
private noncomputable def raySurvival (n : ℕ) (r : ℝ) : ℝ :=
  (8 * simpleProbability n)⁻¹ *
    ∫ x in {x : Fin (n + 1) → Plane | Noncrossing x},
      (∑ s : Fin 4, (volume : Measure ℝ).real {u ∈ Icc (-1 : ℝ) 1 | rayFree x s r u})
      ∂(pathMeasure n)

/-! ### Measure-theoretic preliminaries -/

private lemma isProbabilityMeasure_restrict_Icc01 :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private lemma isProbabilityMeasure_uniformSquare :
    IsProbabilityMeasure uniformSquare := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_restrict_Icc01
  unfold uniformSquare
  infer_instance

private lemma isProbabilityMeasure_pathMeasure (n : ℕ) :
    IsProbabilityMeasure (pathMeasure n) := by
  have : IsProbabilityMeasure uniformSquare := isProbabilityMeasure_uniformSquare
  unfold pathMeasure
  infer_instance

private lemma continuous_rayDir (s : Fin 4) : Continuous (rayDir s) := by
  fin_cases s <;>
    exact continuous_pi fun j => by
      fin_cases j <;> simp [rayDir] <;> fun_prop

/-! ### General open-segment disjointness measurability -/

private lemma measurable_disjoint_openSegment {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    {a b c d : α → Plane}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    MeasurableSet {ω : α | Disjoint (openSegment ℝ (a ω) (b ω)) (openSegment ℝ (c ω) (d ω))} := by
  let I (q : ℚ) : Set ℝ := Icc (q : ℝ) (1 - (q : ℝ))
  let hit (q : ℚ) : Set α :=
    {ω | ∃ s ∈ I q, ∃ t ∈ I q,
      (1 - s) • a ω + s • b ω = (1 - t) • c ω + t • d ω}
  have hclosed (q : ℚ) : IsClosed (hit q) := by
    have : CompactSpace ↥(I q) := isCompact_iff_compactSpace.mp isCompact_Icc
    let H : Set (α × (↥(I q) × ↥(I q))) :=
      {p | (1 - (p.2.1 : ℝ)) • a p.1 + (p.2.1 : ℝ) • b p.1 =
           (1 - (p.2.2 : ℝ)) • c p.1 + (p.2.2 : ℝ) • d p.1}
    have hcH : IsClosed H := by
      apply isClosed_eq
      · exact ((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).smul
          (ha.comp continuous_fst)).add
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).smul
            (hb.comp continuous_fst))
      · exact ((continuous_const.sub (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).smul
          (hc.comp continuous_fst)).add
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).smul
            (hd.comp continuous_fst))
    have he : hit q = Prod.fst '' H := by
      ext ω
      constructor
      · rintro ⟨s, hs, t, ht, h⟩
        exact ⟨(ω, ⟨s, hs⟩, ⟨t, ht⟩), h, rfl⟩
      · rintro ⟨⟨ω, s, t⟩, h, rfl⟩
        exact ⟨s, s.property, t, t.property, h⟩
    rw [he]
    exact isClosedMap_fst_of_compactSpace H hcH
  have heq :
      {ω : α | Disjoint (openSegment ℝ (a ω) (b ω)) (openSegment ℝ (c ω) (d ω))} =
      (⋃ q : {q : ℚ // 0 < q}, hit q.val)ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, Set.disjoint_left,
      openSegment_eq_image, Set.mem_image]
    constructor
    · intro hd'
      rintro ⟨q, s, hs, t, ht, h⟩
      have hq : (0 : ℝ) < q.val := by exact_mod_cast q.property
      exact hd' (a := (1 - s) • a ω + s • b ω)
        ⟨s, ⟨hq.trans_le hs.1, by linarith [hs.2]⟩, rfl⟩
        ⟨t, ⟨hq.trans_le ht.1, by linarith [ht.2]⟩, h.symm⟩
    · intro h y hy hz
      obtain ⟨s, hs, rfl⟩ := hy
      obtain ⟨t, ht, he⟩ := hz
      have hmin : (0 : ℝ) < min (min s (1 - s)) (min t (1 - t)) :=
        lt_min (lt_min hs.1 (sub_pos.mpr hs.2)) (lt_min ht.1 (sub_pos.mpr ht.2))
      obtain ⟨q, hq0, hq⟩ := exists_rat_btwn hmin
      have hqr : (0 : ℚ) < q := by exact_mod_cast hq0
      have h1 : (q : ℝ) < s := (lt_min_iff.mp (lt_min_iff.mp hq).1).1
      have h2 : (q : ℝ) < 1 - s := (lt_min_iff.mp (lt_min_iff.mp hq).1).2
      have h3 : (q : ℝ) < t := (lt_min_iff.mp (lt_min_iff.mp hq).2).1
      have h4 : (q : ℝ) < 1 - t := (lt_min_iff.mp (lt_min_iff.mp hq).2).2
      exact h ⟨⟨q, hqr⟩, s, ⟨h1.le, by linarith⟩, t, ⟨h3.le, by linarith⟩, he.symm⟩
  rw [heq]
  exact (MeasurableSet.iUnion fun q : {q : ℚ // 0 < q} => (hclosed q.val).measurableSet).compl

/-- The noncrossing event on `n + 1` vertices is measurable. -/
theorem measurable_noncrossing (n : ℕ) :
    MeasurableSet {x : Fin (n + 1) → Plane | Noncrossing x} := by
  change MeasurableSet {x : Fin (n + 1) → Plane |
    ∀ i j : Fin n, i ≠ j →
      Disjoint (openSegment ℝ (x i.castSucc) (x i.succ))
        (openSegment ℝ (x j.castSucc) (x j.succ))}
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact measurable_disjoint_openSegment (continuous_apply _) (continuous_apply _)
    (continuous_apply _) (continuous_apply _)

private lemma measurable_visibleRegion {n : ℕ} (x : Fin (n + 1) → Plane) :
    MeasurableSet (visibleRegion x) := by
  change MeasurableSet {y : Plane |
    ∀ i : Fin n,
      Disjoint (openSegment ℝ (x (Fin.last n)) y)
        (openSegment ℝ (x i.castSucc) (x i.succ))}
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  exact measurable_disjoint_openSegment continuous_const continuous_id
    continuous_const continuous_const

private lemma measurable_rayFree_set (n : ℕ) (s : Fin 4) :
    MeasurableSet {p : (Fin (n + 1) → Plane) × (ℝ × ℝ) | rayFree p.1 s p.2.1 p.2.2} := by
  change MeasurableSet {p : (Fin (n + 1) → Plane) × (ℝ × ℝ) |
    ∀ i : Fin n,
      Disjoint (openSegment ℝ (p.1 (Fin.last n)) (p.1 (Fin.last n) + p.2.1 • rayDir s p.2.2))
        (openSegment ℝ (p.1 i.castSucc) (p.1 i.succ))}
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  have hlast : Continuous fun p : (Fin (n + 1) → Plane) × (ℝ × ℝ) => p.1 (Fin.last n) :=
    (continuous_apply _).comp continuous_fst
  have htip : Continuous fun p : (Fin (n + 1) → Plane) × (ℝ × ℝ) =>
      p.1 (Fin.last n) + p.2.1 • rayDir s p.2.2 :=
    hlast.add ((continuous_fst.comp continuous_snd).smul
      ((continuous_rayDir s).comp (continuous_snd.comp continuous_snd)))
  exact measurable_disjoint_openSegment hlast htip
    ((continuous_apply _).comp continuous_fst) ((continuous_apply _).comp continuous_fst)

/-! ### Quantitative positivity of `simpleProbability` -/

private lemma sorted_path_noncrossing {n : ℕ} (x : Fin (n + 1) → Plane)
    (hx : StrictMono fun i => x i 0) : Noncrossing x := by
  have span (i : Fin n) (z : Plane)
      (hz : z ∈ openSegment ℝ (x i.castSucc) (x i.succ)) :
      x i.castSucc 0 < z 0 ∧ z 0 < x i.succ 0 := by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have he : x i.castSucc 0 < x i.succ 0 := hx Fin.castSucc_lt_succ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · nlinarith [mul_pos hb (sub_pos.mpr he), congrArg (fun r : ℝ => r * x i.castSucc 0) hab]
    · nlinarith [mul_pos ha (sub_pos.mpr he), congrArg (fun r : ℝ => r * x i.succ 0) hab]
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · have hb : x i.succ 0 ≤ x j.castSucc 0 := hx.monotone (show i.succ ≤ j.castSucc from h)
    linarith [(span i z hi).2, (span j z hj).1]
  · have hb : x j.succ 0 ≤ x i.castSucc 0 := hx.monotone (show j.succ ≤ i.castSucc from h)
    linarith [(span j z hj).2, (span i z hi).1]

/-- Explicit vertical-strip lower bound on `simpleProbability n`. -/
theorem simpleProbability_lower (n : ℕ) :
    1 ≤ ((n : ℝ) + 1) ^ (n + 1) * simpleProbability n := by
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by unfold N; positivity
  let strip (i : Fin (n + 1)) (j : Fin 2) : Set ℝ :=
    if j = 0 then Ico ((i.val : ℝ) / N) (((i.val : ℝ) + 1) / N) else Icc 0 1
  let box (i : Fin (n + 1)) : Set Plane := Set.pi univ (strip i)
  have hsub : Set.pi univ box ⊆ {x : Fin (n + 1) → Plane | Noncrossing x} := by
    intro x hx
    apply sorted_path_noncrossing
    intro i j hij
    have hi := hx i (mem_univ i) 0 (mem_univ _)
    have hj := hx j (mem_univ j) 0 (mem_univ _)
    simp only [strip, if_true, mem_Ico] at hi hj
    exact hi.2.trans_le (le_trans (div_le_div_of_nonneg_right
      (by exact_mod_cast (show i.val + 1 ≤ j.val from hij)) hN.le) hj.1)
  have hvol (i : Fin (n + 1)) : (uniformSquare (box i)).toReal = N⁻¹ := by
    have htop : ((i.val : ℝ) + 1) / N ≤ 1 := by
      rw [div_le_iff₀ hN, one_mul]
      unfold N
      exact_mod_cast (show i.val + 1 ≤ n + 1 from i.isLt)
    have hI : Ico ((i.val : ℝ) / N) (((i.val : ℝ) + 1) / N) ⊆ Icc (0 : ℝ) 1 :=
      fun y hy => ⟨le_trans (by positivity) hy.1, hy.2.le.trans htop⟩
    unfold uniformSquare box
    rw [Measure.pi_pi, Fin.prod_univ_two]
    simp only [strip, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false]
    rw [Measure.restrict_apply measurableSet_Ico, inter_eq_self_of_subset_left hI,
      Measure.restrict_apply measurableSet_Icc, inter_self, Real.volume_Ico, Real.volume_Icc]
    rw [show ((i.val : ℝ) + 1) / N - (i.val : ℝ) / N = N⁻¹ by rw [← sub_div]; ring]
    simp [ENNReal.toReal_ofReal (inv_nonneg.mpr hN.le)]
  have : IsProbabilityMeasure uniformSquare := isProbabilityMeasure_uniformSquare
  have : IsProbabilityMeasure (pathMeasure n) := isProbabilityMeasure_pathMeasure n
  have hbox : (pathMeasure n).real (Set.pi univ box) = (N⁻¹) ^ (n + 1) := by
    unfold Measure.real pathMeasure
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    simp only [hvol, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hle : (pathMeasure n).real (Set.pi univ box) ≤ simpleProbability n :=
    measureReal_mono hsub
  rw [hbox, inv_pow] at hle
  rw [mul_comm]
  exact (inv_le_iff_one_le_mul₀ (pow_pos hN _)).mp hle

/-- Every finite noncrossing event has strictly positive probability. -/
theorem simpleProbability_pos (n : ℕ) : 0 < simpleProbability n := by
  by_contra! h
  have h1 := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ (n + 1)) h
  linarith [simpleProbability_lower n]

/-! ### Exact Fubini visibility representation -/

private lemma noncrossing_insertLast_iff {n : ℕ} (y : Plane) (x : Fin (n + 1) → Plane) :
    Noncrossing (Fin.insertNth (Fin.last (n + 1)) y x) ↔ Noncrossing x ∧ y ∈ visibleRegion x := by
  let z : Fin (n + 2) → Plane := Fin.insertNth (Fin.last (n + 1)) y x
  have hz_cast (k : Fin (n + 1)) : z k.castSucc = x k := by
    simp [z]
  have hz_last : z (Fin.last (n + 1)) = y := by
    simp [z]
  have hedge_cast (i : Fin n) :
      openSegment ℝ (z i.castSucc.castSucc) (z i.castSucc.succ) =
        openSegment ℝ (x i.castSucc) (x i.succ) := by
    have h1 : z i.castSucc.castSucc = x i.castSucc := hz_cast i.castSucc
    have h2 : z i.castSucc.succ = x i.succ := by
      have : i.castSucc.succ = i.succ.castSucc := rfl
      rw [this]
      exact hz_cast i.succ
    rw [h1, h2]
  have hedge_last :
      openSegment ℝ (z (Fin.last n).castSucc) (z (Fin.last n).succ) =
        openSegment ℝ (x (Fin.last n)) y := by
    have h1 : z (Fin.last n).castSucc = x (Fin.last n) := hz_cast (Fin.last n)
    have h2 : z (Fin.last n).succ = y := by
      have : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
      rw [this]
      exact hz_last
    rw [h1, h2]
  constructor
  · intro hz
    constructor
    · intro i j hij
      have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_injective n h)
      have h := hz i.castSucc j.castSucc hne
      rwa [hedge_cast i, hedge_cast j] at h
    · intro i
      have hne : Fin.last n ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
      have h := hz (Fin.last n) i.castSucc hne
      rwa [hedge_last, hedge_cast i] at h
  · rintro ⟨hx, hy⟩ i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro hij
        exact (hij rfl).elim
      · intro _
        rw [hedge_last, hedge_cast j']
        exact hy j'
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        rw [hedge_cast i', hedge_last]
        exact (hy i').symm
      · intro hij
        rw [hedge_cast i', hedge_cast j']
        exact hx i' j' (fun h => hij (congrArg Fin.castSucc h))

/-- Exact Fubini representation of `simpleProbability (n + 1)` via `visibleRegion`. -/
private lemma simpleProbability_succ_eq_lintegral_visibility (n : ℕ) :
    pathMeasure (n + 1) {z : Fin (n + 2) → Plane | Noncrossing z} =
      ∫⁻ x in {x : Fin (n + 1) → Plane | Noncrossing x},
        uniformSquare (visibleRegion x) ∂(pathMeasure n) := by
  have : IsProbabilityMeasure uniformSquare := isProbabilityMeasure_uniformSquare
  have : IsProbabilityMeasure (pathMeasure n) := isProbabilityMeasure_pathMeasure n
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => Plane) (Fin.last (n + 1))
  have hmp : MeasurePreserving e (pathMeasure (n + 1)) (uniformSquare.prod (pathMeasure n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => uniformSquare) (Fin.last (n + 1))
  let S : Set (Plane × (Fin (n + 1) → Plane)) :=
    {p | Noncrossing (e.symm p)}
  have hS_meas : MeasurableSet S :=
    (measurable_noncrossing (n + 1)).preimage e.symm.measurable
  have hpre : e ⁻¹' S = {z : Fin (n + 2) → Plane | Noncrossing z} := by
    ext z
    simp [S]
  have h1 : pathMeasure (n + 1) {z | Noncrossing z} = (uniformSquare.prod (pathMeasure n)) S := by
    rw [← hpre, hmp.measure_preimage hS_meas.nullMeasurableSet]
  rw [h1, Measure.prod_apply_symm hS_meas]
  have hsec : ∀ x : Fin (n + 1) → Plane,
      uniformSquare ((fun y => (y, x)) ⁻¹' S) =
        {x : Fin (n + 1) → Plane | Noncrossing x}.indicator
          (fun x => uniformSquare (visibleRegion x)) x := by
    intro x
    by_cases hx : x ∈ {x : Fin (n + 1) → Plane | Noncrossing x}
    · simp only [Set.indicator_of_mem hx]
      congr 1
      ext y
      change Noncrossing (Fin.insertNth (Fin.last (n + 1)) y x) ↔ y ∈ visibleRegion x
      rw [noncrossing_insertLast_iff]
      exact and_iff_right hx
    · simp only [Set.indicator_of_notMem hx]
      have hempty : ((fun y => (y, x)) ⁻¹' S) = ∅ := by
        ext y
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        change ¬ Noncrossing (Fin.insertNth (Fin.last (n + 1)) y x)
        rw [noncrossing_insertLast_iff]
        exact fun h => hx h.1
      rw [hempty, measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator (measurable_noncrossing n)]

/-! ### 4-quadrant `L∞`-polar ray-integral bound -/

private lemma uniformSquare_eq_volume_restrict :
    uniformSquare =
      (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)).restrict
        (Set.pi univ fun _ : Fin 2 => Icc (0 : ℝ) 1) := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_restrict_Icc01
  unfold uniformSquare
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.restrict_apply (hs i)]

private lemma volume_image_affine (c r : ℝ) (hr : 0 < r) (S : Set ℝ) :
    volume ((fun u : ℝ => c + r * u) '' S) = ENNReal.ofReal r * volume S := by
  have hcomp : (fun u : ℝ => c + r * u) '' S =
      (fun t : ℝ => (-c) + t) ⁻¹' ((fun t : ℝ => r⁻¹ * t) ⁻¹' S) := by
    ext y
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨u, hu, rfl⟩
      convert hu using 1
      field_simp [hr.ne']
      ring
    · intro hy
      refine ⟨r⁻¹ * (-c + y), hy, ?_⟩
      field_simp [hr.ne']
      ring
  rw [hcomp, measure_preimage_add, Real.volume_preimage_mul_left (inv_ne_zero hr.ne'),
    inv_inv, abs_of_pos hr]

private lemma volume_quadrant_right (p : Plane) {A : Set Plane} (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))
        {y : Plane | y ∈ A ∧ 0 < y 0 - p 0 ∧ y 0 - p 0 ≤ 1 ∧ |y 1 - p 1| ≤ y 0 - p 0} =
      ∫⁻ r in Ioc (0 : ℝ) 1,
        ENNReal.ofReal r * volume {u ∈ Icc (-1 : ℝ) 1 | p + r • rayDir 0 u ∈ A} := by
  let e : Plane ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e
      (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    volume_preserving_finTwoArrow ℝ
  let T : Set (ℝ × ℝ) :=
    {q | ![q.1, q.2] ∈ A ∧ 0 < q.1 - p 0 ∧ q.1 - p 0 ≤ 1 ∧ |q.2 - p 1| ≤ q.1 - p 0}
  have hT_meas : MeasurableSet T := by
    have h1 : MeasurableSet {q : ℝ × ℝ | ![q.1, q.2] ∈ A} := by
      have : {q : ℝ × ℝ | ![q.1, q.2] ∈ A} = e.symm ⁻¹' A := by
        ext ⟨a, b⟩
        simp [e, MeasurableEquiv.finTwoArrow]
      rw [this]
      exact hA.preimage e.symm.measurable
    have h2 : MeasurableSet {q : ℝ × ℝ | 0 < q.1 - p 0} :=
      measurableSet_lt measurable_const (measurable_fst.sub measurable_const)
    have h3 : MeasurableSet {q : ℝ × ℝ | q.1 - p 0 ≤ 1} :=
      measurableSet_le (measurable_fst.sub measurable_const) measurable_const
    have h4 : MeasurableSet {q : ℝ × ℝ | |q.2 - p 1| ≤ q.1 - p 0} :=
      measurableSet_le ((measurable_snd.sub measurable_const).abs)
        (measurable_fst.sub measurable_const)
    exact h1.inter (h2.inter (h3.inter h4))
  have hpre : e ⁻¹' T = {y : Plane | y ∈ A ∧ 0 < y 0 - p 0 ∧ y 0 - p 0 ≤ 1 ∧ |y 1 - p 1| ≤ y 0 - p 0} := by
    ext y
    have hy : ![y 0, y 1] = y := by ext i; fin_cases i <;> rfl
    simp [T, e, MeasurableEquiv.finTwoArrow, hy]
    tauto
  rw [← hpre, hmp.measure_preimage hT_meas.nullMeasurableSet, Measure.prod_apply hT_meas]
  have hshift :
      (∫⁻ a : ℝ, volume (Prod.mk a ⁻¹' T)) =
        ∫⁻ r : ℝ, volume (Prod.mk (p 0 + r) ⁻¹' T) := by
    symm
    exact lintegral_add_left_eq_self (fun a => volume (Prod.mk a ⁻¹' T)) (p 0)
  rw [hshift]
  have hsec : ∀ r : ℝ,
      volume (Prod.mk (p 0 + r) ⁻¹' T) =
        (Ioc (0 : ℝ) 1).indicator
          (fun r => ENNReal.ofReal r * volume {u ∈ Icc (-1 : ℝ) 1 | p + r • rayDir 0 u ∈ A}) r := by
    intro r
    by_cases hr : r ∈ Ioc (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hr]
      have himg : Prod.mk (p 0 + r) ⁻¹' T =
          (fun u : ℝ => p 1 + r * u) '' {u ∈ Icc (-1 : ℝ) 1 | p + r • rayDir 0 u ∈ A} := by
        ext b
        simp only [mem_preimage, mem_ofPred_eq, T, mem_image, mem_Icc, add_sub_cancel_left]
        constructor
        · rintro ⟨hbA, _, _, hbd⟩
          refine ⟨(b - p 1) / r, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · rw [le_div_iff₀ hr.1]; linarith [(abs_le.mp hbd).1]
          · rw [div_le_iff₀ hr.1]; linarith [(abs_le.mp hbd).2]
          · convert hbA using 1
            ext i; fin_cases i
            · simp [rayDir]
            · simp [rayDir, mul_div_cancel₀ _ hr.1.ne']
          · field_simp [hr.1.ne']
            ring
        · rintro ⟨u, ⟨⟨hu1, hu2⟩, huA⟩, rfl⟩
          refine ⟨?_, hr.1, hr.2, ?_⟩
          · convert huA using 1
            ext i; fin_cases i <;> simp [rayDir]
          · rw [add_sub_cancel_left, abs_mul, abs_of_pos hr.1]
            have habs : |u| ≤ 1 := abs_le.mpr ⟨hu1, hu2⟩
            nlinarith [hr.1]
      rw [himg, volume_image_affine (p 1) r hr.1]
    · simp only [Set.indicator_of_notMem hr]
      have hempty : Prod.mk (p 0 + r) ⁻¹' T = ∅ := by
        ext b
        simp only [mem_preimage, mem_ofPred_eq, T, mem_empty_iff_false, iff_false, add_sub_cancel_left]
        rintro ⟨_, h1, h2, _⟩
        exact hr ⟨h1, h2⟩
      rw [hempty, measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Ioc]

private lemma volume_quadrant_left (p : Plane) {A : Set Plane} (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))
        {y : Plane | y ∈ A ∧ 0 < p 0 - y 0 ∧ p 0 - y 0 ≤ 1 ∧ |y 1 - p 1| ≤ p 0 - y 0} =
      ∫⁻ r in Ioc (0 : ℝ) 1,
        ENNReal.ofReal r * volume {u ∈ Icc (-1 : ℝ) 1 | p + r • rayDir 1 u ∈ A} := by
  let e : Plane ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e
      (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    volume_preserving_finTwoArrow ℝ
  let T : Set (ℝ × ℝ) :=
    {q | ![q.1, q.2] ∈ A ∧ 0 < p 0 - q.1 ∧ p 0 - q.1 ≤ 1 ∧ |q.2 - p 1| ≤ p 0 - q.1}
  have hT_meas : MeasurableSet T := by
    have h1 : MeasurableSet {q : ℝ × ℝ | ![q.1, q.2] ∈ A} := by
      have : {q : ℝ × ℝ | ![q.1, q.2] ∈ A} = e.symm ⁻¹' A := by
        ext ⟨a, b⟩
        simp [e, MeasurableEquiv.finTwoArrow]
      rw [this]
      exact hA.preimage e.symm.measurable
    exact h1.inter ((measurableSet_lt measurable_const (measurable_const.sub measurable_fst)).inter
      ((measurableSet_le (measurable_const.sub measurable_fst) measurable_const).inter
        (measurableSet_le ((measurable_snd.sub measurable_const).abs)
          (measurable_const.sub measurable_fst))))
  have hpre : e ⁻¹' T = {y : Plane | y ∈ A ∧ 0 < p 0 - y 0 ∧ p 0 - y 0 ≤ 1 ∧ |y 1 - p 1| ≤ p 0 - y 0} := by
    ext y
    have hy : ![y 0, y 1] = y := by ext i; fin_cases i <;> rfl
    simp [T, e, MeasurableEquiv.finTwoArrow, hy]
    tauto
  rw [← hpre, hmp.measure_preimage hT_meas.nullMeasurableSet, Measure.prod_apply hT_meas]
  have hshift :
      (∫⁻ a : ℝ, volume (Prod.mk a ⁻¹' T)) =
        ∫⁻ r : ℝ, volume (Prod.mk (p 0 - r) ⁻¹' T) := by
    symm
    exact lintegral_sub_left_eq_self (fun a => volume (Prod.mk a ⁻¹' T)) (p 0)
  rw [hshift]
  have hsec : ∀ r : ℝ,
      volume (Prod.mk (p 0 - r) ⁻¹' T) =
        (Ioc (0 : ℝ) 1).indicator
          (fun r => ENNReal.ofReal r * volume {u ∈ Icc (-1 : ℝ) 1 | p + r • rayDir 1 u ∈ A}) r := by
    intro r
    by_cases hr : r ∈ Ioc (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hr]
      have himg : Prod.mk (p 0 - r) ⁻¹' T =
          (fun u : ℝ => p 1 + r * u) '' {u ∈ Icc (-1 : ℝ) 1 | p + r • rayDir 1 u ∈ A} := by
        ext b
        simp only [mem_preimage, mem_ofPred_eq, T, mem_image, mem_Icc, sub_sub_cancel]
        constructor
        · rintro ⟨hbA, _, _, hbd⟩
          refine ⟨(b - p 1) / r, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · rw [le_div_iff₀ hr.1]; linarith [(abs_le.mp hbd).1]
          · rw [div_le_iff₀ hr.1]; linarith [(abs_le.mp hbd).2]
          · convert hbA using 1
            ext i; fin_cases i
            · simp [rayDir]; ring
            · simp [rayDir, mul_div_cancel₀ _ hr.1.ne']
          · field_simp [hr.1.ne']
            ring
        · rintro ⟨u, ⟨⟨hu1, hu2⟩, huA⟩, rfl⟩
          refine ⟨?_, hr.1, hr.2, ?_⟩
          · convert huA using 1
            ext i; fin_cases i
            · simp [rayDir]; ring
            · simp [rayDir]
          · rw [add_sub_cancel_left, abs_mul, abs_of_pos hr.1]
            have habs : |u| ≤ 1 := abs_le.mpr ⟨hu1, hu2⟩
            nlinarith [hr.1]
      rw [himg, volume_image_affine (p 1) r hr.1]
    · simp only [Set.indicator_of_notMem hr]
      have hempty : Prod.mk (p 0 - r) ⁻¹' T = ∅ := by
        ext b
        simp only [mem_preimage, mem_ofPred_eq, T, mem_empty_iff_false, iff_false, sub_sub_cancel]
        rintro ⟨_, h1, h2, _⟩
        exact hr ⟨h1, h2⟩
      rw [hempty, measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Ioc]

private lemma volume_quadrant_top (p : Plane) {A : Set Plane} (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))
        {y : Plane | y ∈ A ∧ 0 < y 1 - p 1 ∧ y 1 - p 1 ≤ 1 ∧ |y 0 - p 0| ≤ y 1 - p 1} =
      ∫⁻ r in Ioc (0 : ℝ) 1,
        ENNReal.ofReal r * volume {u ∈ Icc (-1 : ℝ) 1 | p + r • rayDir 2 u ∈ A} := by
  let e : Plane ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e
      (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    volume_preserving_finTwoArrow ℝ
  let T : Set (ℝ × ℝ) :=
    {q | ![q.1, q.2] ∈ A ∧ 0 < q.2 - p 1 ∧ q.2 - p 1 ≤ 1 ∧ |q.1 - p 0| ≤ q.2 - p 1}
  have hT_meas : MeasurableSet T := by
    have h1 : MeasurableSet {q : ℝ × ℝ | ![q.1, q.2] ∈ A} := by
      have : {q : ℝ × ℝ | ![q.1, q.2] ∈ A} = e.symm ⁻¹' A := by
        ext ⟨a, b⟩
        simp [e, MeasurableEquiv.finTwoArrow]
      rw [this]
      exact hA.preimage e.symm.measurable
    exact h1.inter ((measurableSet_lt measurable_const (measurable_snd.sub measurable_const)).inter
      ((measurableSet_le (measurable_snd.sub measurable_const) measurable_const).inter
        (measurableSet_le ((measurable_fst.sub measurable_const).abs)
          (measurable_snd.sub measurable_const))))
  have hpre : e ⁻¹' T = {y : Plane | y ∈ A ∧ 0 < y 1 - p 1 ∧ y 1 - p 1 ≤ 1 ∧ |y 0 - p 0| ≤ y 1 - p 1} := by
    ext y
    have hy : ![y 0, y 1] = y := by ext i; fin_cases i <;> rfl
    simp [T, e, MeasurableEquiv.finTwoArrow, hy]
    tauto
  rw [← hpre, hmp.measure_preimage hT_meas.nullMeasurableSet, Measure.prod_apply_symm hT_meas]
  have hshift :
      (∫⁻ b : ℝ, volume ((Prod.mk · b) ⁻¹' T)) =
        ∫⁻ r : ℝ, volume ((Prod.mk · (p 1 + r)) ⁻¹' T) := by
    symm
    exact lintegral_add_left_eq_self (fun b => volume ((Prod.mk · b) ⁻¹' T)) (p 1)
  rw [hshift]
  have hsec : ∀ r : ℝ,
      volume ((Prod.mk · (p 1 + r)) ⁻¹' T) =
        (Ioc (0 : ℝ) 1).indicator
          (fun r => ENNReal.ofReal r * volume {u ∈ Icc (-1 : ℝ) 1 | p + r • rayDir 2 u ∈ A}) r := by
    intro r
    by_cases hr : r ∈ Ioc (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hr]
      have himg : (Prod.mk · (p 1 + r)) ⁻¹' T =
          (fun u : ℝ => p 0 + r * u) '' {u ∈ Icc (-1 : ℝ) 1 | p + r • rayDir 2 u ∈ A} := by
        ext a
        simp only [mem_preimage, mem_ofPred_eq, T, mem_image, mem_Icc, add_sub_cancel_left]
        constructor
        · rintro ⟨haA, _, _, hbd⟩
          refine ⟨(a - p 0) / r, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · rw [le_div_iff₀ hr.1]; linarith [(abs_le.mp hbd).1]
          · rw [div_le_iff₀ hr.1]; linarith [(abs_le.mp hbd).2]
          · convert haA using 1
            ext i; fin_cases i
            · simp [rayDir, mul_div_cancel₀ _ hr.1.ne']
            · simp [rayDir]
          · field_simp [hr.1.ne']
            ring
        · rintro ⟨u, ⟨⟨hu1, hu2⟩, huA⟩, rfl⟩
          refine ⟨?_, hr.1, hr.2, ?_⟩
          · convert huA using 1
            ext i; fin_cases i <;> simp [rayDir]
          · rw [add_sub_cancel_left, abs_mul, abs_of_pos hr.1]
            have habs : |u| ≤ 1 := abs_le.mpr ⟨hu1, hu2⟩
            nlinarith [hr.1]
      rw [himg, volume_image_affine (p 0) r hr.1]
    · simp only [Set.indicator_of_notMem hr]
      have hempty : (Prod.mk · (p 1 + r)) ⁻¹' T = ∅ := by
        ext a
        simp only [mem_preimage, mem_ofPred_eq, T, mem_empty_iff_false, iff_false, add_sub_cancel_left]
        rintro ⟨_, h1, h2, _⟩
        exact hr ⟨h1, h2⟩
      rw [hempty, measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Ioc]

private lemma volume_quadrant_bottom (p : Plane) {A : Set Plane} (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))
        {y : Plane | y ∈ A ∧ 0 < p 1 - y 1 ∧ p 1 - y 1 ≤ 1 ∧ |y 0 - p 0| ≤ p 1 - y 1} =
      ∫⁻ r in Ioc (0 : ℝ) 1,
        ENNReal.ofReal r * volume {u ∈ Icc (-1 : ℝ) 1 | p + r • rayDir 3 u ∈ A} := by
  let e : Plane ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e
      (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    volume_preserving_finTwoArrow ℝ
  let T : Set (ℝ × ℝ) :=
    {q | ![q.1, q.2] ∈ A ∧ 0 < p 1 - q.2 ∧ p 1 - q.2 ≤ 1 ∧ |q.1 - p 0| ≤ p 1 - q.2}
  have hT_meas : MeasurableSet T := by
    have h1 : MeasurableSet {q : ℝ × ℝ | ![q.1, q.2] ∈ A} := by
      have : {q : ℝ × ℝ | ![q.1, q.2] ∈ A} = e.symm ⁻¹' A := by
        ext ⟨a, b⟩
        simp [e, MeasurableEquiv.finTwoArrow]
      rw [this]
      exact hA.preimage e.symm.measurable
    exact h1.inter ((measurableSet_lt measurable_const (measurable_const.sub measurable_snd)).inter
      ((measurableSet_le (measurable_const.sub measurable_snd) measurable_const).inter
        (measurableSet_le ((measurable_fst.sub measurable_const).abs)
          (measurable_const.sub measurable_snd))))
  have hpre : e ⁻¹' T = {y : Plane | y ∈ A ∧ 0 < p 1 - y 1 ∧ p 1 - y 1 ≤ 1 ∧ |y 0 - p 0| ≤ p 1 - y 1} := by
    ext y
    have hy : ![y 0, y 1] = y := by ext i; fin_cases i <;> rfl
    simp [T, e, MeasurableEquiv.finTwoArrow, hy]
    tauto
  rw [← hpre, hmp.measure_preimage hT_meas.nullMeasurableSet, Measure.prod_apply_symm hT_meas]
  have hshift :
      (∫⁻ b : ℝ, volume ((Prod.mk · b) ⁻¹' T)) =
        ∫⁻ r : ℝ, volume ((Prod.mk · (p 1 - r)) ⁻¹' T) := by
    symm
    exact lintegral_sub_left_eq_self (fun b => volume ((Prod.mk · b) ⁻¹' T)) (p 1)
  rw [hshift]
  have hsec : ∀ r : ℝ,
      volume ((Prod.mk · (p 1 - r)) ⁻¹' T) =
        (Ioc (0 : ℝ) 1).indicator
          (fun r => ENNReal.ofReal r * volume {u ∈ Icc (-1 : ℝ) 1 | p + r • rayDir 3 u ∈ A}) r := by
    intro r
    by_cases hr : r ∈ Ioc (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hr]
      have himg : (Prod.mk · (p 1 - r)) ⁻¹' T =
          (fun u : ℝ => p 0 + r * u) '' {u ∈ Icc (-1 : ℝ) 1 | p + r • rayDir 3 u ∈ A} := by
        ext a
        simp only [mem_preimage, mem_ofPred_eq, T, mem_image, mem_Icc, sub_sub_cancel]
        constructor
        · rintro ⟨haA, _, _, hbd⟩
          refine ⟨(a - p 0) / r, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · rw [le_div_iff₀ hr.1]; linarith [(abs_le.mp hbd).1]
          · rw [div_le_iff₀ hr.1]; linarith [(abs_le.mp hbd).2]
          · convert haA using 1
            ext i; fin_cases i
            · simp [rayDir, mul_div_cancel₀ _ hr.1.ne']
            · simp [rayDir]; ring
          · field_simp [hr.1.ne']
            ring
        · rintro ⟨u, ⟨⟨hu1, hu2⟩, huA⟩, rfl⟩
          refine ⟨?_, hr.1, hr.2, ?_⟩
          · convert huA using 1
            ext i; fin_cases i
            · simp [rayDir]
            · simp [rayDir]; ring
          · rw [add_sub_cancel_left, abs_mul, abs_of_pos hr.1]
            have habs : |u| ≤ 1 := abs_le.mpr ⟨hu1, hu2⟩
            nlinarith [hr.1]
      rw [himg, volume_image_affine (p 0) r hr.1]
    · simp only [Set.indicator_of_notMem hr]
      have hempty : (Prod.mk · (p 1 - r)) ⁻¹' T = ∅ := by
        ext a
        simp only [mem_preimage, mem_ofPred_eq, T, mem_empty_iff_false, iff_false, sub_sub_cancel]
        rintro ⟨_, h1, h2, _⟩
        exact hr ⟨h1, h2⟩
      rw [hempty, measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Ioc]

/-- 4-quadrant `L∞`-polar bound on `uniformSquare A` centered at any `p ∈ [0, 1]^2`. -/
private lemma uniformSquare_le_rayLintegral {p : Plane}
    (hp : p ∈ Set.pi univ fun _ : Fin 2 => Icc (0 : ℝ) 1)
    {A : Set Plane} (hA : MeasurableSet A) :
    uniformSquare A ≤
      ∑ s : Fin 4,
        ∫⁻ r in Ioc (0 : ℝ) 1,
          ENNReal.ofReal r * volume {u ∈ Icc (-1 : ℝ) 1 | p + r • rayDir s u ∈ A} := by
  let μ2 : Measure Plane := Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)
  let Sq : Set Plane := Set.pi univ fun _ : Fin 2 => Icc (0 : ℝ) 1
  let Q0 : Set Plane := {y | y ∈ A ∧ 0 < y 0 - p 0 ∧ y 0 - p 0 ≤ 1 ∧ |y 1 - p 1| ≤ y 0 - p 0}
  let Q1 : Set Plane := {y | y ∈ A ∧ 0 < p 0 - y 0 ∧ p 0 - y 0 ≤ 1 ∧ |y 1 - p 1| ≤ p 0 - y 0}
  let Q2 : Set Plane := {y | y ∈ A ∧ 0 < y 1 - p 1 ∧ y 1 - p 1 ≤ 1 ∧ |y 0 - p 0| ≤ y 1 - p 1}
  let Q3 : Set Plane := {y | y ∈ A ∧ 0 < p 1 - y 1 ∧ p 1 - y 1 ≤ 1 ∧ |y 0 - p 0| ≤ p 1 - y 1}
  have hsub : A ∩ Sq ⊆ ({p} ∪ Q0) ∪ (Q1 ∪ (Q2 ∪ Q3)) := by
    rintro y ⟨hyA, hySq⟩
    by_cases hyp : y = p
    · exact Or.inl (Or.inl hyp)
    · have hp0 := hp 0 (mem_univ _)
      have hp1 := hp 1 (mem_univ _)
      have hy0 := hySq 0 (mem_univ _)
      have hy1 := hySq 1 (mem_univ _)
      have hne : y 0 ≠ p 0 ∨ y 1 ≠ p 1 := by
        by_contra! h
        exact hyp (by ext i; fin_cases i <;> [exact h.1; exact h.2])
      have hpos : 0 < max |y 0 - p 0| |y 1 - p 1| := by
        rcases hne with h | h
        · exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr h)) (le_max_left _ _)
        · exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr h)) (le_max_right _ _)
      rcases le_total |y 1 - p 1| |y 0 - p 0| with hle | hle
      · have h0pos : 0 < |y 0 - p 0| := by rwa [max_eq_left hle] at hpos
        rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp h0pos)) with hlt | hgt
        · refine Or.inr (Or.inl ⟨hyA, by linarith, by linarith [hp0.2, hy0.1], ?_⟩)
          rwa [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hle
        · refine Or.inl (Or.inr ⟨hyA, by linarith, by linarith [hp0.1, hy0.2], ?_⟩)
          rwa [abs_of_pos (sub_pos.mpr hgt)] at hle
      · have h1pos : 0 < |y 1 - p 1| := by rwa [max_eq_right hle] at hpos
        rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp h1pos)) with hlt | hgt
        · refine Or.inr (Or.inr (Or.inr ⟨hyA, by linarith, by linarith [hp1.2, hy1.1], ?_⟩))
          rwa [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hle
        · refine Or.inr (Or.inr (Or.inl ⟨hyA, by linarith, by linarith [hp1.1, hy1.2], ?_⟩))
          rwa [abs_of_pos (sub_pos.mpr hgt)] at hle
  have hsing : μ2 {p} = 0 := by
    have : ({p} : Set Plane) = Set.pi univ (fun i : Fin 2 => {p i}) := by
      ext y; simp [funext_iff]
    rw [this, Measure.pi_pi]
    simp
  rw [uniformSquare_eq_volume_restrict, Measure.restrict_apply hA]
  calc
    μ2 (A ∩ Sq) ≤ μ2 (({p} ∪ Q0) ∪ (Q1 ∪ (Q2 ∪ Q3))) := measure_mono hsub
    _ ≤ μ2 ({p} ∪ Q0) + μ2 (Q1 ∪ (Q2 ∪ Q3)) := measure_union_le _ _
    _ ≤ (μ2 {p} + μ2 Q0) + (μ2 Q1 + (μ2 Q2 + μ2 Q3)) := by
      gcongr
      · exact measure_union_le _ _
      · exact (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ = μ2 Q0 + μ2 Q1 + μ2 Q2 + μ2 Q3 := by rw [hsing, zero_add]; ac_rfl
    _ = ∑ s : Fin 4,
          ∫⁻ r in Ioc (0 : ℝ) 1,
            ENNReal.ofReal r * volume {u ∈ Icc (-1 : ℝ) 1 | p + r • rayDir s u ∈ A} := by
      rw [Fin.sum_univ_four, volume_quadrant_right p hA, volume_quadrant_left p hA,
        volume_quadrant_top p hA, volume_quadrant_bottom p hA]

/-! ### Antitonicity and radial integral bound for `raySurvival` -/

private lemma rayFree_antitone {n : ℕ} {x : Fin (n + 1) → Plane} {s : Fin 4} {u : ℝ}
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) (h : rayFree x s r₂ u) :
    rayFree x s r₁ u := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hle
  intro i
  refine Disjoint.mono_left ?_ (h i)
  intro z hz
  rw [openSegment_eq_image] at hz ⊢
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
  refine ⟨t * (r₁ / r₂), ⟨by positivity, ?_⟩, ?_⟩
  · have hdiv : r₁ / r₂ ≤ 1 := (div_le_one hr₂).mpr hle
    nlinarith
  · ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hr₂.ne']
    ring

private lemma measurable_raySlice_measure (n : ℕ) (s : Fin 4) :
    Measurable fun q : (Fin (n + 1) → Plane) × ℝ =>
      volume {u ∈ Icc (-1 : ℝ) 1 | rayFree q.1 s q.2 u} := by
  let S : Set (((Fin (n + 1) → Plane) × ℝ) × ℝ) :=
    {p | p.2 ∈ Icc (-1 : ℝ) 1 ∧ rayFree p.1.1 s p.1.2 p.2}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {p : ((Fin (n + 1) → Plane) × ℝ) × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} :=
      measurableSet_Icc.preimage measurable_snd
    have h2 : MeasurableSet {p : ((Fin (n + 1) → Plane) × ℝ) × ℝ | rayFree p.1.1 s p.1.2 p.2} := by
      let assoc : ((Fin (n + 1) → Plane) × ℝ) × ℝ → (Fin (n + 1) → Plane) × (ℝ × ℝ) :=
        fun p => (p.1.1, (p.1.2, p.2))
      have hassoc : Measurable assoc :=
        (measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      exact (measurable_rayFree_set n s).preimage hassoc
    exact h1.inter h2
  have heq : (fun q : (Fin (n + 1) → Plane) × ℝ =>
      volume {u ∈ Icc (-1 : ℝ) 1 | rayFree q.1 s q.2 u}) =
    fun q => ∫⁻ u : ℝ, S.indicator (fun _ => (1 : ENNReal)) (q, u) ∂volume := by
    ext q
    have hind : (fun u => S.indicator (fun _ => (1 : ENNReal)) (q, u)) =
        {u ∈ Icc (-1 : ℝ) 1 | rayFree q.1 s q.2 u}.indicator (fun _ => (1 : ENNReal)) := by
      ext u
      simp [Set.indicator, S]
    have hslice : MeasurableSet {u ∈ Icc (-1 : ℝ) 1 | rayFree q.1 s q.2 u} :=
      hS.preimage (measurable_const.prodMk measurable_id)
    rw [hind, lintegral_indicator hslice, setLIntegral_one]
  rw [heq]
  exact (measurable_const.indicator hS).lintegral_prod_right'

/-- Integrated unblocked ray mass across all 4 perimeter sides at `L∞`-radius `r`. -/
private noncomputable def rayMass (n : ℕ) (r : ℝ) : ENNReal :=
  ∫⁻ x in {x : Fin (n + 1) → Plane | Noncrossing x},
    (∑ s : Fin 4, volume {u ∈ Icc (-1 : ℝ) 1 | rayFree x s r u}) ∂(pathMeasure n)

private lemma raySlice_le_two {n : ℕ} (x : Fin (n + 1) → Plane) (s : Fin 4) (r : ℝ) :
    volume {u ∈ Icc (-1 : ℝ) 1 | rayFree x s r u} ≤ 2 := by
  calc
    volume {u ∈ Icc (-1 : ℝ) 1 | rayFree x s r u} ≤ volume (Icc (-1 : ℝ) 1) :=
      measure_mono fun _ hu => hu.1
    _ = 2 := by rw [Real.volume_Icc]; norm_num

private lemma rayMass_eq_ofReal_raySurvival (n : ℕ) (r : ℝ) :
    rayMass n r = ENNReal.ofReal (8 * simpleProbability n * raySurvival n r) := by
  have : IsProbabilityMeasure (pathMeasure n) := isProbabilityMeasure_pathMeasure n
  have hpos : 0 < simpleProbability n := simpleProbability_pos n
  have h8 : (8 * simpleProbability n) ≠ 0 := by positivity
  unfold raySurvival
  rw [← mul_assoc, mul_inv_cancel₀ h8, one_mul]
  let f : (Fin (n + 1) → Plane) → ℝ := fun x =>
    ∑ s : Fin 4, (volume : Measure ℝ).real {u ∈ Icc (-1 : ℝ) 1 | rayFree x s r u}
  have hf_meas : Measurable f := by
    refine Finset.measurable_sum _ fun s _ => ?_
    exact ((measurable_raySlice_measure n s).comp (measurable_id.prodMk measurable_const)).ennreal_toReal
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x =>
    Finset.sum_nonneg fun s _ => ENNReal.toReal_nonneg
  have hf_bdd : ∀ x, f x ≤ 8 := fun x => by
    calc
      f x ≤ ∑ _s : Fin 4, (2 : ℝ) := by
        refine Finset.sum_le_sum fun s _ => ?_
        have hle := raySlice_le_two x s r
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hle)
      _ = 8 := by norm_num
  have hf_int : IntegrableOn f {x | Noncrossing x} (pathMeasure n) := by
    refine Integrable.integrableOn ?_
    refine Integrable.mono' (integrable_const (8 : ℝ)) hf_meas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (hf_nonneg x)]
    exact hf_bdd x
  rw [ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nonneg)]
  unfold rayMass
  refine setLIntegral_congr_fun (measurable_noncrossing n) (fun x _ => ?_)
  have hfin (s : Fin 4) : volume {u ∈ Icc (-1 : ℝ) 1 | rayFree x s r u} ≠ ⊤ :=
    ne_top_of_le_ne_top (by norm_num) (raySlice_le_two x s r)
  simp only [f]
  rw [ENNReal.ofReal_sum_of_nonneg (fun s _ => measureReal_nonneg)]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold Measure.real
  exact (ENNReal.ofReal_toReal (hfin s)).symm

/-- `raySurvival n r` is antitone in `r > 0`. -/
private lemma raySurvival_antitone (n : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    raySurvival n r₂ ≤ raySurvival n r₁ := by
  have hmass : rayMass n r₂ ≤ rayMass n r₁ := by
    unfold rayMass
    refine lintegral_mono fun x => Finset.sum_le_sum fun s _ => measure_mono ?_
    intro u ⟨huI, huFree⟩
    exact ⟨huI, rayFree_antitone hr₁ hle huFree⟩
  rw [rayMass_eq_ofReal_raySurvival n r₂, rayMass_eq_ofReal_raySurvival n r₁] at hmass
  have hpos : 0 < 8 * simpleProbability n := by linarith [simpleProbability_pos n]
  have hnn1 : 0 ≤ 8 * simpleProbability n * raySurvival n r₁ := by
    unfold raySurvival
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    exact setIntegral_nonneg (measurable_noncrossing n) fun x _ =>
      Finset.sum_nonneg fun s _ => ENNReal.toReal_nonneg
  have hle' := (ENNReal.ofReal_le_ofReal_iff hnn1).mp hmass
  exact le_of_mul_le_mul_left hle' hpos

private lemma rayMass_le_eight_simpleProbability (n : ℕ) (r : ℝ) :
    rayMass n r ≤ ENNReal.ofReal (8 * simpleProbability n) := by
  have : IsProbabilityMeasure uniformSquare := isProbabilityMeasure_uniformSquare
  have : IsProbabilityMeasure (pathMeasure n) := isProbabilityMeasure_pathMeasure n
  have hle : rayMass n r ≤ ∫⁻ _ in {x : Fin (n + 1) → Plane | Noncrossing x}, (8 : ENNReal) ∂(pathMeasure n) := by
    unfold rayMass
    refine lintegral_mono fun x => ?_
    calc
      ∑ s : Fin 4, volume {u ∈ Icc (-1 : ℝ) 1 | rayFree x s r u}
          ≤ ∑ _s : Fin 4, (2 : ENNReal) := Finset.sum_le_sum fun s _ => raySlice_le_two x s r
      _ = 8 := by norm_num
  rw [setLIntegral_const] at hle
  have hfin : (Measure.pi fun _ : Fin (n + 1) => uniformSquare)
      {x : Fin (n + 1) → Plane | Noncrossing x} ≠ ⊤ := measure_ne_top _ _
  have hsp : ENNReal.ofReal (8 * simpleProbability n) =
      8 * pathMeasure n {x : Fin (n + 1) → Plane | Noncrossing x} := by
    unfold simpleProbability Measure.real pathMeasure
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hfin]
    norm_num
  rwa [hsp]

private lemma ae_last_mem_unitSquare (n : ℕ) :
    ∀ᵐ x ∂(pathMeasure n), x (Fin.last n) ∈ Set.pi univ fun _ : Fin 2 => Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure uniformSquare := isProbabilityMeasure_uniformSquare
  have : IsProbabilityMeasure (pathMeasure n) := isProbabilityMeasure_pathMeasure n
  let Sq : Set Plane := Set.pi univ fun _ : Fin 2 => Icc (0 : ℝ) 1
  have hSq_meas : MeasurableSet Sq :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hmp : MeasurePreserving (fun x : Fin (n + 1) → Plane => x (Fin.last n))
      (pathMeasure n) uniformSquare :=
    measurePreserving_eval (fun _ : Fin (n + 1) => uniformSquare) (Fin.last n)
  rw [ae_iff]
  have hpre : {x : Fin (n + 1) → Plane | x (Fin.last n) ∉ Sq} =
      (fun x : Fin (n + 1) → Plane => x (Fin.last n)) ⁻¹' Sqᶜ := rfl
  rw [hpre, hmp.measure_preimage hSq_meas.compl.nullMeasurableSet]
  rw [uniformSquare_eq_volume_restrict, Measure.restrict_apply hSq_meas.compl, compl_inter_self,
    measure_empty]

/-- Unconditional Tonelli/Fubini ray-mass upper bound on `simpleProbability (n + 1)`. -/
private lemma simpleProbability_succ_le_lintegral_rayMass (n : ℕ) :
    pathMeasure (n + 1) {z : Fin (n + 2) → Plane | Noncrossing z} ≤
      ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal r * rayMass n r := by
  have : IsProbabilityMeasure (pathMeasure n) := isProbabilityMeasure_pathMeasure n
  rw [simpleProbability_succ_eq_lintegral_visibility n]
  have hstep1 :
      (∫⁻ x in {x | Noncrossing x}, uniformSquare (visibleRegion x) ∂(pathMeasure n)) ≤
        ∫⁻ x in {x | Noncrossing x},
          (∑ s : Fin 4, ∫⁻ r in Ioc (0 : ℝ) 1,
            ENNReal.ofReal r * volume {u ∈ Icc (-1 : ℝ) 1 | rayFree x s r u}) ∂(pathMeasure n) := by
    refine setLIntegral_mono_ae' (measurable_noncrossing n) ?_
    filter_upwards [ae_last_mem_unitSquare n] with x hxSq _
    exact uniformSquare_le_rayLintegral hxSq (measurable_visibleRegion x)
  refine hstep1.trans ?_
  have hm (s : Fin 4) : Measurable fun p : (Fin (n + 1) → Plane) × ℝ =>
      ENNReal.ofReal p.2 * volume {u ∈ Icc (-1 : ℝ) 1 | rayFree p.1 s p.2 u} :=
    (ENNReal.measurable_ofReal.comp measurable_snd).mul (measurable_raySlice_measure n s)
  have hswap (s : Fin 4) :
      (∫⁻ x in {x | Noncrossing x},
        (∫⁻ r in Ioc (0 : ℝ) 1,
          ENNReal.ofReal r * volume {u ∈ Icc (-1 : ℝ) 1 | rayFree x s r u}) ∂(pathMeasure n)) =
      ∫⁻ r in Ioc (0 : ℝ) 1,
        ENNReal.ofReal r *
          (∫⁻ x in {x | Noncrossing x},
            volume {u ∈ Icc (-1 : ℝ) 1 | rayFree x s r u} ∂(pathMeasure n)) := by
    rw [lintegral_lintegral_swap (hm s).aemeasurable]
    refine lintegral_congr fun r => ?_
    rw [lintegral_const_mul' (ENNReal.ofReal r) _ ENNReal.ofReal_ne_top]
  rw [lintegral_finsetSum _ (fun s _ => Measurable.lintegral_prod_right' (hm s))]
  simp_rw [hswap]
  have hm_inner (s : Fin 4) : Measurable fun r : ℝ =>
      ENNReal.ofReal r *
        ∫⁻ x in {x : Fin (n + 1) → Plane | Noncrossing x},
          volume {u ∈ Icc (-1 : ℝ) 1 | rayFree x s r u} ∂(pathMeasure n) :=
    ENNReal.measurable_ofReal.mul ((measurable_raySlice_measure n s).lintegral_prod_left')
  rw [← lintegral_finsetSum _ (fun s _ => hm_inner s)]
  refine le_of_eq (lintegral_congr fun r => ?_)
  rw [← Finset.mul_sum]
  congr 1
  unfold rayMass
  exact (lintegral_finsetSum _ (fun s _ =>
    (measurable_raySlice_measure n s).comp (measurable_id.prodMk measurable_const))).symm

/-! ### Integral evaluations on the three radial shells -/

private lemma lintegral_ofReal_id_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ r in Ioc a b, ENNReal.ofReal r = ENNReal.ofReal ((b ^ 2 - a ^ 2) / 2) := by
  have hint : IntegrableOn (fun r : ℝ => r) (Ioc a b) volume :=
    continuous_id.integrableOn_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => ha.trans hr.1.le)]
  rw [← intervalIntegral.integral_of_le hab]
  congr 1
  exact integral_id

private lemma lintegral_ofReal_inv_sq_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ r in Ioc a b, ENNReal.ofReal (r ^ 2)⁻¹ = ENNReal.ofReal (a⁻¹ - b⁻¹) := by
  have hcont : ContinuousOn (fun r : ℝ => (r ^ 2)⁻¹) (Icc a b) :=
    fun r hr => ((continuous_pow 2).continuousAt.inv₀ (pow_ne_zero 2 (lt_of_lt_of_le ha hr.1).ne')).continuousWithinAt
  have hint : IntegrableOn (fun r : ℝ => (r ^ 2)⁻¹) (Ioc a b) volume :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun r => by positivity)]
  rw [← intervalIntegral.integral_of_le hab]
  congr 1
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ => -t⁻¹) (x ^ 2)⁻¹ x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le ha hx.1).ne'
    have hneg : HasDerivAt (fun t : ℝ => -t⁻¹) (-(-(x ^ 2)⁻¹)) x := (hasDerivAt_inv hx0).neg
    rwa [neg_neg] at hneg
  have hfun : IntervalIntegrable (fun r : ℝ => (r ^ 2)⁻¹) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hint
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hfun]
  ring

/-! ### Remaining hypotheses and main reduction theorem -/

private lemma raySurvival_le_of_sum_le {n : ℕ} {r B : ℝ}
    (h : ∫ x in {x : Fin (n + 1) → Plane | Noncrossing x},
      ((volume : Measure ℝ).real {u ∈ Icc (-1 : ℝ) 1 |
          ∀ i : Fin n, Disjoint (openSegment ℝ (x (Fin.last n)) (x (Fin.last n) + r • ![1, u]))
            (openSegment ℝ (x i.castSucc) (x i.succ))} +
        (volume : Measure ℝ).real {u ∈ Icc (-1 : ℝ) 1 |
          ∀ i : Fin n, Disjoint (openSegment ℝ (x (Fin.last n)) (x (Fin.last n) + r • ![-1, u]))
            (openSegment ℝ (x i.castSucc) (x i.succ))} +
        (volume : Measure ℝ).real {u ∈ Icc (-1 : ℝ) 1 |
          ∀ i : Fin n, Disjoint (openSegment ℝ (x (Fin.last n)) (x (Fin.last n) + r • ![u, 1]))
            (openSegment ℝ (x i.castSucc) (x i.succ))} +
        (volume : Measure ℝ).real {u ∈ Icc (-1 : ℝ) 1 |
          ∀ i : Fin n, Disjoint (openSegment ℝ (x (Fin.last n)) (x (Fin.last n) + r • ![u, -1]))
            (openSegment ℝ (x i.castSucc) (x i.succ))})
      ∂(Measure.pi fun _ : Fin (n + 1) => uniformSquare) ≤
      8 * simpleProbability n * B) :
    raySurvival n r ≤ B := by
  have hpos : 0 < 8 * simpleProbability n := by linarith [simpleProbability_pos n]
  unfold raySurvival pathMeasure
  rw [inv_mul_le_iff₀ hpos]
  have hsum : ∀ x : Fin (n + 1) → Plane,
      (∑ s : Fin 4, (volume : Measure ℝ).real {u ∈ Icc (-1 : ℝ) 1 | rayFree x s r u}) =
        (volume : Measure ℝ).real {u ∈ Icc (-1 : ℝ) 1 |
            ∀ i : Fin n, Disjoint (openSegment ℝ (x (Fin.last n)) (x (Fin.last n) + r • ![1, u]))
              (openSegment ℝ (x i.castSucc) (x i.succ))} +
          (volume : Measure ℝ).real {u ∈ Icc (-1 : ℝ) 1 |
            ∀ i : Fin n, Disjoint (openSegment ℝ (x (Fin.last n)) (x (Fin.last n) + r • ![-1, u]))
              (openSegment ℝ (x i.castSucc) (x i.succ))} +
          (volume : Measure ℝ).real {u ∈ Icc (-1 : ℝ) 1 |
            ∀ i : Fin n, Disjoint (openSegment ℝ (x (Fin.last n)) (x (Fin.last n) + r • ![u, 1]))
              (openSegment ℝ (x i.castSucc) (x i.succ))} +
          (volume : Measure ℝ).real {u ∈ Icc (-1 : ℝ) 1 |
            ∀ i : Fin n, Disjoint (openSegment ℝ (x (Fin.last n)) (x (Fin.last n) + r • ![u, -1]))
              (openSegment ℝ (x i.castSucc) (x i.succ))} := by
    intro x
    rw [Fin.sum_univ_four]
    rfl
  simp_rw [hsum]
  exact h

/-- Mesoscopic cubic ray-survival decay on the scaling window
`(n + 1) ^ (-1/2) ≤ r ≤ (n + 1) ^ (-1/4)`. -/
def H1 : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, ∀ r : ℝ,
    (Real.sqrt ((n : ℝ) + 1))⁻¹ ≤ r →
    r ≤ (Real.sqrt (Real.sqrt ((n : ℝ) + 1)))⁻¹ →
    ∫ x in {x : Fin (n + 1) → Plane | Noncrossing x},
      ((volume : Measure ℝ).real {u ∈ Icc (-1 : ℝ) 1 |
          ∀ i : Fin n, Disjoint (openSegment ℝ (x (Fin.last n)) (x (Fin.last n) + r • ![1, u]))
            (openSegment ℝ (x i.castSucc) (x i.succ))} +
        (volume : Measure ℝ).real {u ∈ Icc (-1 : ℝ) 1 |
          ∀ i : Fin n, Disjoint (openSegment ℝ (x (Fin.last n)) (x (Fin.last n) + r • ![-1, u]))
            (openSegment ℝ (x i.castSucc) (x i.succ))} +
        (volume : Measure ℝ).real {u ∈ Icc (-1 : ℝ) 1 |
          ∀ i : Fin n, Disjoint (openSegment ℝ (x (Fin.last n)) (x (Fin.last n) + r • ![u, 1]))
            (openSegment ℝ (x i.castSucc) (x i.succ))} +
        (volume : Measure ℝ).real {u ∈ Icc (-1 : ℝ) 1 |
          ∀ i : Fin n, Disjoint (openSegment ℝ (x (Fin.last n)) (x (Fin.last n) + r • ![u, -1]))
            (openSegment ℝ (x i.castSucc) (x i.succ))})
      ∂(Measure.pi fun _ : Fin (n + 1) => uniformSquare) ≤
      8 * simpleProbability n * (C₁ / (r * Real.sqrt ((n : ℝ) + 1)) ^ 3)

/-- Macroscopic `O(1 / (n + 1))` ray-survival tail at radius `(n + 1) ^ (-1/4)`. -/
def H2 : Prop :=
  ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ n : ℕ,
    ∫ x in {x : Fin (n + 1) → Plane | Noncrossing x},
      ((volume : Measure ℝ).real {u ∈ Icc (-1 : ℝ) 1 |
          ∀ i : Fin n,
            Disjoint (openSegment ℝ (x (Fin.last n))
              (x (Fin.last n) + (Real.sqrt (Real.sqrt ((n : ℝ) + 1)))⁻¹ • ![1, u]))
              (openSegment ℝ (x i.castSucc) (x i.succ))} +
        (volume : Measure ℝ).real {u ∈ Icc (-1 : ℝ) 1 |
          ∀ i : Fin n,
            Disjoint (openSegment ℝ (x (Fin.last n))
              (x (Fin.last n) + (Real.sqrt (Real.sqrt ((n : ℝ) + 1)))⁻¹ • ![-1, u]))
              (openSegment ℝ (x i.castSucc) (x i.succ))} +
        (volume : Measure ℝ).real {u ∈ Icc (-1 : ℝ) 1 |
          ∀ i : Fin n,
            Disjoint (openSegment ℝ (x (Fin.last n))
              (x (Fin.last n) + (Real.sqrt (Real.sqrt ((n : ℝ) + 1)))⁻¹ • ![u, 1]))
              (openSegment ℝ (x i.castSucc) (x i.succ))} +
        (volume : Measure ℝ).real {u ∈ Icc (-1 : ℝ) 1 |
          ∀ i : Fin n,
            Disjoint (openSegment ℝ (x (Fin.last n))
              (x (Fin.last n) + (Real.sqrt (Real.sqrt ((n : ℝ) + 1)))⁻¹ • ![u, -1]))
              (openSegment ℝ (x i.castSucc) (x i.succ))})
      ∂(Measure.pi fun _ : Fin (n + 1) => uniformSquare) ≤
      8 * simpleProbability n * (C₂ / ((n : ℝ) + 1))

/-- Main reduction: `H1` and `H2` imply `OMA.S_mo_156193.main`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_156193.main := by
  rintro ⟨C₁, hC₁, hH1'⟩ ⟨C₂, hC₂, hH2'⟩
  have hH1 : ∀ n : ℕ, ∀ r : ℝ,
      (Real.sqrt ((n : ℝ) + 1))⁻¹ ≤ r →
      r ≤ (Real.sqrt (Real.sqrt ((n : ℝ) + 1)))⁻¹ →
      raySurvival n r ≤ C₁ / (r * Real.sqrt ((n : ℝ) + 1)) ^ 3 :=
    fun n r h1 h2 => raySurvival_le_of_sum_le (hH1' n r h1 h2)
  have hH2 : ∀ n : ℕ,
      raySurvival n (Real.sqrt (Real.sqrt ((n : ℝ) + 1)))⁻¹ ≤ C₂ / ((n : ℝ) + 1) :=
    fun n => raySurvival_le_of_sum_le (hH2' n)
  refine ⟨4 + 8 * C₁ + 4 * C₂, by positivity, ?_⟩
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have : IsProbabilityMeasure (pathMeasure n) := isProbabilityMeasure_pathMeasure n
  have : IsProbabilityMeasure (pathMeasure (n + 1)) := isProbabilityMeasure_pathMeasure (n + 1)
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hN1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hs : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := by
    rw [Real.le_sqrt (by norm_num) hN.le]; linarith
  have hs_pos : 0 < Real.sqrt ((n : ℝ) + 1) := by linarith
  have hss : (1 : ℝ) ≤ Real.sqrt (Real.sqrt ((n : ℝ) + 1)) := by
    rw [Real.le_sqrt (by norm_num) hs_pos.le]; linarith
  have hss_pos : 0 < Real.sqrt (Real.sqrt ((n : ℝ) + 1)) := by linarith
  have hss_le_s : Real.sqrt (Real.sqrt ((n : ℝ) + 1)) ≤ Real.sqrt ((n : ℝ) + 1) := by
    rw [Real.sqrt_le_left hs_pos.le]
    nlinarith
  let r₀ : ℝ := (Real.sqrt ((n : ℝ) + 1))⁻¹
  let r₁ : ℝ := (Real.sqrt (Real.sqrt ((n : ℝ) + 1)))⁻¹
  have hr₀_pos : 0 < r₀ := inv_pos.mpr hs_pos
  have hr₀_le_r₁ : r₀ ≤ r₁ := inv_anti₀ hss_pos hss_le_s
  have hr₁_le_one : r₁ ≤ 1 := inv_le_one_of_one_le₀ hss
  have hsp_pos : 0 < simpleProbability n := simpleProbability_pos n
  have hcover : Ioc (0 : ℝ) 1 ⊆ (Ioc 0 r₀ ∪ Ioc r₀ r₁) ∪ Ioc r₁ 1 := by
    intro r hr
    by_cases h1 : r ≤ r₀
    · exact Or.inl (Or.inl ⟨hr.1, h1⟩)
    · by_cases h2 : r ≤ r₁
      · exact Or.inl (Or.inr ⟨lt_of_not_ge h1, h2⟩)
      · exact Or.inr ⟨lt_of_not_ge h2, hr.2⟩
  have hsplit :
      (∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal r * rayMass n r) ≤
        (∫⁻ r in Ioc 0 r₀, ENNReal.ofReal r * rayMass n r) +
        (∫⁻ r in Ioc r₀ r₁, ENNReal.ofReal r * rayMass n r) +
        (∫⁻ r in Ioc r₁ 1, ENNReal.ofReal r * rayMass n r) := by
    calc
      (∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal r * rayMass n r)
          ≤ ∫⁻ r in (Ioc 0 r₀ ∪ Ioc r₀ r₁) ∪ Ioc r₁ 1, ENNReal.ofReal r * rayMass n r :=
        lintegral_mono_set hcover
      _ ≤ (∫⁻ r in Ioc 0 r₀ ∪ Ioc r₀ r₁, ENNReal.ofReal r * rayMass n r) +
            (∫⁻ r in Ioc r₁ 1, ENNReal.ofReal r * rayMass n r) :=
        lintegral_union_le _ _ _
      _ ≤ (∫⁻ r in Ioc 0 r₀, ENNReal.ofReal r * rayMass n r) +
            (∫⁻ r in Ioc r₀ r₁, ENNReal.ofReal r * rayMass n r) +
            (∫⁻ r in Ioc r₁ 1, ENNReal.ofReal r * rayMass n r) := by
        gcongr
        exact lintegral_union_le _ _ _
  -- Piece 1: microscopic ball `(0, r₀]` (unconditional bound `4 / (n + 1)`).
  have hpiece1 :
      (∫⁻ r in Ioc 0 r₀, ENNReal.ofReal r * rayMass n r) ≤
        ENNReal.ofReal (4 / ((n : ℝ) + 1) * simpleProbability n) := by
    calc
      (∫⁻ r in Ioc 0 r₀, ENNReal.ofReal r * rayMass n r)
          ≤ ∫⁻ r in Ioc 0 r₀, ENNReal.ofReal r * ENNReal.ofReal (8 * simpleProbability n) := by
        refine setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun r _ => ?_)
        gcongr
        exact rayMass_le_eight_simpleProbability n r
      _ = (∫⁻ r in Ioc 0 r₀, ENNReal.ofReal r) * ENNReal.ofReal (8 * simpleProbability n) := by
        rw [lintegral_mul_const _ ENNReal.measurable_ofReal]
      _ = ENNReal.ofReal ((r₀ ^ 2 - 0 ^ 2) / 2) * ENNReal.ofReal (8 * simpleProbability n) := by
        rw [lintegral_ofReal_id_Ioc le_rfl hr₀_pos.le]
      _ = ENNReal.ofReal (4 / ((n : ℝ) + 1) * simpleProbability n) := by
        rw [← ENNReal.ofReal_mul (by nlinarith [sq_nonneg r₀])]
        congr 1
        dsimp [r₀]
        rw [inv_pow, Real.sq_sqrt hN.le]
        ring
  -- Piece 2: mesoscopic shell `(r₀, r₁]` via `H1`.
  have hpiece2 :
      (∫⁻ r in Ioc r₀ r₁, ENNReal.ofReal r * rayMass n r) ≤
        ENNReal.ofReal (8 * C₁ / ((n : ℝ) + 1) * simpleProbability n) := by
    let K : ℝ := 8 * simpleProbability n * C₁ / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1))
    have hK : 0 ≤ K := by unfold K; positivity
    calc
      (∫⁻ r in Ioc r₀ r₁, ENNReal.ofReal r * rayMass n r)
          ≤ ∫⁻ r in Ioc r₀ r₁, ENNReal.ofReal K * ENNReal.ofReal (r ^ 2)⁻¹ := by
        refine setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun r hr => ?_)
        rw [rayMass_eq_ofReal_raySurvival n r, ← ENNReal.ofReal_mul (hr₀_pos.trans hr.1).le,
          ← ENNReal.ofReal_mul hK]
        apply ENNReal.ofReal_le_ofReal
        have h1 := hH1 n r hr.1.le hr.2
        have hrpos : 0 < r := hr₀_pos.trans hr.1
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ r * (8 * simpleProbability n))
        have hsimp :
            r * (8 * simpleProbability n) * (C₁ / (r * Real.sqrt ((n : ℝ) + 1)) ^ 3) =
              K * (r ^ 2)⁻¹ := by
          dsimp [K]
          have hcube : (Real.sqrt ((n : ℝ) + 1)) ^ 3 = ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) := by
            rw [pow_succ, Real.sq_sqrt hN.le]
          rw [mul_pow, hcube]
          field_simp [hrpos.ne', hN.ne', hs_pos.ne']
        linarith
      _ = ENNReal.ofReal K * ∫⁻ r in Ioc r₀ r₁, ENNReal.ofReal (r ^ 2)⁻¹ := by
        rw [lintegral_const_mul' (ENNReal.ofReal K) _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal K * ENNReal.ofReal (r₀⁻¹ - r₁⁻¹) := by
        rw [lintegral_ofReal_inv_sq_Ioc hr₀_pos hr₀_le_r₁]
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal (Real.sqrt ((n : ℝ) + 1)) := by
        gcongr
        dsimp [r₀, r₁]
        rw [inv_inv, inv_inv]
        linarith
      _ = ENNReal.ofReal (8 * C₁ / ((n : ℝ) + 1) * simpleProbability n) := by
        rw [← ENNReal.ofReal_mul hK]
        congr 1
        dsimp [K]
        field_simp [hN.ne', hs_pos.ne']
  -- Piece 3: macroscopic shell `(r₁, 1]` via `H2` and antitonicity.
  have hpiece3 :
      (∫⁻ r in Ioc r₁ 1, ENNReal.ofReal r * rayMass n r) ≤
        ENNReal.ofReal (4 * C₂ / ((n : ℝ) + 1) * simpleProbability n) := by
    have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hr₀_pos hr₀_le_r₁
    calc
      (∫⁻ r in Ioc r₁ 1, ENNReal.ofReal r * rayMass n r)
          ≤ ∫⁻ r in Ioc r₁ 1,
              ENNReal.ofReal r * ENNReal.ofReal (8 * simpleProbability n * (C₂ / ((n : ℝ) + 1))) := by
        refine setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun r hr => ?_)
        gcongr
        rw [rayMass_eq_ofReal_raySurvival n r]
        apply ENNReal.ofReal_le_ofReal
        have hant := raySurvival_antitone n hr₁_pos hr.1.le
        have h2 := hH2 n
        exact mul_le_mul_of_nonneg_left (hant.trans h2) (by positivity)
      _ = (∫⁻ r in Ioc r₁ 1, ENNReal.ofReal r) *
            ENNReal.ofReal (8 * simpleProbability n * (C₂ / ((n : ℝ) + 1))) := by
        rw [lintegral_mul_const _ ENNReal.measurable_ofReal]
      _ = ENNReal.ofReal ((1 ^ 2 - r₁ ^ 2) / 2) *
            ENNReal.ofReal (8 * simpleProbability n * (C₂ / ((n : ℝ) + 1))) := by
        rw [lintegral_ofReal_id_Ioc hr₁_pos.le hr₁_le_one]
      _ ≤ ENNReal.ofReal (1 / 2) *
            ENNReal.ofReal (8 * simpleProbability n * (C₂ / ((n : ℝ) + 1))) := by
        gcongr
        nlinarith [sq_nonneg r₁]
      _ = ENNReal.ofReal (4 * C₂ / ((n : ℝ) + 1) * simpleProbability n) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
  -- Combine all three shells and divide by `simpleProbability n > 0`.
  have hcomb :
      pathMeasure (n + 1) {z : Fin (n + 2) → Plane | Noncrossing z} ≤
        ENNReal.ofReal ((4 + 8 * C₁ + 4 * C₂) / ((n : ℝ) + 1) * simpleProbability n) := by
    calc
      pathMeasure (n + 1) {z : Fin (n + 2) → Plane | Noncrossing z}
          ≤ ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal r * rayMass n r :=
        simpleProbability_succ_le_lintegral_rayMass n
      _ ≤ ENNReal.ofReal (4 / ((n : ℝ) + 1) * simpleProbability n) +
            ENNReal.ofReal (8 * C₁ / ((n : ℝ) + 1) * simpleProbability n) +
            ENNReal.ofReal (4 * C₂ / ((n : ℝ) + 1) * simpleProbability n) := by
        exact hsplit.trans (add_le_add (add_le_add hpiece1 hpiece2) hpiece3)
      _ = ENNReal.ofReal ((4 + 8 * C₁ + 4 * C₂) / ((n : ℝ) + 1) * simpleProbability n) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have hreal : simpleProbability (n + 1) ≤
      (4 + 8 * C₁ + 4 * C₂) / ((n : ℝ) + 1) * simpleProbability n := by
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hcomb
  change simpleProbability (n + 1) / simpleProbability n ≤
    (4 + 8 * C₁ + 4 * C₂) / ((n + 1 : ℕ) : ℝ)
  rw [Nat.cast_add, Nat.cast_one, div_le_iff₀ hsp_pos]
  exact hreal

end OMA.R_mo_156193_R4
