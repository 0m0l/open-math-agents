import OMAReductions.R_opg_rendezvous_on_a_line_R1_H1_R2
import Mathlib

/-!
# Grid comparison for two robots looking for each other on a line

Step H2 of the reduction opg-rendezvous-on-a-line.R1.H1.R2. It follows the proof of inequality (B.1) in Appendix B of
Steve Alpern, Donglei Du, Qiaoming Han and Pierre Leone, The exact value of the symmetric rendezvous on the line, v2,
11 December 2026, https://github.com/Duke1968/rendezvous-line-verification/releases/tag/v2.0.0

1. Every path is replaced by a walk of unit steps, which can only make the first meeting earlier.
2. The first step is absorbed into the private orientation, so every walk starts with a positive step.
3. The words of the first 22 steps are put into classes. The mass of class i is p i, and q i is the probability that
   its next step is positive.
4. Two draws from one class have met in none of the two parallel orders and start afresh after the common steps. This
   costs at least D on average. If the next step has probability q of being positive, it costs at least
   1 + D - 2 (D - 1) q (1 - q), because different next steps cost two on average.
5. All other meeting times are read off from the first 22 steps, and the pricing test is summed over all pairs of words.

Part 4 needs the walks as robot paths again, so a walk is also turned back into a path of speed one.
-/

namespace OMA.RendezvousGrid

open MeasureTheory OMA.S_opg_rendezvous_on_a_line Set
open scoped ENNReal NNReal Topology

/-! ### From continuous paths to unit steps -/

-- The lemmas up to exists_measurable_staircase_map are copied from a merged reduction (a step proof cannot import it).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-rendezvous-on-a-line.R1.H1.R1.lean

lemma floor_eq_iff_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ⌊x⌋₊ = n ↔ (n : ℝ) ≤ x ∧ x < (n : ℝ) + 1 := by
  constructor
  · rintro rfl
    exact ⟨Nat.floor_le hx, Nat.lt_floor_add_one x⟩
  · rintro ⟨h1, h2⟩
    exact (Nat.floor_eq_iff hx).mpr ⟨h1, h2⟩

lemma route_abs_sub_le (s : Route) (t₁ t₂ : ℝ≥0) :
    |s.val t₂ - s.val t₁| ≤ |(t₂ : ℝ) - (t₁ : ℝ)| := by
  have h := s.prop.2.dist_le_mul t₂ t₁
  simpa [Real.dist_eq, NNReal.dist_eq] using h

lemma rotU_mono (s : Route) : Monotone (fun t : ℝ≥0 => ((t : ℝ) + s.val t) / 2) := by
  intro t₁ t₂ hle
  have habs := route_abs_sub_le s t₁ t₂
  have hdiff : |(t₂ : ℝ) - (t₁ : ℝ)| = (t₂ : ℝ) - (t₁ : ℝ) :=
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))
  rw [hdiff, abs_le] at habs
  linarith

lemma rotV_mono (s : Route) : Monotone (fun t : ℝ≥0 => ((t : ℝ) - s.val t) / 2) := by
  intro t₁ t₂ hle
  have habs := route_abs_sub_le s t₁ t₂
  have hdiff : |(t₂ : ℝ) - (t₁ : ℝ)| = (t₂ : ℝ) - (t₁ : ℝ) :=
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))
  rw [hdiff, abs_le] at habs
  linarith

lemma rotU_nonneg (s : Route) (t : ℝ≥0) : 0 ≤ ((t : ℝ) + s.val t) / 2 := by
  have h0 : ((0 : ℝ≥0) : ℝ) + s.val 0 = 0 := by simp [s.prop.1]
  have hm := rotU_mono s (show (0 : ℝ≥0) ≤ t from bot_le)
  dsimp only at hm
  linarith

lemma rotV_nonneg (s : Route) (t : ℝ≥0) : 0 ≤ ((t : ℝ) - s.val t) / 2 := by
  have h0 : ((0 : ℝ≥0) : ℝ) - s.val 0 = 0 := by simp [s.prop.1]
  have hm := rotV_mono s (show (0 : ℝ≥0) ≤ t from bot_le)
  dsimp only at hm
  linarith

lemma rotU_sub_le (s : Route) {t₁ t₂ : ℝ≥0} (hle : t₁ ≤ t₂) :
    ((t₂ : ℝ) + s.val t₂) / 2 - ((t₁ : ℝ) + s.val t₁) / 2 ≤ (t₂ : ℝ) - (t₁ : ℝ) := by
  have hv := rotV_mono s hle
  dsimp only at hv
  linarith

lemma rotV_sub_le (s : Route) {t₁ t₂ : ℝ≥0} (hle : t₁ ≤ t₂) :
    ((t₂ : ℝ) - s.val t₂) / 2 - ((t₁ : ℝ) - s.val t₁) / 2 ≤ (t₂ : ℝ) - (t₁ : ℝ) := by
  have hu := rotU_mono s hle
  dsimp only at hu
  linarith

lemma continuous_rotU (s : Route) : Continuous (fun t : ℝ≥0 => ((t : ℝ) + s.val t) / 2) :=
  (NNReal.continuous_coe.add s.val.continuous).div_const 2

lemma continuous_rotV (s : Route) : Continuous (fun t : ℝ≥0 => ((t : ℝ) - s.val t) / 2) :=
  (NNReal.continuous_coe.sub s.val.continuous).div_const 2

lemma continuous_rotU_route (t : ℝ≥0) : Continuous (fun s : Route => ((t : ℝ) + s.val t) / 2) :=
  (continuous_const.add ((continuous_eval_const t).comp continuous_subtype_val)).div_const 2

lemma continuous_rotV_route (t : ℝ≥0) : Continuous (fun s : Route => ((t : ℝ) - s.val t) / 2) :=
  (continuous_const.sub ((continuous_eval_const t).comp continuous_subtype_val)).div_const 2

lemma hitsCell_iff_exists_rat (s : Route) (i j : ℕ) :
    (∃ t : ℝ≥0, ⌊((t : ℝ) + s.val t) / 2⌋₊ = i ∧ ⌊((t : ℝ) - s.val t) / 2⌋₊ = j) ↔
      ∃ q : ℚ≥0,
        (i : ℝ) ≤ (((q : ℝ≥0) : ℝ) + s.val (q : ℝ≥0)) / 2 ∧
        (((q : ℝ≥0) : ℝ) + s.val (q : ℝ≥0)) / 2 < (i : ℝ) + 1 ∧
        (j : ℝ) ≤ (((q : ℝ≥0) : ℝ) - s.val (q : ℝ≥0)) / 2 ∧
        (((q : ℝ≥0) : ℝ) - s.val (q : ℝ≥0)) / 2 < (j : ℝ) + 1 := by
  constructor
  · rintro ⟨t, hu, hv⟩
    rw [floor_eq_iff_nonneg (rotU_nonneg s t)] at hu
    rw [floor_eq_iff_nonneg (rotV_nonneg s t)] at hv
    have hopen : IsOpen {τ : ℝ≥0 |
        (((τ : ℝ) + s.val τ) / 2) < (i : ℝ) + 1 ∧
        (((τ : ℝ) - s.val τ) / 2) < (j : ℝ) + 1} :=
      (isOpen_lt (continuous_rotU s) continuous_const).inter
        (isOpen_lt (continuous_rotV s) continuous_const)
    have hmem : t ∈ {τ : ℝ≥0 |
        (((τ : ℝ) + s.val τ) / 2) < (i : ℝ) + 1 ∧
        (((τ : ℝ) - s.val τ) / 2) < (j : ℝ) + 1} := ⟨hu.2, hv.2⟩
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hopen t hmem
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + δ by linarith)
    have hq0 : (0 : ℚ) ≤ q := by
      have : (0 : ℝ) ≤ (q : ℝ) := le_trans t.coe_nonneg hq1.le
      exact_mod_cast this
    let qnn : ℚ≥0 := ⟨q, hq0⟩
    have hqcoe : ((qnn : ℝ≥0) : ℝ) = (q : ℝ) := rfl
    have htq : t ≤ (qnn : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, hqcoe]
      exact hq1.le
    have hdist : dist (qnn : ℝ≥0) t < δ := by
      rw [NNReal.dist_eq, hqcoe, abs_of_nonneg (by linarith)]
      linarith
    have hlt := hball hdist
    refine ⟨qnn, hu.1.trans (rotU_mono s htq), hlt.1, hv.1.trans (rotV_mono s htq), hlt.2⟩
  · rintro ⟨q, hu1, hu2, hv1, hv2⟩
    refine ⟨(q : ℝ≥0), ?_, ?_⟩
    · exact (floor_eq_iff_nonneg (rotU_nonneg s _) i).mpr ⟨hu1, hu2⟩
    · exact (floor_eq_iff_nonneg (rotV_nonneg s _) j).mpr ⟨hv1, hv2⟩

lemma measurableSet_hitsCell (i j : ℕ) :
    @MeasurableSet Route (borel Route)
      {s : Route | ∃ t : ℝ≥0, ⌊((t : ℝ) + s.val t) / 2⌋₊ = i ∧ ⌊((t : ℝ) - s.val t) / 2⌋₊ = j} := by
  let _ : MeasurableSpace Route := borel Route
  have _ : BorelSpace Route := ⟨rfl⟩
  have heq : {s : Route | ∃ t : ℝ≥0, ⌊((t : ℝ) + s.val t) / 2⌋₊ = i ∧ ⌊((t : ℝ) - s.val t) / 2⌋₊ = j} =
      ⋃ q : ℚ≥0,
        ({s : Route | (i : ℝ) ≤ (((q : ℝ≥0) : ℝ) + s.val (q : ℝ≥0)) / 2} ∩
         {s : Route | (((q : ℝ≥0) : ℝ) + s.val (q : ℝ≥0)) / 2 < (i : ℝ) + 1}) ∩
        ({s : Route | (j : ℝ) ≤ (((q : ℝ≥0) : ℝ) - s.val (q : ℝ≥0)) / 2} ∩
         {s : Route | (((q : ℝ≥0) : ℝ) - s.val (q : ℝ≥0)) / 2 < (j : ℝ) + 1}) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, hitsCell_iff_exists_rat]
    constructor
    · rintro ⟨q, h1, h2, h3, h4⟩; exact ⟨q, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    · rintro ⟨q, ⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨q, h1, h2, h3, h4⟩
  rw [heq]
  refine MeasurableSet.iUnion fun q => ?_
  have h1 : MeasurableSet {s : Route | (i : ℝ) ≤ (((q : ℝ≥0) : ℝ) + s.val (q : ℝ≥0)) / 2} :=
    (isClosed_le continuous_const (continuous_rotU_route (q : ℝ≥0))).measurableSet
  have h2 : MeasurableSet {s : Route | (((q : ℝ≥0) : ℝ) + s.val (q : ℝ≥0)) / 2 < (i : ℝ) + 1} :=
    (isOpen_lt (continuous_rotU_route (q : ℝ≥0)) continuous_const).measurableSet
  have h3 : MeasurableSet {s : Route | (j : ℝ) ≤ (((q : ℝ≥0) : ℝ) - s.val (q : ℝ≥0)) / 2} :=
    (isClosed_le continuous_const (continuous_rotV_route (q : ℝ≥0))).measurableSet
  have h4 : MeasurableSet {s : Route | (((q : ℝ≥0) : ℝ) - s.val (q : ℝ≥0)) / 2 < (j : ℝ) + 1} :=
    (isOpen_lt (continuous_rotV_route (q : ℝ≥0)) continuous_const).measurableSet
  exact (h1.inter h2).inter (h3.inter h4)

lemma hitsCell_diag_unique {s : Route} {i₁ j₁ i₂ j₂ : ℕ}
    (h1 : ∃ t : ℝ≥0, ⌊((t : ℝ) + s.val t) / 2⌋₊ = i₁ ∧ ⌊((t : ℝ) - s.val t) / 2⌋₊ = j₁)
    (h2 : ∃ t : ℝ≥0, ⌊((t : ℝ) + s.val t) / 2⌋₊ = i₂ ∧ ⌊((t : ℝ) - s.val t) / 2⌋₊ = j₂)
    (hsum : i₁ + j₁ = i₂ + j₂) :
    i₁ = i₂ := by
  obtain ⟨t₁, hu1, hv1⟩ := h1
  obtain ⟨t₂, hu2, hv2⟩ := h2
  rcases le_total t₁ t₂ with hle | hle
  · have hi : i₁ ≤ i₂ := hu1 ▸ hu2 ▸ Nat.floor_mono (rotU_mono s hle)
    have hj : j₁ ≤ j₂ := hv1 ▸ hv2 ▸ Nat.floor_mono (rotV_mono s hle)
    omega
  · have hi : i₂ ≤ i₁ := hu2 ▸ hu1 ▸ Nat.floor_mono (rotU_mono s hle)
    have hj : j₂ ≤ j₁ := hv2 ▸ hv1 ▸ Nat.floor_mono (rotV_mono s hle)
    omega

lemma floor_rotU_add_floor_rotV_bounds (s : Route) (k : ℕ) :
    ⌊(((k : ℝ≥0) : ℝ) + s.val (k : ℝ≥0)) / 2⌋₊ + ⌊(((k : ℝ≥0) : ℝ) - s.val (k : ℝ≥0)) / 2⌋₊ ≤ k ∧
      k ≤ ⌊(((k : ℝ≥0) : ℝ) + s.val (k : ℝ≥0)) / 2⌋₊ + ⌊(((k : ℝ≥0) : ℝ) - s.val (k : ℝ≥0)) / 2⌋₊ + 1 := by
  have hu_le : (⌊(((k : ℝ≥0) : ℝ) + s.val (k : ℝ≥0)) / 2⌋₊ : ℝ) ≤ (((k : ℝ≥0) : ℝ) + s.val (k : ℝ≥0)) / 2 :=
    Nat.floor_le (rotU_nonneg s _)
  have hv_le : (⌊(((k : ℝ≥0) : ℝ) - s.val (k : ℝ≥0)) / 2⌋₊ : ℝ) ≤ (((k : ℝ≥0) : ℝ) - s.val (k : ℝ≥0)) / 2 :=
    Nat.floor_le (rotV_nonneg s _)
  have hu_lt : (((k : ℝ≥0) : ℝ) + s.val (k : ℝ≥0)) / 2 < (⌊(((k : ℝ≥0) : ℝ) + s.val (k : ℝ≥0)) / 2⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hv_lt : (((k : ℝ≥0) : ℝ) - s.val (k : ℝ≥0)) / 2 < (⌊(((k : ℝ≥0) : ℝ) - s.val (k : ℝ≥0)) / 2⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hk_coe : ((k : ℝ≥0) : ℝ) = (k : ℝ) := by simp
  rw [hk_coe] at hu_le hv_le hu_lt hv_lt
  have h1 : ((⌊((k : ℝ) + s.val (k : ℝ≥0)) / 2⌋₊ + ⌊((k : ℝ) - s.val (k : ℝ≥0)) / 2⌋₊ : ℕ) : ℝ) ≤ (k : ℝ) := by
    push_cast; linarith
  have h2 : (k : ℝ) < ((⌊((k : ℝ) + s.val (k : ℝ≥0)) / 2⌋₊ + ⌊((k : ℝ) - s.val (k : ℝ≥0)) / 2⌋₊ + 2 : ℕ) : ℝ) := by
    push_cast; linarith
  have h1' : ⌊((k : ℝ) + s.val (k : ℝ≥0)) / 2⌋₊ + ⌊((k : ℝ) - s.val (k : ℝ≥0)) / 2⌋₊ ≤ k := by
    exact_mod_cast h1
  have h2' : k < ⌊((k : ℝ) + s.val (k : ℝ≥0)) / 2⌋₊ + ⌊((k : ℝ) - s.val (k : ℝ≥0)) / 2⌋₊ + 2 := by
    exact_mod_cast h2
  rw [hk_coe]
  omega

/-- **Continuous-to-Discrete Borel-Measurable Staircase Theorem:**
There exists a deterministic map `φ : Route → (ℕ → Bool)` whose length-`n` prefix
fibers `(fun s i => φ s i.val) ⁻¹' {u}` are Borel measurable for every `n : ℕ` and
`u : Fin n → Bool`, and whose induced integer walk `walk (φ s) k = ∑ i < k, ±1`
pointwise dominates `orientationMean f g` across all 4 local orientations `(a, b) ∈ {±1}²`. -/
theorem exists_measurable_staircase_map :
    ∃ φ : Route → (ℕ → Bool),
      (∀ (n : ℕ) (u : Fin n → Bool),
        @MeasurableSet Route (borel Route) ((fun s i => φ s i.val) ⁻¹' {u})) ∧
      ∀ f g : Route,
        let walk (w : ℕ → Bool) (k : ℕ) : ℤ :=
          ∑ i ∈ Finset.range k, if w i then (1 : ℤ) else -1
        let gHit (a b : ℤ) : ℝ≥0∞ :=
          ⨅ k : {k : ℕ // a * walk (φ f) k = 2 + b * walk (φ g) k}, (k.val : ℝ≥0∞)
        (gHit 1 1 + gHit 1 (-1) + gHit (-1) 1 + gHit (-1) (-1)) / 4 ≤
          orientationMean f g := by
  classical
  let _ : MeasurableSpace Route := borel Route
  have _ : BorelSpace Route := ⟨rfl⟩
  let rotU (s : Route) (t : ℝ≥0) : ℝ := ((t : ℝ) + s.val t) / 2
  let rotV (s : Route) (t : ℝ≥0) : ℝ := ((t : ℝ) - s.val t) / 2
  let hitsCell (s : Route) (i j : ℕ) : Prop :=
    ∃ t : ℝ≥0, ⌊rotU s t⌋₊ = i ∧ ⌊rotV s t⌋₊ = j
  let gridU (s : Route) (k : ℕ) : ℕ :=
    if hitsCell s ⌊rotU s (k : ℝ≥0)⌋₊ (k - ⌊rotU s (k : ℝ≥0)⌋₊) then
      ⌊rotU s (k : ℝ≥0)⌋₊
    else
      ⌊rotU s (k : ℝ≥0)⌋₊ + 1
  let gridStep (s : Route) (k : ℕ) : ℤ := 2 * (gridU s k : ℤ) - (k : ℤ)
  let gridBits (s : Route) (k : ℕ) : Bool := decide (gridU s (k + 1) = gridU s k + 1)
  have hgridU_zero : ∀ s : Route, gridU s 0 = 0 := by
    intro s
    have h0 : ⌊rotU s (0 : ℝ≥0)⌋₊ = 0 := by simp [rotU, s.prop.1]
    have hv0 : ⌊rotV s (0 : ℝ≥0)⌋₊ = 0 := by simp [rotV, s.prop.1]
    have hhit : hitsCell s 0 0 := ⟨0, h0, hv0⟩
    dsimp only [gridU]
    simp [h0, hhit]
  have hgridU_eq_of_hitsCell : ∀ {s : Route} {a b : ℕ}, hitsCell s a b → gridU s (a + b) = a := by
    intro s a b ⟨t₀, hua, hvb⟩
    set k := a + b
    set i := ⌊rotU s (k : ℝ≥0)⌋₊
    set j := ⌊rotV s (k : ℝ≥0)⌋₊
    have hkt : (k : ℝ≥0) ≤ t₀ := by
      rw [← NNReal.coe_le_coe]
      have ha : (a : ℝ) ≤ rotU s t₀ := hua ▸ Nat.floor_le (rotU_nonneg s t₀)
      have hb : (b : ℝ) ≤ rotV s t₀ := hvb ▸ Nat.floor_le (rotV_nonneg s t₀)
      have hsum : rotU s t₀ + rotV s t₀ = (t₀ : ℝ) := by dsimp only [rotU, rotV]; ring
      show ((a + b : ℕ) : ℝ) ≤ (t₀ : ℝ)
      push_cast; linarith
    have hia : i ≤ a := hua ▸ Nat.floor_mono (rotU_mono s hkt)
    have hjb : j ≤ b := hvb ▸ Nat.floor_mono (rotV_mono s hkt)
    have hbounds : i + j ≤ k ∧ k ≤ i + j + 1 := floor_rotU_add_floor_rotV_bounds s k
    dsimp only [gridU]
    by_cases heq : i = a
    · have hhit : hitsCell s i (k - i) := by
        have hsub : k - a = b := by omega
        rw [heq, hsub]
        exact ⟨t₀, hua, hvb⟩
      rw [if_pos hhit]
      exact heq
    · have hi_eq : i + 1 = a := by omega
      have hno : ¬ hitsCell s i (k - i) := by
        intro hhit
        have hsum_eq : i + (k - i) = a + b := by omega
        have := hitsCell_diag_unique hhit ⟨t₀, hua, hvb⟩ hsum_eq
        omega
      rw [if_neg hno]
      exact hi_eq
  have hgridU_step : ∀ (s : Route) (k : ℕ), gridU s k ≤ gridU s (k + 1) ∧ gridU s (k + 1) ≤ gridU s k + 1 := by
    intro s k
    set i₀ := ⌊rotU s (k : ℝ≥0)⌋₊
    set j₀ := ⌊rotV s (k : ℝ≥0)⌋₊
    set i₁ := ⌊rotU s ((k + 1 : ℕ) : ℝ≥0)⌋₊
    set j₁ := ⌊rotV s ((k + 1 : ℕ) : ℝ≥0)⌋₊
    have hk_le : (k : ℝ≥0) ≤ ((k + 1 : ℕ) : ℝ≥0) := by exact_mod_cast Nat.le_succ k
    have hi_le : i₀ ≤ i₁ := Nat.floor_mono (rotU_mono s hk_le)
    have hj_le : j₀ ≤ j₁ := Nat.floor_mono (rotV_mono s hk_le)
    have hk1r : (((k + 1 : ℕ) : ℝ≥0) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    have hkr : ((k : ℝ≥0) : ℝ) = (k : ℝ) := by simp
    have hi_up : i₁ ≤ i₀ + 1 := by
      have hstep : rotU s ((k + 1 : ℕ) : ℝ≥0) - rotU s (k : ℝ≥0) ≤
          (((k + 1 : ℕ) : ℝ≥0) : ℝ) - ((k : ℝ≥0) : ℝ) := rotU_sub_le s hk_le
      rw [hk1r, hkr] at hstep
      have hlt : rotU s (k : ℝ≥0) < (i₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2r : ((i₀ + 2 : ℕ) : ℝ) = (i₀ : ℝ) + 2 := by push_cast; rfl
      have hlt1 : rotU s ((k + 1 : ℕ) : ℝ≥0) < ((i₀ + 2 : ℕ) : ℝ) := by
        rw [h2r]; linarith
      have := (Nat.floor_lt (rotU_nonneg s ((k + 1 : ℕ) : ℝ≥0))).mpr hlt1
      change i₁ < i₀ + 2 at this
      omega
    have hj_up : j₁ ≤ j₀ + 1 := by
      have hstep : rotV s ((k + 1 : ℕ) : ℝ≥0) - rotV s (k : ℝ≥0) ≤
          (((k + 1 : ℕ) : ℝ≥0) : ℝ) - ((k : ℝ≥0) : ℝ) := rotV_sub_le s hk_le
      rw [hk1r, hkr] at hstep
      have hlt : rotV s (k : ℝ≥0) < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2r : ((j₀ + 2 : ℕ) : ℝ) = (j₀ : ℝ) + 2 := by push_cast; rfl
      have hlt1 : rotV s ((k + 1 : ℕ) : ℝ≥0) < ((j₀ + 2 : ℕ) : ℝ) := by
        rw [h2r]; linarith
      have := (Nat.floor_lt (rotV_nonneg s ((k + 1 : ℕ) : ℝ≥0))).mpr hlt1
      change j₁ < j₀ + 2 at this
      omega
    have hb0 : i₀ + j₀ ≤ k ∧ k ≤ i₀ + j₀ + 1 := floor_rotU_add_floor_rotV_bounds s k
    have hb1 : i₁ + j₁ ≤ k + 1 ∧ k + 1 ≤ i₁ + j₁ + 1 := floor_rotU_add_floor_rotV_bounds s (k + 1)
    dsimp only [gridU]
    by_cases h0 : hitsCell s i₀ (k - i₀)
    · rw [if_pos h0]
      by_cases hi_eq : i₁ = i₀
      · split_ifs <;> omega
      · have hi1_eq : i₁ = i₀ + 1 := by omega
        have h1 : hitsCell s i₁ (k + 1 - i₁) := by
          by_cases hsum0 : i₀ + j₀ = k
          · have hu0_ge : (i₀ : ℝ) ≤ rotU s (k : ℝ≥0) := Nat.floor_le (rotU_nonneg s _)
            have hv0_ge : (j₀ : ℝ) ≤ rotV s (k : ℝ≥0) := Nat.floor_le (rotV_nonneg s _)
            have hsum_r : rotU s (k : ℝ≥0) + rotV s (k : ℝ≥0) = (k : ℝ) := by
              dsimp only [rotU, rotV]; rw [hkr]; ring
            have hu0_eq : rotU s (k : ℝ≥0) = (i₀ : ℝ) := by
              have : (i₀ : ℝ) + (j₀ : ℝ) = (k : ℝ) := by exact_mod_cast hsum0
              linarith
            have hu1_le : rotU s ((k + 1 : ℕ) : ℝ≥0) ≤ (i₀ : ℝ) + 1 := by
              have hstep : rotU s ((k + 1 : ℕ) : ℝ≥0) - rotU s (k : ℝ≥0) ≤
                  (((k + 1 : ℕ) : ℝ≥0) : ℝ) - ((k : ℝ≥0) : ℝ) := rotU_sub_le s hk_le
              rw [hk1r, hkr] at hstep
              linarith
            have hu1_ge : (i₀ : ℝ) + 1 ≤ rotU s ((k + 1 : ℕ) : ℝ≥0) := by
              have hfl : (i₁ : ℝ) ≤ rotU s ((k + 1 : ℕ) : ℝ≥0) := Nat.floor_le (rotU_nonneg s _)
              have : (i₁ : ℝ) = (i₀ : ℝ) + 1 := by exact_mod_cast hi1_eq
              linarith
            have hv1_eq : rotV s ((k + 1 : ℕ) : ℝ≥0) = (j₀ : ℝ) := by
              have hsum1 : rotU s ((k + 1 : ℕ) : ℝ≥0) + rotV s ((k + 1 : ℕ) : ℝ≥0) = (k : ℝ) + 1 := by
                dsimp only [rotU, rotV]; rw [hk1r]; ring
              have : (i₀ : ℝ) + (j₀ : ℝ) = (k : ℝ) := by exact_mod_cast hsum0
              linarith
            have hj1_eq : j₁ = j₀ :=
              (floor_eq_iff_nonneg (rotV_nonneg s _) j₀).mpr
                ⟨show (j₀ : ℝ) ≤ rotV s _ by linarith, show rotV s _ < (j₀ : ℝ) + 1 by linarith⟩
            refine ⟨((k + 1 : ℕ) : ℝ≥0), rfl, ?_⟩
            have : k + 1 - i₁ = j₁ := by omega
            rw [this]
          · obtain ⟨tstar, hustar, hvstar⟩ := h0
            have hk1_le : tstar ≤ ((k + 1 : ℕ) : ℝ≥0) := by
              by_contra hgt
              push Not at hgt
              have : i₁ ≤ i₀ := hustar ▸ Nat.floor_mono (rotU_mono s hgt.le)
              omega
            have hj1_ge : k - i₀ ≤ j₁ := hvstar ▸ Nat.floor_mono (rotV_mono s hk1_le)
            have hj1_eq : j₁ = j₀ + 1 := by omega
            refine ⟨((k + 1 : ℕ) : ℝ≥0), rfl, ?_⟩
            have : k + 1 - i₁ = j₁ := by omega
            rw [this]
        rw [if_pos h1]
        omega
    · rw [if_neg h0]
      have hsum0 : i₀ + j₀ + 1 = k := by
        by_contra hne
        have heq : i₀ + j₀ = k := by omega
        exact h0 ⟨(k : ℝ≥0), rfl, by show j₀ = k - i₀; omega⟩
      by_cases hi_eq : i₁ = i₀
      · have h1 : ¬ hitsCell s i₁ (k + 1 - i₁) := by
          rintro ⟨t₂, hu2, hv2⟩
          have hkj2 : k + 1 - i₁ = j₀ + 2 := by omega
          rw [hi_eq] at hu2
          rw [hkj2] at hv2
          have hu2_lt : rotU s t₂ < (i₀ : ℝ) + 1 :=
            (floor_eq_iff_nonneg (rotU_nonneg s t₂) i₀).mp hu2 |>.2
          have hv2_ge : (j₀ : ℝ) + 2 ≤ rotV s t₂ := by
            have hfl : ((j₀ + 2 : ℕ) : ℝ) ≤ rotV s t₂ :=
              (floor_eq_iff_nonneg (rotV_nonneg s t₂) (j₀ + 2)).mp hv2 |>.1
            push_cast at hfl; linarith
          have hv0_lt : rotV s (k : ℝ≥0) < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one _
          have hkt2 : (k : ℝ≥0) ≤ t₂ := by
            by_contra hgt
            push Not at hgt
            have : rotV s t₂ ≤ rotV s (k : ℝ≥0) := rotV_mono s hgt.le
            linarith
          have hmem_Icc : ((j₀ : ℝ) + 1) ∈ Set.Icc (rotV s (k : ℝ≥0)) (rotV s t₂) :=
            ⟨hv0_lt.le, by linarith⟩
          obtain ⟨t₁, ht1_mem, ht1_eq⟩ := intermediate_value_Icc hkt2
            (continuous_rotV s).continuousOn hmem_Icc
          have hu1_ge : (i₀ : ℝ) ≤ rotU s t₁ :=
            (Nat.floor_le (rotU_nonneg s (k : ℝ≥0))).trans (rotU_mono s ht1_mem.1)
          have hu1_lt : rotU s t₁ < (i₀ : ℝ) + 1 :=
            lt_of_le_of_lt (rotU_mono s ht1_mem.2) hu2_lt
          have hhit : hitsCell s i₀ (k - i₀) := by
            refine ⟨t₁, (floor_eq_iff_nonneg (rotU_nonneg s t₁) i₀).mpr ⟨hu1_ge, hu1_lt⟩, ?_⟩
            have : k - i₀ = j₀ + 1 := by omega
            rw [this]
            exact (floor_eq_iff_nonneg (rotV_nonneg s t₁) (j₀ + 1)).mpr
              ⟨by push_cast; linarith, by push_cast; linarith⟩
          exact h0 hhit
        rw [if_neg h1]
        omega
      · split_ifs <;> omega
  have hwalk_eq : ∀ (s : Route) (k : ℕ),
      (∑ i ∈ Finset.range k, if gridBits s i then (1 : ℤ) else -1) = gridStep s k := by
    intro s k
    induction k with
    | zero => simp [gridStep, hgridU_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have ⟨h1, h2⟩ := hgridU_step s k
      dsimp only [gridBits, gridStep]
      by_cases heq : gridU s (k + 1) = gridU s k + 1
      · simp [heq]; omega
      · have h0 : gridU s (k + 1) = gridU s k := by omega
        simp [h0]; omega
  have hmeas_gridU : ∀ k : ℕ, Measurable (fun s : Route => gridU s k) := by
    intro k
    refine measurable_to_countable' fun n => ?_
    have heq : (fun s : Route => gridU s k) ⁻¹' {n} =
        ({s : Route | ⌊rotU s (k : ℝ≥0)⌋₊ = n} ∩ {s : Route | hitsCell s n (k - n)}) ∪
        ⋃ (m : ℕ) (_ : m + 1 = n),
          ({s : Route | ⌊rotU s (k : ℝ≥0)⌋₊ = m} ∩ {s : Route | hitsCell s m (k - m)}ᶜ) := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_compl_iff]
      change ((if hitsCell s ⌊rotU s (k : ℝ≥0)⌋₊ (k - ⌊rotU s (k : ℝ≥0)⌋₊) then
        ⌊rotU s (k : ℝ≥0)⌋₊ else ⌊rotU s (k : ℝ≥0)⌋₊ + 1) = n) ↔ _
      constructor
      · intro h
        split_ifs at h with hh
        · left; exact ⟨h, h ▸ hh⟩
        · right; exact ⟨⌊rotU s (k : ℝ≥0)⌋₊, h, rfl, hh⟩
      · rintro (⟨h1, h2⟩ | ⟨m, rfl, h1, h2⟩)
        · rw [if_pos (h1.symm ▸ h2), h1]
        · rw [if_neg (h1.symm ▸ h2), h1]
    rw [heq]
    have hfloor : ∀ m : ℕ, MeasurableSet {s : Route | ⌊rotU s (k : ℝ≥0)⌋₊ = m} := fun m =>
      (Nat.measurable_floor.comp (continuous_rotU_route (k : ℝ≥0)).measurable)
        (measurableSet_singleton m)
    refine ((hfloor n).inter (measurableSet_hitsCell n (k - n))).union ?_
    refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => ?_
    exact (hfloor m).inter (measurableSet_hitsCell m (k - m)).compl
  have hmeas_bits : ∀ k : ℕ, Measurable (fun s : Route => gridBits s k) := fun k =>
    (measurable_of_countable (fun p : ℕ × ℕ => decide (p.1 = p.2 + 1))).comp
      ((hmeas_gridU (k + 1)).prodMk (hmeas_gridU k))
  have hdom_pair : ∀ {a b : ℤ}, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → ∀ f g : Route,
      (⨅ k : {k : ℕ // a * gridStep f k = 2 + b * gridStep g k}, (k.val : ℝ≥0∞)) ≤
        firstHit (a : ℝ) (b : ℝ) f g := by
    intro a b ha hb f g
    refine le_iInf fun ⟨t₀, ht₀⟩ => ?_
    set uf := rotU f t₀
    set vf := rotV f t₀
    set ug := rotU g t₀
    set vg := rotV g t₀
    have huf0 : 0 ≤ uf := rotU_nonneg f t₀
    have hvf0 : 0 ≤ vf := rotV_nonneg f t₀
    have hug0 : 0 ≤ ug := rotU_nonneg g t₀
    have hvg0 : 0 ≤ vg := rotV_nonneg g t₀
    have hsumf : uf + vf = (t₀ : ℝ) := by dsimp only [uf, vf, rotU, rotV]; ring
    have hsubf : uf - vf = f.val t₀ := by dsimp only [uf, vf, rotU, rotV]; ring
    have hsumg : ug + vg = (t₀ : ℝ) := by dsimp only [ug, vg, rotU, rotV]; ring
    have hsubg : ug - vg = g.val t₀ := by dsimp only [ug, vg, rotU, rotV]; ring
    set k : ℕ := ⌊uf⌋₊ + ⌊vf⌋₊
    have hk_le_t : (k : ℝ≥0∞) ≤ (t₀ : ℝ≥0∞) := by
      have hk_real : (k : ℝ) ≤ (t₀ : ℝ) := by
        have h1 : (⌊uf⌋₊ : ℝ) ≤ uf := Nat.floor_le huf0
        have h2 : (⌊vf⌋₊ : ℝ) ≤ vf := Nat.floor_le hvf0
        show ((⌊uf⌋₊ + ⌊vf⌋₊ : ℕ) : ℝ) ≤ (t₀ : ℝ)
        push_cast; linarith
      have hk_nn : (k : ℝ≥0) ≤ t₀ := by exact_mod_cast hk_real
      exact_mod_cast hk_nn
    have hgf : gridU f k = ⌊uf⌋₊ := hgridU_eq_of_hitsCell ⟨t₀, rfl, rfl⟩
    have hstepf : gridStep f k = (⌊uf⌋₊ : ℤ) - (⌊vf⌋₊ : ℤ) := by
      dsimp only [gridStep]; rw [hgf]; omega
    have hhit_k : a * gridStep f k = 2 + b * gridStep g k := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · have huf_eq : uf = ug + 1 := by push_cast at ht₀; linarith
        have hvg_eq : vg = vf + 1 := by push_cast at ht₀; linarith
        have hf1 : ⌊uf⌋₊ = ⌊ug⌋₊ + 1 := by rw [huf_eq, Nat.floor_add_one hug0]
        have hf2 : ⌊vg⌋₊ = ⌊vf⌋₊ + 1 := by rw [hvg_eq, Nat.floor_add_one hvf0]
        have hk_g : ⌊ug⌋₊ + ⌊vg⌋₊ = k := by omega
        have hgg : gridU g k = ⌊ug⌋₊ := by rw [← hk_g]; exact hgridU_eq_of_hitsCell ⟨t₀, rfl, rfl⟩
        have hstepg : gridStep g k = (⌊ug⌋₊ : ℤ) - (⌊vg⌋₊ : ℤ) := by
          dsimp only [gridStep]; rw [hgg]; omega
        omega
      · have huf_eq : uf = vg + 1 := by push_cast at ht₀; linarith
        have hug_eq : ug = vf + 1 := by push_cast at ht₀; linarith
        have hf1 : ⌊uf⌋₊ = ⌊vg⌋₊ + 1 := by rw [huf_eq, Nat.floor_add_one hvg0]
        have hf2 : ⌊ug⌋₊ = ⌊vf⌋₊ + 1 := by rw [hug_eq, Nat.floor_add_one hvf0]
        have hk_g : ⌊ug⌋₊ + ⌊vg⌋₊ = k := by omega
        have hgg : gridU g k = ⌊ug⌋₊ := by rw [← hk_g]; exact hgridU_eq_of_hitsCell ⟨t₀, rfl, rfl⟩
        have hstepg : gridStep g k = (⌊ug⌋₊ : ℤ) - (⌊vg⌋₊ : ℤ) := by
          dsimp only [gridStep]; rw [hgg]; omega
        omega
      · have hvf_eq : vf = ug + 1 := by push_cast at ht₀; linarith
        have hvg_eq : vg = uf + 1 := by push_cast at ht₀; linarith
        have hf1 : ⌊vf⌋₊ = ⌊ug⌋₊ + 1 := by rw [hvf_eq, Nat.floor_add_one hug0]
        have hf2 : ⌊vg⌋₊ = ⌊uf⌋₊ + 1 := by rw [hvg_eq, Nat.floor_add_one huf0]
        have hk_g : ⌊ug⌋₊ + ⌊vg⌋₊ = k := by omega
        have hgg : gridU g k = ⌊ug⌋₊ := by rw [← hk_g]; exact hgridU_eq_of_hitsCell ⟨t₀, rfl, rfl⟩
        have hstepg : gridStep g k = (⌊ug⌋₊ : ℤ) - (⌊vg⌋₊ : ℤ) := by
          dsimp only [gridStep]; rw [hgg]; omega
        omega
      · have hvf_eq : vf = vg + 1 := by push_cast at ht₀; linarith
        have hug_eq : ug = uf + 1 := by push_cast at ht₀; linarith
        have hf1 : ⌊vf⌋₊ = ⌊vg⌋₊ + 1 := by rw [hvf_eq, Nat.floor_add_one hvg0]
        have hf2 : ⌊ug⌋₊ = ⌊uf⌋₊ + 1 := by rw [hug_eq, Nat.floor_add_one huf0]
        have hk_g : ⌊ug⌋₊ + ⌊vg⌋₊ = k := by omega
        have hgg : gridU g k = ⌊ug⌋₊ := by rw [← hk_g]; exact hgridU_eq_of_hitsCell ⟨t₀, rfl, rfl⟩
        have hstepg : gridStep g k = (⌊ug⌋₊ : ℤ) - (⌊vg⌋₊ : ℤ) := by
          dsimp only [gridStep]; rw [hgg]; omega
        omega
    exact (iInf_le (fun m : {k : ℕ // a * gridStep f k = 2 + b * gridStep g k} => (m.val : ℝ≥0∞))
      ⟨k, hhit_k⟩).trans hk_le_t
  have hmeas_prefix : ∀ (n : ℕ) (u : Fin n → Bool),
      MeasurableSet ((fun (s : Route) (i : Fin n) => gridBits s i.val) ⁻¹' {u}) := by
    intro n u
    have heq : (fun (s : Route) (i : Fin n) => gridBits s i.val) ⁻¹' {u} =
        ⋂ i : Fin n, (fun s : Route => gridBits s i.val) ⁻¹' {u i} := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun i => (hmeas_bits i.val) (measurableSet_singleton (u i))
  refine ⟨gridBits, hmeas_prefix, fun f g => ?_⟩
  dsimp only
  have hinf_le : ∀ {a b : ℤ}, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
      (⨅ k : {k : ℕ // a * (∑ i ∈ Finset.range k, if gridBits f i then (1 : ℤ) else -1) =
          2 + b * (∑ i ∈ Finset.range k, if gridBits g i then (1 : ℤ) else -1)}, (k.val : ℝ≥0∞)) ≤
        firstHit (a : ℝ) (b : ℝ) f g := by
    intro a b ha hb
    refine le_trans ?_ (hdom_pair ha hb f g)
    refine le_iInf fun ⟨k, hk⟩ => ?_
    exact iInf_le
      (fun m : {k : ℕ // a * (∑ i ∈ Finset.range k, if gridBits f i then (1 : ℤ) else -1) =
          2 + b * (∑ i ∈ Finset.range k, if gridBits g i then (1 : ℤ) else -1)} => (m.val : ℝ≥0∞))
      ⟨k, by rw [hwalk_eq f k, hwalk_eq g k]; exact hk⟩
  unfold orientationMean
  have h11 := hinf_le (a := 1) (b := 1) (Or.inl rfl) (Or.inl rfl)
  have h1m := hinf_le (a := 1) (b := -1) (Or.inl rfl) (Or.inr rfl)
  have hm1 := hinf_le (a := -1) (b := 1) (Or.inr rfl) (Or.inl rfl)
  have hmm := hinf_le (a := -1) (b := -1) (Or.inr rfl) (Or.inr rfl)
  norm_num at h11 h1m hm1 hmm
  exact ENNReal.div_le_div_right (add_le_add (add_le_add (add_le_add h11 h1m) hm1) hmm) 4

/-! ### Unit-step walks -/

/-- Position after k unit steps. -/
def walk (w : ℕ → Bool) (k : ℕ) : ℤ := ∑ i ∈ Finset.range k, if w i then (1 : ℤ) else -1

/-- First meeting step of two walks with orientations a and b. -/
noncomputable def gh (a b : ℤ) (w₁ w₂ : ℕ → Bool) : ℝ≥0∞ :=
  ⨅ k : {k : ℕ // a * walk w₁ k = 2 + b * walk w₂ k}, (k.val : ℝ≥0∞)

/-- The two parallel orders together. -/
noncomputable def dir (w₁ w₂ : ℕ → Bool) : ℝ≥0∞ := gh 1 1 w₁ w₂ + gh (-1) (-1) w₁ w₂

/-- The two opposite orders together. -/
noncomputable def opp (w₁ w₂ : ℕ → Bool) : ℝ≥0∞ := gh 1 (-1) w₁ w₂ + gh (-1) 1 w₁ w₂

def flip (w : ℕ → Bool) : ℕ → Bool := fun i => !w i

def sh (l : ℕ) (w : ℕ → Bool) : ℕ → Bool := fun i => w (l + i)

/-- Absorb the first step into the orientation. -/
def canon (w : ℕ → Bool) : ℕ → Bool := if w 0 = true then w else flip w

lemma walk_zero (w : ℕ → Bool) : walk w 0 = 0 := by simp [walk]

lemma walk_succ (w : ℕ → Bool) (k : ℕ) : walk w (k + 1) = walk w k + if w k then 1 else -1 := by
  simp [walk, Finset.sum_range_succ]

lemma walk_flip (w : ℕ → Bool) (k : ℕ) : walk (flip w) k = -walk w k := by
  induction k with
  | zero => simp [walk_zero]
  | succ k ih => rw [walk_succ, walk_succ, ih, flip]; cases w k <;> simp <;> ring

lemma walk_add (w : ℕ → Bool) (l k : ℕ) : walk w (l + k) = walk w l + walk (sh l w) k := by
  induction k with
  | zero => simp [walk_zero]
  | succ k ih => rw [← add_assoc, walk_succ, walk_succ, ih, sh]; ring

lemma walk_congr {w₁ w₂ : ℕ → Bool} {k : ℕ} (h : ∀ i < k, w₁ i = w₂ i) : walk w₁ k = walk w₂ k := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.1 hi)]

lemma walk_bound (w : ℕ → Bool) (k : ℕ) : -(k : ℤ) ≤ walk w k ∧ walk w k ≤ k := by
  induction k with
  | zero => simp [walk_zero]
  | succ k ih => rw [walk_succ]; cases w k <;> simp <;> omega

lemma gh_le {a b : ℤ} {w₁ w₂ : ℕ → Bool} {k : ℕ} (h : a * walk w₁ k = 2 + b * walk w₂ k) :
    gh a b w₁ w₂ ≤ k :=
  iInf_le (fun k : {k : ℕ // a * walk w₁ k = 2 + b * walk w₂ k} => (k.val : ℝ≥0∞)) ⟨k, h⟩

lemma gh_flip_left (a b : ℤ) (w₁ w₂ : ℕ → Bool) : gh a b (flip w₁) w₂ = gh (-a) b w₁ w₂ := by
  apply le_antisymm
  · exact le_iInf fun ⟨k, hk⟩ => gh_le (by rw [walk_flip]; linarith)
  · exact le_iInf fun ⟨k, hk⟩ => gh_le (by rw [walk_flip] at hk; linarith)

lemma gh_flip_right (a b : ℤ) (w₁ w₂ : ℕ → Bool) : gh a b w₁ (flip w₂) = gh a (-b) w₁ w₂ := by
  apply le_antisymm
  · exact le_iInf fun ⟨k, hk⟩ => gh_le (by rw [walk_flip]; linarith)
  · exact le_iInf fun ⟨k, hk⟩ => gh_le (by rw [walk_flip] at hk; linarith)

lemma canon_zero (w : ℕ → Bool) : canon w 0 = true := by
  unfold canon
  split_ifs with h
  · exact h
  · simp [flip, h]

lemma sum_canon (w₁ w₂ : ℕ → Bool) :
    dir (canon w₁) (canon w₂) + opp (canon w₁) (canon w₂) = dir w₁ w₂ + opp w₁ w₂ := by
  unfold canon dir opp
  split_ifs <;> simp only [gh_flip_left, gh_flip_right, neg_neg] <;> ring

/-- After l common steps the parallel orders start afresh. -/
lemma gh_shift {a : ℤ} {l : ℕ} {w₁ w₂ : ℕ → Bool} (h : ∀ i < l, w₁ i = w₂ i) :
    (l : ℝ≥0∞) + gh a a (sh l w₁) (sh l w₂) ≤ gh a a w₁ w₂ := by
  refine le_iInf fun ⟨k, hk⟩ => ?_
  have hlk : l ≤ k := by
    by_contra hlt
    push Not at hlt
    rw [walk_congr (fun i hi => h i (hi.trans hlt))] at hk
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hlk
  have hm : a * walk (sh l w₁) m = 2 + a * walk (sh l w₂) m := by
    rw [walk_add, walk_add, walk_congr h, mul_add, mul_add] at hk
    omega
  have h1 : gh a a (sh l w₁) (sh l w₂) ≤ (m : ℝ≥0∞) := gh_le hm
  push_cast
  gcongr

lemma dir_shift {l : ℕ} {w₁ w₂ : ℕ → Bool} (h : ∀ i < l, w₁ i = w₂ i) :
    (2 * l : ℝ≥0∞) + dir (sh l w₁) (sh l w₂) ≤ dir w₁ w₂ := by
  have h1 := add_le_add (gh_shift (a := 1) h) (gh_shift (a := -1) h)
  refine le_trans (le_of_eq ?_) h1
  unfold dir
  ring

/-- Opposite first steps: one order meets at step one, the other needs at least three steps. -/
lemma dir_opposite {w₁ w₂ : ℕ → Bool} (h : w₁ 0 ≠ w₂ 0) : (4 : ℝ≥0∞) ≤ dir w₁ w₂ := by
  have low : ∀ (a : ℤ) (n : ℕ), (∀ k < n, a * walk w₁ k ≠ 2 + a * walk w₂ k) → (n : ℝ≥0∞) ≤ gh a a w₁ w₂ := by
    intro a n hn
    refine le_iInf fun ⟨k, hk⟩ => ?_
    have : n ≤ k := by
      by_contra hlt
      push Not at hlt
      exact hn k hlt hk
    exact_mod_cast this
  have e1 : ∀ w : ℕ → Bool, walk w 1 = if w 0 then 1 else -1 := fun w => by
    rw [walk_succ, walk_zero, zero_add]
  have e2 : ∀ w : ℕ → Bool, walk w 2 = (if w 0 then 1 else -1) + if w 1 then 1 else -1 := fun w => by
    rw [walk_succ, e1]
  have key : ∀ a : ℤ, a = 1 ∨ a = -1 → (w₁ 0 = decide (a = 1)) → (3 : ℕ) + (1 : ℕ) ≤ dir w₁ w₂ := by
    intro a ha hw
    have hw2 : w₂ 0 = !decide (a = 1) := by
      rw [← hw]; revert h; cases w₁ 0 <;> cases w₂ 0 <;> simp
    have h3 := low (-a) 3 (by
      intro k hk
      interval_cases k
      · simp [walk_zero]
      · rw [e1, e1, hw, hw2]; rcases ha with rfl | rfl <;> simp
      · rw [e2, e2, hw, hw2]
        rcases ha with rfl | rfl <;> cases w₁ 1 <;> cases w₂ 1 <;> simp)
    have h1 := low a 1 (by
      intro k hk
      interval_cases k
      simp [walk_zero])
    unfold dir
    rcases ha with rfl | rfl
    · rw [add_comm (gh 1 1 w₁ w₂)]; exact add_le_add h3 h1
    · exact add_le_add (by simpa using h3) h1
  have h4 : ((3 : ℕ) + (1 : ℕ) : ℝ≥0∞) = 4 := by norm_num
  rw [← h4]
  cases h0 : w₁ 0
  · exact key (-1) (Or.inr rfl) (by rw [h0]; decide)
  · exact key 1 (Or.inl rfl) (by rw [h0]; decide)

/-! ### Measurability -/

lemma measurable_sh (l : ℕ) : Measurable (sh l) := measurable_pi_lambda _ fun i => measurable_pi_apply (l + i)

lemma measurable_canon : Measurable canon := by
  have h0 : MeasurableSet {w : ℕ → Bool | w 0 = true} :=
    (measurable_pi_apply (X := fun _ : ℕ => Bool) 0) (measurableSet_singleton true)
  have hf : Measurable flip :=
    measurable_pi_lambda _ fun i => (measurable_of_countable (fun b : Bool => !b)).comp (measurable_pi_apply i)
  exact Measurable.ite h0 measurable_id hf

/-! ### A walk as a robot path -/

/-- Part of the unit interval [i, i+1] covered by time t. -/
noncomputable def ramp (i : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (t - i))

noncomputable def partialPath (n : ℕ) (w : ℕ → Bool) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (if w i then (1 : ℝ) else -1) * ramp i t

lemma ramp_zero {i : ℕ} {t : ℝ} (h : t ≤ i) : ramp i t = 0 := by
  unfold ramp
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

lemma ramp_one {i : ℕ} {t : ℝ} (h : (i : ℝ) + 1 ≤ t) : ramp i t = 1 := by
  unfold ramp
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma ramp_mono (i : ℕ) : Monotone (ramp i) := fun s t h => by
  unfold ramp
  exact max_le_max le_rfl (min_le_min le_rfl (by linarith))

lemma sum_ramp (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : ∑ i ∈ Finset.range n, ramp i t = min (n : ℝ) t := by
  induction n with
  | zero => simp [ht]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold ramp
    push_cast
    rcases le_total t n with h | h
    · rw [min_eq_right h, min_eq_right (by linarith : t ≤ (n : ℝ) + 1), min_eq_right (by linarith),
        max_eq_left (by linarith)]; ring
    · rcases le_total t (n + 1) with h2 | h2
      · rw [min_eq_left h, min_eq_right h2, min_eq_right (by linarith), max_eq_right (by linarith)]; ring
      · rw [min_eq_left h, min_eq_left h2, min_eq_left (by linarith), max_eq_right zero_le_one]

lemma partialPath_stable {n m : ℕ} (hnm : n ≤ m) (w : ℕ → Bool) {t : ℝ} (ht : t ≤ n) :
    partialPath m w t = partialPath n w t := by
  unfold partialPath
  symm
  apply Finset.sum_subset (Finset.range_mono hnm)
  intro i _ hi
  have : n ≤ i := by simpa using hi
  rw [ramp_zero (ht.trans (by exact_mod_cast this)), mul_zero]

lemma partialPath_lip (n : ℕ) (w : ℕ → Bool) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |partialPath n w t - partialPath n w s| ≤ t - s := by
  unfold partialPath
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ i ∈ Finset.range n, |(if w i then (1 : ℝ) else -1) * ramp i t - (if w i then (1 : ℝ) else -1) * ramp i s|
      = ramp i t - ramp i s := by
    intro i _
    rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.2 (ramp_mono i hst))]
    cases w i <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, sum_ramp n (hs.trans hst), sum_ramp n hs]
  rcases le_total (n : ℝ) t with h | h <;> rcases le_total (n : ℝ) s with h' | h' <;> simp [h, h'] <;> linarith

noncomputable def pathVal (w : ℕ → Bool) (t : ℝ≥0) : ℝ := partialPath (⌊t⌋₊ + 1) w t

lemma pathVal_eq (w : ℕ → Bool) {t : ℝ≥0} {n : ℕ} (h : (t : ℝ) ≤ n) : pathVal w t = partialPath n w t := by
  have h1 : (t : ℝ) ≤ ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by
    have := (Nat.lt_floor_add_one t).le
    exact_mod_cast this
  unfold pathVal
  rcases le_total n (⌊t⌋₊ + 1) with h2 | h2
  · exact partialPath_stable h2 w h
  · exact (partialPath_stable h2 w h1).symm

lemma continuous_partialPath (n : ℕ) : Continuous fun p : (ℕ → Bool) × ℝ≥0 => partialPath n p.1 p.2 := by
  unfold partialPath ramp
  refine continuous_finsetSum _ fun i _ => ?_
  refine Continuous.mul ?_ (by fun_prop)
  exact (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp
    ((continuous_apply i).comp continuous_fst)

lemma continuous_pathVal : Continuous fun p : (ℕ → Bool) × ℝ≥0 => pathVal p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨w, t⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (t : ℝ)
  have h : ∀ᶠ p : (ℕ → Bool) × ℝ≥0 in 𝓝 (w, t), pathVal p.1 p.2 = partialPath n p.1 p.2 := by
    have : ∀ᶠ p : (ℕ → Bool) × ℝ≥0 in 𝓝 (w, t), (p.2 : ℝ) < n :=
      (NNReal.continuous_coe.comp continuous_snd).continuousAt.eventually (gt_mem_nhds hn)
    exact this.mono fun p hp => pathVal_eq p.1 hp.le
  exact ((continuous_partialPath n).continuousAt).congr (h.mono fun _ hp => hp.symm)

lemma pathVal_nat (w : ℕ → Bool) (k : ℕ) : pathVal w (k : ℝ≥0) = walk w k := by
  rw [pathVal_eq w (n := k) (by simp)]
  unfold partialPath walk
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have : i + 1 ≤ k := Finset.mem_range.1 hi
  rw [ramp_one (by exact_mod_cast this)]
  cases w i <;> simp

noncomputable def toRoute (w : ℕ → Bool) : Route :=
  ⟨⟨pathVal w, continuous_pathVal.comp (Continuous.prodMk_right w)⟩, by
    refine ⟨?_, ?_⟩
    · have := pathVal_nat w 0
      simpa [walk_zero] using this
    · apply LipschitzWith.of_dist_le_mul
      have key : ∀ s t : ℝ≥0, s ≤ t → |pathVal w t - pathVal w s| ≤ (t : ℝ) - s := by
        intro s t hst
        obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
        have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
        rw [pathVal_eq w hn, pathVal_eq w (hst'.trans hn)]
        exact partialPath_lip n w s.coe_nonneg hst'
      intro s t
      show dist (pathVal w s) (pathVal w t) ≤ ((1 : ℝ≥0) : ℝ) * dist s t
      rw [NNReal.coe_one, one_mul, Real.dist_eq, NNReal.dist_eq]
      rcases le_total s t with h | h
      · rw [abs_sub_comm, abs_sub_comm (s : ℝ)]
        exact (key s t h).trans (le_abs_self _)
      · exact (key t s h).trans (le_abs_self _)⟩

lemma continuous_toRoute : Continuous toRoute := by
  apply Continuous.subtype_mk
  exact ContinuousMap.continuous_of_continuous_uncurry _ continuous_pathVal

lemma firstHit_toRoute (a b : ℤ) (w₁ w₂ : ℕ → Bool) :
    firstHit (a : ℝ) (b : ℝ) (toRoute w₁) (toRoute w₂) ≤ gh a b w₁ w₂ := by
  refine le_iInf fun ⟨k, hk⟩ => ?_
  have h : (a : ℝ) * (toRoute w₁).val (k : ℝ≥0) = 2 + (b : ℝ) * (toRoute w₂).val (k : ℝ≥0) := by
    show (a : ℝ) * pathVal w₁ k = 2 + (b : ℝ) * pathVal w₂ k
    rw [pathVal_nat, pathVal_nat]
    exact_mod_cast hk
  refine (iInf_le (fun t : {t : ℝ≥0 // (a : ℝ) * (toRoute w₁).val t = 2 + (b : ℝ) * (toRoute w₂).val t} =>
    (t.val : ℝ≥0∞)) ⟨(k : ℝ≥0), h⟩).trans ?_
  simp

/-! ### The directed price for a common prefix -/

/-- The hypothesis on the directed game: the mean of the two parallel orders is at least D. -/
def Price (D : ℝ) : Prop :=
  let _ : MeasurableSpace Route := borel Route
  ∀ ν : Measure Route, IsProbabilityMeasure ν → ENNReal.ofReal D ≤
    ∫⁻ z : Route × Route, (firstHit 1 1 z.1 z.2 + firstHit (-1) (-1) z.1 z.2) / 2 ∂(ν.prod ν)

lemma lintegral_map_le' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (f : β → ℝ≥0∞)
    {g : α → β} (_ : Measurable g) : ∫⁻ y, f y ∂(μ.map g) ≤ ∫⁻ x, f (g x) ∂μ :=
  lintegral_map_le f g

lemma price_prob {D : ℝ} (hD : Price D) (ρ : Measure (ℕ → Bool)) [IsProbabilityMeasure ρ] :
    2 * ENNReal.ofReal D ≤ ∫⁻ z, dir z.1 z.2 ∂(ρ.prod ρ) := by
  let _ : MeasurableSpace Route := borel Route
  have : BorelSpace Route := ⟨rfl⟩
  have hm : Measurable toRoute := continuous_toRoute.measurable
  have h1 := hD (ρ.map toRoute) (Measure.isProbabilityMeasure_map hm.aemeasurable)
  rw [Measure.map_prod_map ρ ρ hm hm] at h1
  have h2 := h1.trans (lintegral_map_le' _ _ (hm.prodMap hm))
  have h3 : ∀ z : (ℕ → Bool) × (ℕ → Bool),
      2 * ((firstHit 1 1 (Prod.map toRoute toRoute z).1 (Prod.map toRoute toRoute z).2 +
        firstHit (-1) (-1) (Prod.map toRoute toRoute z).1 (Prod.map toRoute toRoute z).2) / 2) ≤ dir z.1 z.2 := by
    intro z
    rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    have a1 := firstHit_toRoute 1 1 z.1 z.2
    have a2 := firstHit_toRoute (-1) (-1) z.1 z.2
    push_cast at a1 a2
    exact add_le_add a1 a2
  calc 2 * ENNReal.ofReal D ≤ 2 * ∫⁻ z, _ ∂(ρ.prod ρ) := by gcongr
    _ ≤ ∫⁻ z, 2 * _ ∂(ρ.prod ρ) := lintegral_const_mul_le _ _
    _ ≤ _ := lintegral_mono h3

lemma price_finite {D : ℝ} (hD : Price D) (ρ : Measure (ℕ → Bool)) [IsFiniteMeasure ρ] :
    2 * ENNReal.ofReal D * (ρ univ * ρ univ) ≤ ∫⁻ z, dir z.1 z.2 ∂(ρ.prod ρ) := by
  rcases eq_or_ne (ρ univ) 0 with h0 | h0
  · simp [h0]
  have ht : ρ univ ≠ ⊤ := measure_ne_top _ _
  set c := (ρ univ)⁻¹ with hc
  have hct : c ≠ ⊤ := ENNReal.inv_ne_top.2 h0
  have : IsProbabilityMeasure (c • ρ) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul, hc, ENNReal.inv_mul_cancel h0 ht]⟩
  have h1 := price_prob hD (c • ρ)
  have : SFinite (c • ρ) := inferInstance
  rw [Measure.prod_smul_left, Measure.prod_smul_right, lintegral_smul_measure, lintegral_smul_measure,
    smul_eq_mul, smul_eq_mul] at h1
  calc 2 * ENNReal.ofReal D * (ρ univ * ρ univ)
      ≤ (c * (c * ∫⁻ z, dir z.1 z.2 ∂(ρ.prod ρ))) * (ρ univ * ρ univ) := by gcongr
    _ = (c * ρ univ) * (c * ρ univ) * ∫⁻ z, dir z.1 z.2 ∂(ρ.prod ρ) := by ring
    _ = _ := by rw [hc, ENNReal.inv_mul_cancel h0 ht, one_mul, one_mul]

variable {X : Type*} [MeasurableSpace X]

/-- Two draws from a class with l common first steps. -/
lemma class_low {D : ℝ} (hD : Price D) (κ : Measure X) [IsFiniteMeasure κ] {Φ : X → ℕ → Bool} (hΦ : Measurable Φ)
    {A : Set X} (hA : MeasurableSet A) {l : ℕ} (hl : ∀ x ∈ A, ∀ y ∈ A, ∀ i < l, Φ x i = Φ y i) :
    (2 * l + 2 * ENNReal.ofReal D) * (κ A * κ A) ≤ ∫⁻ z in A ×ˢ A, dir (Φ z.1) (Φ z.2) ∂(κ.prod κ) := by
  have hm : Measurable fun x => sh l (Φ x) := (measurable_sh l).comp hΦ
  set ρ := (κ.restrict A).map fun x => sh l (Φ x) with hρ
  have hu : ρ univ = κ A := by
    rw [hρ, Measure.map_apply hm MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  have h1 := price_finite hD ρ
  rw [hu, hρ, Measure.map_prod_map _ _ hm hm, Measure.prod_restrict] at h1
  have h2 := h1.trans (lintegral_map_le' _ _ (hm.prodMap hm))
  have h3 : ∫⁻ z in A ×ˢ A, (2 * l : ℝ≥0∞) ∂(κ.prod κ) = 2 * l * (κ A * κ A) := by
    rw [setLIntegral_const, Measure.prod_prod]
  calc (2 * l + 2 * ENNReal.ofReal D) * (κ A * κ A)
      = 2 * l * (κ A * κ A) + 2 * ENNReal.ofReal D * (κ A * κ A) := by ring
    _ ≤ ∫⁻ z in A ×ˢ A, (2 * l : ℝ≥0∞) ∂(κ.prod κ) + ∫⁻ z in A ×ˢ A, dir (sh l (Φ z.1)) (sh l (Φ z.2)) ∂(κ.prod κ) := by
        rw [h3]; gcongr; exact h2
    _ ≤ ∫⁻ z in A ×ˢ A, ((2 * l : ℝ≥0∞) + dir (sh l (Φ z.1)) (sh l (Φ z.2))) ∂(κ.prod κ) := le_lintegral_add _ _
    _ ≤ _ := setLIntegral_mono' (hA.prod hA) fun z hz => dir_shift (hl z.1 hz.1 z.2 hz.2)

/-- The same class, split by the next step. -/
lemma class_split {D : ℝ} (hD : Price D) (κ : Measure X) [IsFiniteMeasure κ] {Φ : X → ℕ → Bool} (hΦ : Measurable Φ)
    {A : Set X} (hA : MeasurableSet A) {l : ℕ} (hl : ∀ x ∈ A, ∀ y ∈ A, ∀ i < l, Φ x i = Φ y i) :
    let A₁ := A ∩ {x | Φ x l = true}
    let A₀ := A ∩ {x | Φ x l = false}
    (2 * (l + 1 : ℕ) + 2 * ENNReal.ofReal D) * (κ A₁ * κ A₁) +
      (2 * (l + 1 : ℕ) + 2 * ENNReal.ofReal D) * (κ A₀ * κ A₀) + 2 * ((2 * l + 4) * (κ A₁ * κ A₀)) ≤
      ∫⁻ z in A ×ˢ A, dir (Φ z.1) (Φ z.2) ∂(κ.prod κ) := by
  intro A₁ A₀
  have hb : ∀ b : Bool, MeasurableSet {x | Φ x l = b} := fun b =>
    ((measurable_pi_apply (X := fun _ : ℕ => Bool) l).comp hΦ) (measurableSet_singleton b)
  have h1 : MeasurableSet A₁ := hA.inter (hb true)
  have h0 : MeasurableSet A₀ := hA.inter (hb false)
  have hd : Disjoint A₁ A₀ := by
    rw [disjoint_left]
    rintro x ⟨_, h⟩ ⟨_, h'⟩
    simp only [mem_ofPred_eq] at h h'
    rw [h] at h'
    exact absurd h' (by decide)
  have hsub : ∀ {B C : Set X}, B ⊆ A → C ⊆ A → B ×ˢ C ⊆ A ×ˢ A := fun hB hC => prod_mono hB hC
  have s1 : A₁ ⊆ A := inter_subset_left
  have s0 : A₀ ⊆ A := inter_subset_left
  have same : ∀ (b : Bool) (B : Set X), B = A ∩ {x | Φ x l = b} → ∀ x ∈ B, ∀ y ∈ B, ∀ i < l + 1, Φ x i = Φ y i := by
    rintro b B rfl x hx y hy i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact hl x hx.1 y hy.1 i h
    · rw [hx.2, hy.2]
  have cross : ∀ (B C : Set X), MeasurableSet B → MeasurableSet C → B ⊆ A → C ⊆ A →
      (∀ x ∈ B, ∀ y ∈ C, Φ x l ≠ Φ y l) →
      (2 * l + 4) * (κ B * κ C) ≤ ∫⁻ z in B ×ˢ C, dir (Φ z.1) (Φ z.2) ∂(κ.prod κ) := by
    intro B C hB hC sB sC hne
    rw [← Measure.prod_prod, ← setLIntegral_const]
    refine setLIntegral_mono' (hB.prod hC) fun z hz => ?_
    refine le_trans ?_ (dir_shift (hl z.1 (sB hz.1) z.2 (sC hz.2)))
    gcongr
    exact dir_opposite (by simpa [sh] using hne z.1 hz.1 z.2 hz.2)
  have i11 := class_low hD κ hΦ h1 (l := l + 1) (same true A₁ rfl)
  have i00 := class_low hD κ hΦ h0 (l := l + 1) (same false A₀ rfl)
  have i10 := cross A₁ A₀ h1 h0 s1 s0 (fun x hx y hy => by rw [hx.2, hy.2]; decide)
  have i01 := cross A₀ A₁ h0 h1 s0 s1 (fun x hx y hy => by rw [hx.2, hy.2]; decide)
  have dd : ∀ {B C B' C' : Set X}, Disjoint B B' ∨ Disjoint C C' → Disjoint (B ×ˢ C) (B' ×ˢ C') :=
    fun h => disjoint_prod.2 h
  have u1 := lintegral_union (μ := κ.prod κ) (f := fun z => dir (Φ z.1) (Φ z.2)) (h1.prod h0)
    (dd (B := A₁) (C := A₁) (B' := A₁) (C' := A₀) (Or.inr hd))
  have u0 := lintegral_union (μ := κ.prod κ) (f := fun z => dir (Φ z.1) (Φ z.2)) (h0.prod h0)
    (dd (B := A₀) (C := A₁) (B' := A₀) (C' := A₀) (Or.inr hd))
  have u := lintegral_union (μ := κ.prod κ) (f := fun z => dir (Φ z.1) (Φ z.2))
    (A := A₁ ×ˢ A₁ ∪ A₁ ×ˢ A₀) (B := A₀ ×ˢ A₁ ∪ A₀ ×ˢ A₀) ((h0.prod h1).union (h0.prod h0)) (by
      rw [disjoint_union_left]
      constructor <;> rw [disjoint_union_right] <;> constructor <;> exact dd (Or.inl hd))
  have hle : ∫⁻ z in (A₁ ×ˢ A₁ ∪ A₁ ×ˢ A₀) ∪ (A₀ ×ˢ A₁ ∪ A₀ ×ˢ A₀), dir (Φ z.1) (Φ z.2) ∂(κ.prod κ) ≤
      ∫⁻ z in A ×ˢ A, dir (Φ z.1) (Φ z.2) ∂(κ.prod κ) :=
    lintegral_mono_set (union_subset (union_subset (hsub s1 s1) (hsub s1 s0)) (union_subset (hsub s0 s1) (hsub s0 s0)))
  refine le_trans ?_ hle
  rw [u, u1, u0]
  calc _ = ((2 * (l + 1 : ℕ) + 2 * ENNReal.ofReal D) * (κ A₁ * κ A₁) + (2 * l + 4) * (κ A₁ * κ A₀)) +
        ((2 * l + 4) * (κ A₀ * κ A₁) + (2 * (l + 1 : ℕ) + 2 * ENNReal.ofReal D) * (κ A₀ * κ A₀)) := by ring
    _ ≤ _ := add_le_add (add_le_add i11 i10) (add_le_add i01 i00)

/-! ### Meeting times cut off after n steps -/

/-- Position of a finite word after k steps. -/
def pos {n : ℕ} (w : Fin n → Bool) (k : ℕ) : ℤ := ∑ a : Fin n, if a.val < k then (if w a then 1 else -1) else 0

noncomputable def hit {n : ℕ} (a b : ℤ) (x y : Fin n → Bool) : ℝ :=
  let gap (k : ℕ) := 2 + b * pos y k - a * pos x k
  Finset.univ.inf' Finset.univ_nonempty fun k : Fin (n + 1) =>
    if gap k.val = 0 then (k.val : ℝ) else n + (|gap n| : ℝ) / 2

def word (n : ℕ) (w : ℕ → Bool) : Fin n → Bool := fun i => w i

lemma pos_word {n k : ℕ} (hk : k ≤ n) (w : ℕ → Bool) : pos (word n w) k = walk w k := by
  unfold pos walk word
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then (if w i then (1 : ℤ) else -1) else 0) n, ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma hit_nonneg {n : ℕ} (a b : ℤ) (x y : Fin n → Bool) : 0 ≤ hit a b x y := by
  unfold hit
  refine (Finset.le_inf'_iff _ _).2 fun k _ => ?_
  split_ifs <;> positivity

lemma hit_le {n : ℕ} {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (w₁ w₂ : ℕ → Bool) :
    ENNReal.ofReal (hit a b (word n w₁) (word n w₂)) ≤ gh a b w₁ w₂ := by
  refine le_iInf fun ⟨k, hk⟩ => ?_
  have key : hit a b (word n w₁) (word n w₂) ≤ k := by
    unfold hit
    rcases le_or_gt k n with hkn | hkn
    · refine (Finset.inf'_le _ (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hkn⟩ : Fin (n + 1)))).trans ?_
      rw [if_pos]
      show 2 + b * pos (word n w₂) k - a * pos (word n w₁) k = 0
      rw [pos_word hkn, pos_word hkn]
      omega
    · refine (Finset.inf'_le _ (Finset.mem_univ (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)))).trans ?_
      rw [if_neg]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn.le
        rw [walk_add, walk_add] at hk
        have b1 := walk_bound (sh n w₁) m
        have b2 := walk_bound (sh n w₂) m
        have h1 : |2 + b * walk w₂ n - a * walk w₁ n| ≤ 2 * m := by
          rw [abs_le]
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> constructor <;> omega
        have h2 : |((2 + b * walk w₂ n - a * walk w₁ n : ℤ) : ℝ)| ≤ 2 * m := by exact_mod_cast h1
        beta_reduce
        rw [pos_word le_rfl, pos_word le_rfl]
        push_cast at h2 ⊢
        linarith
      · show ¬ (2 + b * pos (word n w₂) 0 - a * pos (word n w₁) 0 = 0)
        rw [pos_word (Nat.zero_le n), pos_word (Nat.zero_le n), walk_zero, walk_zero]
        norm_num
  calc ENNReal.ofReal (hit a b (word n w₁) (word n w₂)) ≤ ENNReal.ofReal (k : ℝ) := ENNReal.ofReal_le_ofReal key
    _ = k := ENNReal.ofReal_natCast k

/-! ### The finite sums -/

lemma sum_fiber {W ι : Type*} [Fintype W] [Fintype ι] [DecidableEq ι] (f : W → ι) (m : W → ℝ) (G : ι → ℝ) :
    ∑ i, (∑ x, if f x = i then m x else 0) * G i = ∑ x, m x * G (f x) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro i _ hi
    simp [hi.symm]
  · simp

lemma finite_sums {W ι : Type*} [Fintype W] [Fintype ι] [DecidableEq ι] (f : W → ι) (m : W → ℝ) (hm : ∀ x, 0 ≤ m x)
    (good : W → Prop) (hgood : ∀ x, ¬ good x → m x = 0) (bit : W → Bool) (len : ι → ℝ) (D : ℝ)
    (K U V : Matrix ι ι ℝ) (hh pp : W → W → ℝ) (p q : ι → ℝ)
    (hp : ∀ i, p i = ∑ x, if f x = i then m x else 0)
    (hq1 : ∀ i, q i * p i = ∑ x, if f x = i then (if bit x then m x else 0) else 0)
    (hq0 : ∀ i, (1 - q i) * p i = ∑ x, if f x = i then (if bit x then 0 else m x) else 0)
    (test : ∀ x y, good x → good y →
      let cost (a b : ι) (w : W) := (if bit w then V a b else U a b) / (3/16) - U a b - V a b
      (K (f x) (f y) + K (f y) (f x)) / 2 + (cost (f x) (f y) x + cost (f y) (f x) y) / 4 ≤
        hh x y / 4 + if f x = f y then (len (f x) + D) / 2 else pp x y / 4) (H : ι → ℝ) :
    ∑ i, (p i * (∑ j, K i j * p j) + (p i ^ 2 * H i +
        p i * (((1 - q i) * (∑ j, U i j * p j) + q i * (∑ j, V i j * p j)) / (3/16)
          - (∑ j, U i j * p j) - (∑ j, V i j * p j))) / 2) ≤
      (∑ x, ∑ y, m x * m y * (hh x y + if f x = f y then 0 else pp x y)) / 4 +
        ∑ i, p i ^ 2 * (len i + D + H i) / 2 := by
  let cost (a b : ι) (w : W) : ℝ := (if bit w then V a b else U a b) / (3/16) - U a b - V a b
  set u : ι → ℝ := fun i => ∑ j, U i j * p j with hu
  set v : ι → ℝ := fun i => ∑ j, V i j * p j with hv
  have fib : ∀ G : ι → ℝ, ∑ i, p i * G i = ∑ x, m x * G (f x) := fun G => by
    rw [← sum_fiber f m G]; simp_rw [hp]
  have t1 : ∑ x, ∑ y, m x * m y * (hh x y / 4 + if f x = f y then (len (f x) + D) / 2 else pp x y / 4) =
      (∑ x, ∑ y, m x * m y * (hh x y + if f x = f y then 0 else pp x y)) / 4 + ∑ i, p i * (p i * ((len i + D) / 2)) := by
    rw [fib (fun i => p i * ((len i + D) / 2)), Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have h1 : p (f x) = ∑ y, if f x = f y then m y else 0 := by
      rw [hp]; apply Finset.sum_congr rfl; intro y _; simp only [eq_comm]
    rw [h1, Finset.sum_div, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> ring
  have t2 : ∑ x, ∑ y, m x * m y * ((K (f x) (f y) + K (f y) (f x)) / 2) = ∑ i, p i * ∑ j, K i j * p j := by
    have e1 : ∑ x, ∑ y, m x * m y * K (f x) (f y) = ∑ i, p i * ∑ j, K i j * p j := by
      rw [fib (fun i => ∑ j, K i j * p j)]
      apply Finset.sum_congr rfl
      intro x _
      have := fib (fun j => K (f x) j)
      rw [show ∑ j, K (f x) j * p j = ∑ j, p j * K (f x) j from Finset.sum_congr rfl fun j _ => mul_comm _ _, this,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    have e2 : ∑ x, ∑ y, m x * m y * K (f y) (f x) = ∑ x, ∑ y, m x * m y * K (f x) (f y) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring
    have e3 : ∑ x, ∑ y, m x * m y * ((K (f x) (f y) + K (f y) (f x)) / 2) =
        (∑ x, ∑ y, m x * m y * K (f x) (f y) + ∑ x, ∑ y, m x * m y * K (f y) (f x)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro x _
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro y _; ring
    rw [e3, e2, e1]; ring
  have t3 : ∑ x, ∑ y, m x * m y * cost (f x) (f y) x =
      ∑ i, p i * (((1 - q i) * u i + q i * v i) / (3/16) - u i - v i) := by
    have e1 : ∀ x, ∑ y, m x * m y * cost (f x) (f y) x =
        m x * ((if bit x then v (f x) else u (f x)) / (3/16) - u (f x) - v (f x)) := by
      intro x
      have := fib (fun j => cost (f x) j x)
      rw [show ∑ y, m x * m y * cost (f x) (f y) x = m x * ∑ y, m y * cost (f x) (f y) x from by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring, ← this]
      congr 1
      simp only [hu, hv, cost]
      cases bit x <;> simp only [Bool.false_eq_true, if_true, if_false] <;>
        rw [Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib] <;>
        apply Finset.sum_congr rfl <;> intro j _ <;> ring
    rw [Finset.sum_congr rfl fun x _ => e1 x]
    have f1 := sum_fiber f (fun x => if bit x then m x else 0) (fun i => v i / (3/16) - u i - v i)
    have f0 := sum_fiber f (fun x => if bit x then 0 else m x) (fun i => u i / (3/16) - u i - v i)
    simp_rw [← hq1] at f1
    simp_rw [← hq0] at f0
    calc _ = ∑ x, (if bit x then m x else 0) * (v (f x) / (3/16) - u (f x) - v (f x)) +
          ∑ x, (if bit x then 0 else m x) * (u (f x) / (3/16) - u (f x) - v (f x)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro x _
          cases bit x <;> simp
      _ = _ := by
          rw [← f1, ← f0, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
  have t4 : ∑ x, ∑ y, m x * m y * cost (f y) (f x) y = ∑ x, ∑ y, m x * m y * cost (f x) (f y) x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring
  have t5 : ∑ x, ∑ y, m x * m y * ((K (f x) (f y) + K (f y) (f x)) / 2 + (cost (f x) (f y) x + cost (f y) (f x) y) / 4) =
      ∑ i, p i * ∑ j, K i j * p j + (∑ i, p i * (((1 - q i) * u i + q i * v i) / (3/16) - u i - v i)) / 2 := by
    have : ∑ x, ∑ y, m x * m y * ((K (f x) (f y) + K (f y) (f x)) / 2 + (cost (f x) (f y) x + cost (f y) (f x) y) / 4) =
        ∑ x, ∑ y, m x * m y * ((K (f x) (f y) + K (f y) (f x)) / 2) +
        (∑ x, ∑ y, m x * m y * cost (f x) (f y) x + ∑ x, ∑ y, m x * m y * cost (f y) (f x) y) / 4 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _
      rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro y _; ring
    rw [this, t2, t4, t3]; ring
  have main : ∑ x, ∑ y, m x * m y * ((K (f x) (f y) + K (f y) (f x)) / 2 + (cost (f x) (f y) x + cost (f y) (f x) y) / 4) ≤
      ∑ x, ∑ y, m x * m y * (hh x y / 4 + if f x = f y then (len (f x) + D) / 2 else pp x y / 4) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    by_cases hx : good x
    · by_cases hy : good y
      · exact mul_le_mul_of_nonneg_left (test x y hx hy) (mul_nonneg (hm x) (hm y))
      · rw [hgood y hy]; simp
    · rw [hgood x hx]; simp
  rw [t5, t1] at main
  have s1 : ∑ i, (p i * (∑ j, K i j * p j) + (p i ^ 2 * H i +
        p i * (((1 - q i) * u i + q i * v i) / (3/16) - u i - v i)) / 2) =
      ∑ i, p i * ∑ j, K i j * p j + (∑ i, p i * (((1 - q i) * u i + q i * v i) / (3/16) - u i - v i)) / 2 +
        ∑ i, p i ^ 2 * H i / 2 := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  have s2 : ∑ i, p i ^ 2 * (len i + D + H i) / 2 = ∑ i, p i * (p i * ((len i + D) / 2)) + ∑ i, p i ^ 2 * H i / 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [s1, s2]
  linarith

/-! ### Assembly -/

lemma sum_lintegral_le {ι : Type*} [DecidableEq ι] {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Finset ι) (g : ι → α → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ x, g i x ∂μ ≤ ∫⁻ x, ∑ i ∈ s, g i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real form of the two class bounds. -/
lemma class_real {D : ℝ} (hD1 : 1 < D) (hD : Price D) (κ : Measure X) [IsFiniteMeasure κ] {Φ : X → ℕ → Bool}
    (hΦ : Measurable Φ) {A : Set X} (hA : MeasurableSet A) {l : ℕ}
    (hl : ∀ x ∈ A, ∀ y ∈ A, ∀ i < l, Φ x i = Φ y i) {p q : ℝ} (hp : p = κ.real A)
    (h1 : q * p = κ.real (A ∩ {x | Φ x l = true})) (h0 : (1 - q) * p = κ.real (A ∩ {x | Φ x l = false})) :
    ENNReal.ofReal (2 * (p ^ 2 * (l + D + max 0 (1 - 2 * (D - 1) * min q (1 - q) * (1 - min q (1 - q)))))) ≤
      ∫⁻ z in A ×ˢ A, dir (Φ z.1) (Φ z.2) ∂(κ.prod κ) := by
  have hm : ∀ B : Set X, κ B = ENNReal.ofReal (κ.real B) := fun B => (ofReal_measureReal (measure_ne_top κ B)).symm
  have hD0 : 0 ≤ D := by linarith
  have hsym : min q (1 - q) * (1 - min q (1 - q)) = q * (1 - q) := by
    rcases le_total q (1 - q) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; ring
  have hp0 : 0 ≤ p := hp ▸ measureReal_nonneg
  have a1 : 0 ≤ q * p := h1 ▸ measureReal_nonneg
  have a0 : 0 ≤ (1 - q) * p := h0 ▸ measureReal_nonneg
  have e1 : ENNReal.ofReal (2 * (p ^ 2 * (l + D + 0))) ≤ ∫⁻ z in A ×ˢ A, dir (Φ z.1) (Φ z.2) ∂(κ.prod κ) := by
    refine le_trans (le_of_eq ?_) (class_low hD κ hΦ hA hl)
    rw [hm A, ← hp, ← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_natCast l,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have e2 : ENNReal.ofReal (2 * (p ^ 2 * (l + D + (1 - 2 * (D - 1) * min q (1 - q) * (1 - min q (1 - q)))))) ≤
      ∫⁻ z in A ×ˢ A, dir (Φ z.1) (Φ z.2) ∂(κ.prod κ) := by
    refine le_trans (le_of_eq ?_) (class_split hD κ hΦ hA hl)
    rw [hm (A ∩ {x | Φ x l = true}), hm (A ∩ {x | Φ x l = false}), ← h1, ← h0,
      ← ENNReal.ofReal_mul a1, ← ENNReal.ofReal_mul a0, ← ENNReal.ofReal_mul a1,
      ← ENNReal.ofReal_natCast l, ← ENNReal.ofReal_natCast (l + 1),
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [mul_assoc (2 * (D - 1)), hsym]
    push_cast
    ring
  rcases max_choice (0 : ℝ) (1 - 2 * (D - 1) * min q (1 - q) * (1 - min q (1 - q))) with h | h
  · rw [h]; exact e1
  · rw [h]; exact e2

/-- The grid comparison for any probability space of canonical walks and any finite set of classes. -/
theorem comparison {n : ℕ} (hn : 0 < n) {D : ℝ} (hD1 : 1 < D) (hD : Price D) (κ : Measure X) [IsProbabilityMeasure κ]
    {Φ : X → ℕ → Bool} (hΦ : Measurable Φ) (hΦ0 : ∀ x, Φ x 0 = true) (l : ι → Fin n) (f : (Fin n → Bool) → ι)
    (K U V : Matrix ι ι ℝ)
    (test : ∀ x y : Fin n → Bool, x ⟨0, hn⟩ = true → y ⟨0, hn⟩ = true →
      let cost (a b : ι) (w : Fin n → Bool) := (if w (l a) then V a b else U a b) / (3/16) - U a b - V a b
      (f x = f y → ∀ k < l (f x), x k = y k) ∧
      (K (f x) (f y) + K (f y) (f x)) / 2 + (cost (f x) (f y) x + cost (f y) (f x) y) / 4 ≤
        (hit 1 (-1) x y + hit (-1) 1 x y) / 4 +
        if f x = f y then ((l (f x)).val + D) / 2 else (hit 1 1 x y + hit (-1) (-1) x y) / 4) :
    ∃ p q : ι → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
      ENNReal.ofReal (∑ i, (p i * (∑ j, K i j * p j) +
        (p i ^ 2 * max 0 (1 - 2 * (D - 1) * min (q i) (1 - q i) * (1 - min (q i) (1 - q i))) +
          p i * (((1 - q i) * (∑ j, U i j * p j) + q i * (∑ j, V i j * p j)) / (3/16)
            - (∑ j, U i j * p j) - (∑ j, V i j * p j))) / 2)) ≤
        ∫⁻ z, (dir (Φ z.1) (Φ z.2) + opp (Φ z.1) (Φ z.2)) / 4 ∂(κ.prod κ) := by
  have hw : Measurable fun x => word n (Φ x) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply (X := fun _ : ℕ => Bool) i.val).comp hΦ
  set lam := κ.map fun x => word n (Φ x) with hlam
  have : IsProbabilityMeasure lam := Measure.isProbabilityMeasure_map hw.aemeasurable
  have hms : ∀ S : Set (Fin n → Bool), MeasurableSet S := fun S => S.toFinite.measurableSet
  have hreal : ∀ S : Set (Fin n → Bool), lam.real S = κ.real ((fun x => word n (Φ x)) ⁻¹' S) := fun S => by
    rw [measureReal_def, measureReal_def, hlam, Measure.map_apply hw (hms S)]
  set m : (Fin n → Bool) → ℝ := fun x => lam.real {x} with hm
  have hsum : ∀ (P : (Fin n → Bool) → Prop) [DecidablePred P], lam.real {x | P x} = ∑ x, if P x then m x else 0 := by
    intro P _
    rw [← Finset.sum_filter, hm, sum_measureReal_singleton]
    congr 1
    ext x; simp
  let A : ι → Set X := fun i => {x | f (word n (Φ x)) = i}
  have hA : ∀ i, MeasurableSet (A i) := fun i => hw (hms {x | f x = i})
  let p : ι → ℝ := fun i => κ.real (A i)
  let p1 : ι → ℝ := fun i => κ.real (A i ∩ {x | Φ x (l i) = true})
  let p0 : ι → ℝ := fun i => κ.real (A i ∩ {x | Φ x (l i) = false})
  have hbit : ∀ (i : ι) (b : Bool), MeasurableSet {x | Φ x (l i) = b} := fun i b =>
    ((measurable_pi_apply (X := fun _ : ℕ => Bool) (l i).val).comp hΦ) (measurableSet_singleton b)
  have hp10 : ∀ i, p1 i + p0 i = p i := by
    intro i
    show κ.real _ + κ.real _ = κ.real _
    rw [← measureReal_inter_add_sdiff (μ := κ) (s := A i) (hbit i true)]
    congr 2
    ext x
    simp only [mem_inter_iff, mem_sdiff, mem_ofPred_eq, Bool.not_eq_true]
  have hp1 : ∀ i, 0 ≤ p1 i := fun i => measureReal_nonneg
  have hp0 : ∀ i, 0 ≤ p0 i := fun i => measureReal_nonneg
  have hp : ∀ i, 0 ≤ p i := fun i => measureReal_nonneg
  let q : ι → ℝ := fun i => p1 i / p i
  have hq1 : ∀ i, q i * p i = p1 i := by
    intro i
    rcases eq_or_ne (p i) 0 with h | h
    · have : p1 i = 0 := by linarith [hp10 i, hp1 i, hp0 i]
      rw [h, this, mul_zero]
    · exact div_mul_cancel₀ _ h
  have hq0 : ∀ i, (1 - q i) * p i = p0 i := fun i => by rw [sub_mul, hq1, one_mul]; linarith [hp10 i]
  have hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1 := fun i =>
    ⟨div_nonneg (hp1 i) (hp i), div_le_one_of_le₀ (by linarith [hp10 i, hp0 i]) (hp i)⟩
  have fp : ∀ i, p i = ∑ x, if f x = i then m x else 0 := fun i => by
    rw [← hsum (fun x => f x = i), hreal]; rfl
  have fp1 : ∀ i, q i * p i = ∑ x, if f x = i then (if x (l (f x)) then m x else 0) else 0 := fun i => by
    rw [hq1]
    have h := hsum (fun x => f x = i ∧ x (l i) = true)
    rw [hreal] at h
    refine Eq.trans (Eq.trans rfl h) ?_
    apply Finset.sum_congr rfl; intro x _
    by_cases h1 : f x = i
    · subst h1; simp
    · simp [h1]
  have fp0 : ∀ i, (1 - q i) * p i = ∑ x, if f x = i then (if x (l (f x)) then 0 else m x) else 0 := fun i => by
    rw [hq0]
    have h := hsum (fun x => f x = i ∧ x (l i) = false)
    rw [hreal] at h
    refine Eq.trans (Eq.trans rfl h) ?_
    apply Finset.sum_congr rfl; intro x _
    by_cases h1 : f x = i
    · subst h1; cases h2 : x (l (f x)) <;> simp
    · simp [h1]
  have hgood : ∀ x : Fin n → Bool, ¬ x ⟨0, hn⟩ = true → m x = 0 := by
    intro x hx
    show lam.real {x} = 0
    rw [hreal]
    have : (fun y => word n (Φ y)) ⁻¹' {x} = ∅ := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro rfl
      exact hx (hΦ0 y)
    rw [this]; simp
  refine ⟨p, q, hp, ?_, hq, ?_⟩
  · have h1 := sum_fiber f m (fun _ => (1 : ℝ))
    have h2 := hsum (fun _ => True)
    simp only [mul_one] at h1
    simp only [if_true] at h2
    simp_rw [← fp] at h1
    rw [h1, ← h2]
    simp
  let H : ι → ℝ := fun i => max 0 (1 - 2 * (D - 1) * min (q i) (1 - q i) * (1 - min (q i) (1 - q i)))
  have hH : ∀ i, 0 ≤ H i := fun i => le_max_left _ _
  let hh : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun x y => hit 1 (-1) x y + hit (-1) 1 x y
  let pp : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun x y => hit 1 1 x y + hit (-1) (-1) x y
  have hhh : ∀ x y, 0 ≤ hh x y := fun x y => add_nonneg (hit_nonneg _ _ _ _) (hit_nonneg _ _ _ _)
  have hpp : ∀ x y, 0 ≤ pp x y := fun x y => add_nonneg (hit_nonneg _ _ _ _) (hit_nonneg _ _ _ _)
  have hfin := finite_sums f m (fun _ => measureReal_nonneg) (fun x => x ⟨0, hn⟩ = true) hgood
    (fun x => x (l (f x))) (fun i => ((l i).val : ℝ)) D K U V hh pp p q fp fp1 fp0
    (fun x y hx hy => (test x y hx hy).2) H
  let c : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun x y => hh x y + if f x = f y then 0 else pp x y
  have hc : ∀ x y, 0 ≤ c x y := fun x y => add_nonneg (hhh x y) (by split_ifs; exacts [le_rfl, hpp x y])
  have hm0 : ∀ x, 0 ≤ m x := fun _ => measureReal_nonneg
  -- the part read off from the first n steps
  have hcut : ENNReal.ofReal (∑ x, ∑ y, m x * m y * c x y) ≤
      ∫⁻ z, ENNReal.ofReal (c (word n (Φ z.1)) (word n (Φ z.2))) ∂(κ.prod κ) := by
    have h1 := lintegral_map_le' (κ.prod κ) (fun z : (Fin n → Bool) × (Fin n → Bool) => ENNReal.ofReal (c z.1 z.2))
      (hw.prodMap hw)
    rw [← Measure.map_prod_map κ κ hw hw, lintegral_fintype, Fintype.sum_prod_type] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hm0 x) (hm0 y)) (hc x y)]
    apply Finset.sum_congr rfl; intro x _
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (mul_nonneg (hm0 x) (hm0 y)) (hc x y)]
    apply Finset.sum_congr rfl; intro y _
    rw [← singleton_prod_singleton, Measure.prod_prod, ← hlam, ENNReal.ofReal_mul (mul_nonneg (hm0 x) (hm0 y)),
      ENNReal.ofReal_mul (hm0 x), hm, ofReal_measureReal (measure_ne_top _ _), ofReal_measureReal (measure_ne_top _ _),
      mul_comm]
  -- the part from two draws of one class
  have hdiag : ∀ i, ENNReal.ofReal (2 * (p i ^ 2 * ((l i).val + D + H i))) ≤
      ∫⁻ z, (A i ×ˢ A i).indicator (fun z => dir (Φ z.1) (Φ z.2)) z ∂(κ.prod κ) := by
    intro i
    rw [lintegral_indicator ((hA i).prod (hA i))]
    refine class_real hD1 hD κ hΦ (hA i) ?_ rfl (hq1 i) (hq0 i)
    intro x hx y hy k hk
    have hx' : f (word n (Φ x)) = i := hx
    have hy' : f (word n (Φ y)) = i := hy
    have h := (test (word n (Φ x)) (word n (Φ y)) (hΦ0 x) (hΦ0 y)).1 (hx'.trans hy'.symm)
      ⟨k, hk.trans (l i).isLt⟩ (by rw [hx']; exact hk)
    exact h
  have hpoint : ∀ z : X × X, ENNReal.ofReal (c (word n (Φ z.1)) (word n (Φ z.2))) +
      ∑ i, (A i ×ˢ A i).indicator (fun z => dir (Φ z.1) (Φ z.2)) z ≤ dir (Φ z.1) (Φ z.2) + opp (Φ z.1) (Φ z.2) := by
    intro z
    have ho : ENNReal.ofReal (hh (word n (Φ z.1)) (word n (Φ z.2))) ≤ opp (Φ z.1) (Φ z.2) := by
      rw [ENNReal.ofReal_add (hit_nonneg _ _ _ _) (hit_nonneg _ _ _ _)]
      exact add_le_add (hit_le (Or.inl rfl) (Or.inr rfl) _ _) (hit_le (Or.inr rfl) (Or.inl rfl) _ _)
    have hd : ENNReal.ofReal (pp (word n (Φ z.1)) (word n (Φ z.2))) ≤ dir (Φ z.1) (Φ z.2) := by
      rw [ENNReal.ofReal_add (hit_nonneg _ _ _ _) (hit_nonneg _ _ _ _)]
      exact add_le_add (hit_le (Or.inl rfl) (Or.inl rfl) _ _) (hit_le (Or.inr rfl) (Or.inr rfl) _ _)
    by_cases he : f (word n (Φ z.1)) = f (word n (Φ z.2))
    · have h1 : c (word n (Φ z.1)) (word n (Φ z.2)) = hh (word n (Φ z.1)) (word n (Φ z.2)) := by
        show _ + _ = _
        rw [if_pos he, add_zero]
      have h2 : ∑ i, (A i ×ˢ A i).indicator (fun z => dir (Φ z.1) (Φ z.2)) z ≤ dir (Φ z.1) (Φ z.2) := by
        rw [Finset.sum_eq_single (f (word n (Φ z.1)))]
        · exact indicator_le_self _ _ _
        · intro i _ hi
          exact indicator_of_notMem (fun h => hi h.1.symm) _
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [h1, add_comm (dir _ _)]
      exact add_le_add ho h2
    · have h1 : c (word n (Φ z.1)) (word n (Φ z.2)) =
          pp (word n (Φ z.1)) (word n (Φ z.2)) + hh (word n (Φ z.1)) (word n (Φ z.2)) := by
        show _ + _ = _
        rw [if_neg he, add_comm]
      have h2 : ∑ i, (A i ×ˢ A i).indicator (fun z => dir (Φ z.1) (Φ z.2)) z = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact indicator_of_notMem (fun h => he (h.1.trans h.2.symm)) _
      rw [h1, h2, add_zero, ENNReal.ofReal_add (hpp _ _) (hhh _ _)]
      exact add_le_add hd ho
  have hsumH : ∀ i, 0 ≤ 2 * (p i ^ 2 * ((l i).val + D + H i)) := fun i => by
    have := hH i
    have : 0 ≤ D := by linarith
    positivity
  have htotal : ENNReal.ofReal (∑ x, ∑ y, m x * m y * c x y + ∑ i, 2 * (p i ^ 2 * ((l i).val + D + H i))) ≤
      ∫⁻ z, (dir (Φ z.1) (Φ z.2) + opp (Φ z.1) (Φ z.2)) ∂(κ.prod κ) := by
    rw [ENNReal.ofReal_add
      (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hm0 x) (hm0 y)) (hc x y))
      (Finset.sum_nonneg fun i _ => hsumH i), ENNReal.ofReal_sum_of_nonneg fun i _ => hsumH i]
    refine (add_le_add hcut (Finset.sum_le_sum fun i _ => hdiag i)).trans ?_
    refine (add_le_add le_rfl (sum_lintegral_le _ _ _)).trans ?_
    exact (le_lintegral_add _ _).trans (lintegral_mono hpoint)
  have hquarter : ∫⁻ z, (dir (Φ z.1) (Φ z.2) + opp (Φ z.1) (Φ z.2)) / 4 ∂(κ.prod κ) =
      (4 : ℝ≥0∞)⁻¹ * ∫⁻ z, (dir (Φ z.1) (Φ z.2) + opp (Φ z.1) (Φ z.2)) ∂(κ.prod κ) := by
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    simp only [ENNReal.div_eq_inv_mul]
  rw [hquarter]
  refine le_trans (ENNReal.ofReal_le_ofReal hfin) (le_trans (le_of_eq ?_) (mul_le_mul_right htotal _))
  rw [show (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  have e1 : ∑ i, p i ^ 2 * ((l i).val + D + H i) / 2 = 1 / 4 * ∑ i, 2 * (p i ^ 2 * ((l i).val + D + H i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [e1, mul_add]
  congr 1
  show (∑ x, ∑ y, m x * m y * c x y) / 4 = _
  ring

lemma measurable_of_words {φ : Route → ℕ → Bool} [MeasurableSpace Route]
    (h : ∀ (n : ℕ) (u : Fin n → Bool), MeasurableSet ((fun s i => φ s i.val) ⁻¹' {u})) : Measurable φ := by
  refine measurable_pi_lambda _ fun k => measurable_to_countable' fun b => ?_
  have : (fun s => φ s k) ⁻¹' {b} = ⋃ u ∈ {u : Fin (k + 1) → Bool | u (Fin.last k) = b},
      ((fun s (i : Fin (k + 1)) => φ s i.val) ⁻¹' {u}) := by
    ext s
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · intro hs
      exact ⟨_, hs, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu
  rw [this]
  exact MeasurableSet.biUnion (Set.toFinite _).countable fun u _ => h _ u

/-- The comparison for path laws. -/
theorem comparison_route {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 0 < n) {D : ℝ} (hD1 : 1 < D)
    (hD : Price D) (l : ι → Fin n) (f : (Fin n → Bool) → ι) (K U V : Matrix ι ι ℝ)
    (test : ∀ x y : Fin n → Bool, x ⟨0, hn⟩ = true → y ⟨0, hn⟩ = true →
      let cost (a b : ι) (w : Fin n → Bool) := (if w (l a) then V a b else U a b) / (3/16) - U a b - V a b
      (f x = f y → ∀ k < l (f x), x k = y k) ∧
      (K (f x) (f y) + K (f y) (f x)) / 2 + (cost (f x) (f y) x + cost (f y) (f x) y) / 4 ≤
        (hit 1 (-1) x y + hit (-1) 1 x y) / 4 +
        if f x = f y then ((l (f x)).val + D) / 2 else (hit 1 1 x y + hit (-1) (-1) x y) / 4) :
    let _ : MeasurableSpace Route := borel Route
    ∀ μ : Measure Route, IsProbabilityMeasure μ →
    ∃ p q : ι → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
      ENNReal.ofReal (∑ i, (p i * (∑ j, K i j * p j) +
        (p i ^ 2 * max 0 (1 - 2 * (D - 1) * min (q i) (1 - q i) * (1 - min (q i) (1 - q i))) +
          p i * (((1 - q i) * (∑ j, U i j * p j) + q i * (∑ j, V i j * p j)) / (3/16)
            - (∑ j, U i j * p j) - (∑ j, V i j * p j))) / 2)) ≤ expectedTime μ := by
  intro _ μ hμ
  obtain ⟨φ, hφ, hφ2⟩ := exists_measurable_staircase_map
  have hm : Measurable fun s => canon (φ s) := measurable_canon.comp (measurable_of_words hφ)
  obtain ⟨p, q, h1, h2, h3, h4⟩ :=
    comparison hn hD1 hD μ hm (fun s => canon_zero (φ s)) l f K U V test
  refine ⟨p, q, h1, h2, h3, h4.trans (lintegral_mono fun z => ?_)⟩
  refine le_trans (le_of_eq ?_) (hφ2 z.1 z.2)
  rw [sum_canon]
  show _ = (gh 1 1 (φ z.1) (φ z.2) + gh 1 (-1) (φ z.1) (φ z.2) + gh (-1) 1 (φ z.1) (φ z.2) +
    gh (-1) (-1) (φ z.1) (φ z.2)) / 4
  unfold dir opp
  congr 1
  ring

end OMA.RendezvousGrid

theorem OMA.solution : OMA.R_opg_rendezvous_on_a_line_R1_H1_R2.H2 := by
  intro D hD1 _ hD l f K U V htest μ hμ
  exact OMA.RendezvousGrid.comparison_route (n := 22) (by norm_num) hD1 hD l f K U V
    (fun x y hx hy => htest.2 x y hx hy) μ hμ
