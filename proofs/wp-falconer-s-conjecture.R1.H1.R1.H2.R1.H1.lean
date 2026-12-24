import OMAReductions.R_wp_falconer_s_conjecture_R1_H1_R1_H2_R1

/-!
Finite Frostman samples via saturation. We maximize the length of a sequence
subject to constraints on all balls above a cutoff. Allowing repeated points
makes every point eligible for insertion. The resulting nearly saturated balls
give a lower bound on the mass before normalization.
-/

namespace FiniteFrostman

open Set Metric MeasureTheory
open scoped Classical ENNReal NNReal

variable {X : Type*} [MetricSpace X]

/-- The total cost of any finite cover by enlarged balls is bounded away from zero.
At a suitable Hausdorff scale the outer measure exceeds one. A single ball above
this scale already pays a fixed cost, and smaller balls can be charged by diameter. -/
lemma cover_cost [MeasurableSpace X] [BorelSpace X] {E : Set X} {s : ℝ}
    (hs : 0 < s) (hE : Measure.hausdorffMeasure s E = ∞) :
    ∃ c : ℝ, 0 < c ∧ ∀ (t : Finset E) (z : E → X) (r : E → ℝ),
      (∀ i, 0 < r i) → E ⊆ ⋃ i ∈ t, ball (z i) (4 * r i) →
      c ≤ ∑ i ∈ t, r i ^ s := by
  let m : Set X → ℝ≥0∞ := fun S => ediam S ^ s
  have htop : (⨆ R : ℝ≥0∞, ⨆ _ : 0 < R, OuterMeasure.mkMetric'.pre m R E) = ∞ := by
    simpa only [Measure.hausdorffMeasure, ← OuterMeasure.coe_mkMetric, OuterMeasure.mkMetric,
      OuterMeasure.mkMetric', OuterMeasure.iSup_apply, m] using hE
  obtain ⟨R, hR⟩ := lt_iSup_iff.mp (ENNReal.one_lt_top.trans_eq htop.symm)
  obtain ⟨hR, hμ⟩ := lt_iSup_iff.mp hR
  let μ := OuterMeasure.mkMetric'.pre m R
  obtain ⟨a, ha, haR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hR
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h8 : 0 < (8 : ℝ) ^ s := by positivity
  refine ⟨min ((a / 8 : ℝ) ^ s) (1 / 8 ^ s), by positivity, ?_⟩
  intro t z r hr hcov
  have hnonneg (i : E) : 0 ≤ r i ^ s := Real.rpow_nonneg (hr i).le _
  by_cases small : ∀ i ∈ t, 8 * r i ≤ (a : ℝ)
  · apply le_trans (min_le_right _ _)
    apply (div_le_iff₀' h8).mpr
    rw [Finset.mul_sum]
    have hp (i : E) (_ : i ∈ t) : 0 ≤ (8 : ℝ) ^ s * r i ^ s :=
      mul_nonneg h8.le (hnonneg i)
    apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg hp)).mp
    rw [ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg hp]
    calc
      1 ≤ μ E := hμ.le
      _ ≤ μ (⋃ i ∈ t, ball (z i) (4 * r i)) := measure_mono hcov
      _ ≤ ∑ i ∈ t, μ (ball (z i) (4 * r i)) := measure_biUnion_finset_le t _
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hd : ediam (ball (z i) (4 * r i)) ≤ ENNReal.ofReal (8 * r i) := by
          apply Metric.ediam_le_of_forall_dist_le
          intro x hx y hy
          linarith [dist_triangle_right x y (z i), mem_ball.mp hx, mem_ball.mp hy]
        have hdR : ENNReal.ofReal (8 * r i) ≤ R := by
          apply le_trans (ENNReal.ofReal_le_ofReal (small i hi))
          simpa using haR.le
        apply le_trans (OuterMeasure.mkMetric'.pre_le (m := m) (hd.trans hdR))
        dsimp [m]
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (hr i).le,
          ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num) (hr i).le) hs.le]
        exact ENNReal.rpow_le_rpow hd hs.le
  · push Not at small
    obtain ⟨i, hi, hbig⟩ := small
    apply le_trans (min_le_left _ _)
    exact (Real.rpow_le_rpow (by positivity) (show (a : ℝ) / 8 ≤ r i by linarith) hs.le).trans
      (Finset.single_le_sum (fun j _ => hnonneg j) hi)

/-- Count occurrences in an open ball, including repeated coordinates. -/
noncomputable def hits {n : ℕ} (x : Fin n → X) (z : X) (r : ℝ) : ℝ :=
  ∑ i, if dist (x i) z < r then (1 : ℝ) else 0

def Admissible (E : Set X) (s δ τ : ℝ) {n : ℕ} (x : Fin n → X) : Prop :=
  (∀ i, x i ∈ E) ∧ ∀ z : X, ∀ r : ℝ, δ ≤ r → τ * hits x z r ≤ r ^ s

/-- One ball containing the compact set bounds the length of every admissible
sequence. Thus we can maximize the length without taking a limit of samples. -/
lemma longest {E : Set X} (hE : IsCompact E) (hne : E.Nonempty) (s : ℝ)
    {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ (n : ℕ) (x : Fin n → X), Admissible E s δ τ x ∧
      ∀ y : Fin (n+1) → X, ¬Admissible E s δ τ y := by
  let A : Set ℕ := {n | ∃ x : Fin n → X, Admissible E s δ τ x}
  have hA : A.Nonempty := by
    refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    intro z r hr
    simpa [hits] using Real.rpow_nonneg (hδ.le.trans hr) s
  obtain ⟨z, _⟩ := hne
  obtain ⟨R, hR⟩ := hE.isBounded.subset_ball z
  let b := max R δ
  have hbounded : BddAbove A := by
    refine ⟨⌈b ^ s / τ⌉₊, ?_⟩
    rintro n ⟨x, hx, hballs⟩
    have hall (i : Fin n) : dist (x i) z < b :=
      (mem_ball.mp (hR (hx i))).trans_le (le_max_left _ _)
    have hb := hballs z b (le_max_right _ _)
    have hcount : hits x z b = n := by simp [hits, hall]
    rw [hcount] at hb
    have hn := ((le_div_iff₀' hτ).mpr hb).trans (Nat.le_ceil _)
    exact_mod_cast hn
  obtain ⟨x, hx⟩ := (show ∃ x : Fin (sSup A) → X, Admissible E s δ τ x from
    Nat.sSup_mem hA hbounded)
  exact ⟨sSup A, x, hx, fun y hy =>
    (Nat.not_succ_le_self _) (le_csSup hbounded (show sSup A + 1 ∈ A from ⟨y, hy⟩))⟩

/-- Every attempted insertion violates a ball constraint. The inserted point
is in that ball and the old mass already pays at least half its cost. -/
lemma saturated {E : Set X} {s δ τ : ℝ} {n : ℕ} {x : Fin n → X}
    (hs : 0 < s) (hδ : 0 < δ) (ht : 2 * τ ≤ δ ^ s)
    (hx : Admissible E s δ τ x) (hmax : ∀ y : Fin (n+1) → X, ¬Admissible E s δ τ y)
    (a : E) :
    ∃ (z : X) (r : ℝ), a.val ∈ ball z r ∧ δ ≤ r ∧ r ^ s ≤ 2 * τ * hits x z r := by
  let y : Fin (n+1) → X := Fin.cons a.val x
  have hy (i : Fin (n+1)) : y i ∈ E := by
    cases i using Fin.cases with
    | zero => simp [y]
    | succ i => simpa [y] using hx.1 i
  have hbad : ¬∀ z : X, ∀ r : ℝ, δ ≤ r → τ * hits y z r ≤ r ^ s :=
    fun h => hmax y ⟨hy, h⟩
  push Not at hbad
  obtain ⟨z, r, hr, hbad⟩ := hbad
  have hcount : hits y z r = (if dist a.val z < r then 1 else 0) + hits x z r := by
    simp only [hits, y, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [hcount] at hbad
  have ha : dist a.val z < r := by
    by_contra hn
    rw [if_neg hn, zero_add] at hbad
    exact hbad.not_ge (hx.2 z r hr)
  rw [if_pos ha] at hbad
  refine ⟨z, r, mem_ball.mpr ha, hr, ?_⟩
  linarith [ht.trans (Real.rpow_le_rpow hδ.le hr hs.le)]

/-- A finite disjoint subfamily whose fourfold enlargements cover the compact set. -/
lemma disjoint_cover {E : Set X} (hE : IsCompact E) (z : E → X) (r : E → ℝ)
    (hz : ∀ a : E, a.val ∈ ball (z a) (r a)) :
    ∃ t : Finset E, (t : Set E).PairwiseDisjoint (fun a => ball (z a) (r a)) ∧
      E ⊆ ⋃ a ∈ t, ball (z a) (4 * r a) := by
  have hc : E ⊆ ⋃ a : E, ball (z a) (r a) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hz ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hE.elim_finite_subcover _ (fun _ => isOpen_ball) hc
  obtain ⟨R, hR⟩ := (t.finite_toSet.image r).bddAbove
  obtain ⟨u, hu, hd, hu'⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    (t : Set E) z r R (fun a ha => hR (mem_image_of_mem r ha)) 4 (by norm_num)
  have hfin := t.finite_toSet.subset hu
  refine ⟨hfin.toFinset, by simpa only [hfin.coe_toFinset] using hd, ?_⟩
  intro x hx
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (ht hx)
  obtain ⟨b, hb, hab⟩ := hu' a ha
  exact mem_iUnion₂.mpr ⟨b, hfin.mem_toFinset.mpr hb, hab hxa⟩

/-- Each occurrence contributes to at most one disjoint ball. -/
lemma sum_hits {E : Set X} {z : E → X} {r : E → ℝ} {t : Finset E}
    (hd : (t : Set E).PairwiseDisjoint (fun a => ball (z a) (r a)))
    {n : ℕ} (x : Fin n → X) :
    ∑ a ∈ t, hits x (z a) (r a) ≤ n := by
  unfold hits
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_boole]
      norm_cast
      apply Finset.card_le_one.mpr
      intro a ha b hb
      obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb, hb'⟩ := Finset.mem_filter.mp hb
      by_contra hab
      exact Set.disjoint_left.mp (hd ha hb hab) (mem_ball.mpr ha') (mem_ball.mpr hb')
    _ = n := by simp

/-- Finite Frostman samples in a metric space. For a fixed positive exponent
of infinite Hausdorff measure, the constant works at every positive cutoff.
Every occurrence has the same weight. -/
theorem uniform_samples [MeasurableSpace X] [BorelSpace X] {E : Set X} {s : ℝ}
    (hE : IsCompact E) (hs : 0 < s) (hH : Measure.hausdorffMeasure s E = ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
      ∃ (n : ℕ) (x : Fin n → X), 0 < (n : ℝ) ∧ (∀ i, x i ∈ E) ∧
        ∀ z : X, ∀ r : ℝ, δ ≤ r →
          (∑ i with dist (x i) z < r, (n : ℝ)⁻¹) ≤ C * r ^ s := by
  have hne : E.Nonempty := by
    by_contra h
    simp [Set.not_nonempty_iff_eq_empty.mp h] at hH
  obtain ⟨c, hc, hcost⟩ := cover_cost hs hH
  refine ⟨2 / c, by positivity, ?_⟩
  intro δ hδ
  let τ := δ ^ s / 2
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨n, x, hx, hmax⟩ := longest hE hne s hδ hτ
  have ht : 2 * τ ≤ δ ^ s := by unfold τ; linarith
  choose z r hz hr hsat using saturated hs hδ ht hx hmax
  obtain ⟨t, hd, hcov⟩ := disjoint_cover hE z r hz
  have hlower : c ≤ 2 * τ * n := by
    calc
      c ≤ ∑ i ∈ t, r i ^ s := hcost t z r (fun i => hδ.trans_le (hr i)) hcov
      _ ≤ ∑ i ∈ t, 2 * τ * hits x (z i) (r i) := Finset.sum_le_sum fun i _ => hsat i
      _ = 2 * τ * ∑ i ∈ t, hits x (z i) (r i) := (Finset.mul_sum ..).symm
      _ ≤ 2 * τ * n := mul_le_mul_of_nonneg_left (sum_hits hd x) (by positivity)
  have hn : 0 < (n : ℝ) := pos_of_mul_pos_right (hc.trans_le hlower) (by positivity)
  refine ⟨n, x, hn, hx.1, ?_⟩
  intro y b hb
  have hcount : (∑ i with dist (x i) y < b, (n : ℝ)⁻¹) = hits x y b / n := by
    simp [hits, div_eq_mul_inv]
  rw [hcount, div_mul_eq_mul_div, div_le_div_iff₀ hn hc]
  have hnonneg : 0 ≤ hits x y b := by simp [hits]
  calc
    hits x y b * c ≤ hits x y b * (2 * τ * n) := mul_le_mul_of_nonneg_left hlower hnonneg
    _ = 2 * (τ * hits x y b) * n := by ring
    _ ≤ 2 * b ^ s * n := by gcongr; exact hx.2 y b hb

end FiniteFrostman

open MeasureTheory in
theorem OMA.solution : OMA.R_wp_falconer_s_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro E hE hdim
  obtain ⟨s, hs, hsdim⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hdim
  have hs' : (1 : ℝ) < s := by exact_mod_cast hs
  obtain ⟨C, hC, hsample⟩ := FiniteFrostman.uniform_samples hE (zero_lt_one.trans hs')
    (hausdorffMeasure_of_lt_dimH hsdim)
  refine ⟨s, C, hs', hC, ?_⟩
  intro ε hε
  obtain ⟨n, x, hn, hx, hball⟩ := hsample (ε / 2) (half_pos hε)
  refine ⟨ε / 2, half_pos hε, half_lt_self hε, n, x, fun _ => (n : ℝ)⁻¹, hx,
    fun _ => by positivity, ?_, hball⟩
  simp [hn.ne']
