import OMAReductions.R_mo_334845_R1

/-!
Poisson orchard in the first quadrant: exact Mecke identity and exponential domination.
The source question is by Joseph O'Rourke; the root statement was formalized by
@journeyseeker29-dotcom. The angular normalization follows the parent reduction
and the heuristic of Anders Kaseorg, with the limiting constant proposed by fedja.
Lauge Gregers Hedegaard's 2019 thesis concerns the full-plane model; no full-plane
formula is substituted for the quadrant law here.

The proof uses the Poisson size-bias identity, insertion/deletion of a labelled
tree, the exact cell partition and polar change of variables, and a blocking
rectangle of area r*s/18. It proves only H1, not the limiting angular law H2.
Primary source: https://mathoverflow.net/questions/334845/visibility-in-a-growing-orchard
-/



/-!
Private geometric measurability for the orchard of MO 334845.
The definitions of the orchard, its tree indices and centers are imported unchanged.
The compact closed unit ball parameterizes contact points; the retained circle
equation forces unit norm when the radius is positive, while including radius zero.
No asymptotic or Mecke formula is assumed or proved in this file.
-/

namespace MO334845Measurable

open OMA.S_mo_334845 MeasureTheory Set
open scoped ENNReal NNReal

def InsertionVisible (ω : Orchard) (x : Plane) (r : ℝ) : Prop :=
  ∃ p : Plane, dist p x = r ∧
    (∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q x) ∧
    ∀ i, IsTree ω i → ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω i)

lemma continuous_center (i : TreeIndex) : Continuous (fun ω : Orchard => center ω i) := by
  unfold OMA.S_mo_334845.center
  fun_prop

lemma isClosed_isTree (i : TreeIndex) : IsClosed {ω : Orchard | IsTree ω i} := by
  exact (isClosed_discrete {n : ℕ | i.2.2 < n}).preimage
    ((continuous_apply (i.1, i.2.1)).fst)

lemma isClosed_not_isTree (i : TreeIndex) : IsClosed {ω : Orchard | ¬ IsTree ω i} := by
  exact (isClosed_discrete {n : ℕ | ¬ i.2.2 < n}).preimage
    ((continuous_apply (i.1, i.2.1)).fst)

lemma forall_segment_iff (p c : Plane) (r : ℝ) :
    (∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q c) ↔
      ∀ τ : unitInterval, r ≤ dist ((τ : ℝ) • p) c := by
  rw [segment_eq_image]
  simp only [smul_zero, zero_add, forall_mem_image]
  constructor
  · intro h τ
    exact h τ.property
  · intro h τ hτ
    exact h ⟨τ, hτ⟩

abbrev Parameters := Orchard × Plane × ℝ
abbrev Direction := ↥(Metric.closedBall (0 : Plane) 1)

noncomputable def contact (z : Parameters × Direction) : Plane :=
  z.1.2.1 + z.1.2.2 • (z.2 : Plane)

lemma continuous_contact : Continuous contact := by
  unfold contact
  fun_prop

lemma circle_contact {p x : Plane} {r : ℝ} (hp : dist p x = r) :
    ∃ u : Direction, x + r • (u : Plane) = p := by
  have hr : 0 ≤ r := hp ▸ dist_nonneg
  by_cases hzero : r = 0
  · have hpx : p = x := dist_eq_zero.mp (hp.trans hzero)
    refine ⟨⟨0, by simp⟩, ?_⟩
    simp [hzero, hpx]
  · have hn : ‖r⁻¹ • (p - x)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hr, ← dist_eq_norm, hp]
      exact inv_mul_cancel₀ hzero
    refine ⟨⟨r⁻¹ • (p - x), ?_⟩, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right, hn] using (le_refl (1 : ℝ))
    · simp only [smul_smul, mul_inv_cancel₀ hzero, one_smul]
      abel

def ContactValid (z : Parameters × Direction) : Prop :=
  dist (contact z) z.1.2.1 = z.1.2.2 ∧
    (∀ τ : unitInterval, z.1.2.2 ≤ dist ((τ : ℝ) • contact z) z.1.2.1) ∧
    ∀ i : TreeIndex, ∀ τ : unitInterval,
      IsTree z.1.1 i → z.1.2.2 ≤ dist ((τ : ℝ) • contact z) (center z.1.1 i)

lemma isClosed_contactValid : IsClosed {z : Parameters × Direction | ContactValid z} := by
  have hc : Continuous (fun z : Parameters × Direction => z.1.2.1) := by fun_prop
  have hr : Continuous (fun z : Parameters × Direction => z.1.2.2) := by fun_prop
  have hω : Continuous (fun z : Parameters × Direction => z.1.1) := by fun_prop
  have hseg (τ : unitInterval) :
      Continuous (fun z : Parameters × Direction => (τ : ℝ) • contact z) :=
    continuous_contact.const_smul (τ : ℝ)
  have hcircle := isClosed_eq (continuous_contact.dist hc) hr
  have hself : IsClosed {z : Parameters × Direction |
      ∀ τ : unitInterval, z.1.2.2 ≤ dist ((τ : ℝ) • contact z) z.1.2.1} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun τ => isClosed_le hr
      ((hseg τ).dist hc)
  have hothers : IsClosed {z : Parameters × Direction |
      ∀ i : TreeIndex, ∀ τ : unitInterval,
        IsTree z.1.1 i → z.1.2.2 ≤ dist ((τ : ℝ) • contact z) (center z.1.1 i)} := by
    simp only [imp_iff_not_or, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun τ =>
      ((isClosed_not_isTree i).preimage hω).union
        (isClosed_le hr ((hseg τ).dist
          ((continuous_center i).comp hω)))
  exact hcircle.inter (hself.inter hothers)

lemma insertionVisible_iff_contact (z : Parameters) :
    InsertionVisible z.1 z.2.1 z.2.2 ↔ ∃ u : Direction, ContactValid (z, u) := by
  constructor
  · rintro ⟨p, hp, hs, ho⟩
    obtain ⟨u, hu⟩ := circle_contact hp
    refine ⟨u, ?_⟩
    change dist (z.2.1 + z.2.2 • (u : Plane)) z.2.1 = z.2.2 ∧ _
    simp only [contact, hu]
    exact ⟨hp, (forall_segment_iff _ _ _).mp hs,
      fun i τ hi => (forall_segment_iff _ _ _).mp (ho i hi) τ⟩
  · rintro ⟨u, hp, hs, ho⟩
    exact ⟨contact (z, u), hp, (forall_segment_iff _ _ _).mpr hs,
      fun i hi => (forall_segment_iff _ _ _).mpr (fun τ => ho i τ hi)⟩

/-- Joint closedness holds for all real radii, including the degenerate radius zero. -/
theorem isClosed_insertionVisible :
    IsClosed {z : Parameters | InsertionVisible z.1 z.2.1 z.2.2} := by
  let : CompactSpace Direction := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Plane) 1)
  have he : {z : Parameters | InsertionVisible z.1 z.2.1 z.2.2} =
      Prod.fst '' {z : Parameters × Direction | ContactValid z} := by
    ext z
    rw [mem_ofPred_eq, insertionVisible_iff_contact]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨(z, u), hu, rfl⟩
    · rintro ⟨⟨z', u⟩, hu, hz⟩
      exact ⟨u, hz ▸ hu⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ isClosed_contactValid

theorem measurableSet_insertionVisible :
    MeasurableSet {z : Parameters | InsertionVisible z.1 z.2.1 z.2.2} :=
  isClosed_insertionVisible.measurableSet

lemma visible_iff_insertion (ω : Orchard) (r : ℝ) (i : TreeIndex) :
    Visible ω r i ↔ IsTree ω i ∧ InsertionVisible ω (center ω i) r := by
  constructor
  · rintro ⟨hi, p, hp, ho⟩
    exact ⟨hi, p, hp, ho i hi, ho⟩
  · rintro ⟨hi, p, hp, _, ho⟩
    exact ⟨hi, p, hp, ho⟩

theorem isClosed_visible (i : TreeIndex) :
    IsClosed {z : Orchard × ℝ | Visible z.1 z.2 i} := by
  have hm : Continuous (fun z : Orchard × ℝ => (z.1, center z.1 i, z.2)) :=
    continuous_fst.prodMk (((continuous_center i).comp continuous_fst).prodMk continuous_snd)
  convert ((isClosed_isTree i).preimage continuous_fst).inter
      (isClosed_insertionVisible.preimage hm) using 1
  ext z
  exact visible_iff_insertion z.1 z.2 i

theorem measurable_visibleCount :
    Measurable (fun z : Orchard × ℝ => visibleCount z.1 z.2) := by
  apply measurable_encard.comp
  exact measurable_set_iff.mpr fun i =>
    measurableSet_setOfPred.mp (isClosed_visible i).measurableSet

theorem measurable_insertion_indicator :
    Measurable ({z : Parameters | InsertionVisible z.1 z.2.1 z.2.2}.indicator
      (fun _ => (1 : ℝ))) :=
  measurable_const.indicator measurableSet_insertionVisible

noncomputable def insertionProbability (μ : Measure Orchard) (x : Plane) (r : ℝ) : ℝ :=
  μ.real {ω | InsertionVisible ω x r}

theorem measurable_insertionProbability (μ : Measure Orchard) [SFinite μ] :
    Measurable (fun z : Plane × ℝ => insertionProbability μ z.1 z.2) := by
  exact (measurable_measure_prodMk_right (μ := μ)
    measurableSet_insertionVisible).ennreal_toReal

noncomputable def angularAverage (μ : Measure Orchard) (d : ℝ) (r t : ℝ) : ℝ :=
  (2 / Real.pi) * t * ∫ θ in Ioo 0 (Real.pi / 2),
    insertionProbability μ !₂[(t / (d * r)) * Real.cos θ,
      (t / (d * r)) * Real.sin θ] r

theorem measurable_angularAverage (μ : Measure Orchard) [SFinite μ] (d : ℝ) :
    Measurable (fun z : ℝ × ℝ => angularAverage μ d z.1 z.2) := by
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      ((!₂[(z.1.2 / (d * z.1.1)) * Real.cos z.2,
        (z.1.2 / (d * z.1.1)) * Real.sin z.2] : Plane), z.1.1)) := by
    fun_prop
  have hi := ((measurable_insertionProbability μ).comp hm).stronglyMeasurable
  have havg : Measurable (fun z : ℝ × ℝ => ∫ θ in Ioo 0 (Real.pi / 2),
      insertionProbability μ !₂[(z.2 / (d * z.1)) * Real.cos θ,
        (z.2 / (d * z.1)) * Real.sin θ] z.1) :=
    (hi.integral_prod_right' (ν := volume.restrict (Ioo 0 (Real.pi / 2)))).measurable
  exact (measurable_const.mul measurable_snd).mul havg

instance orchardLaw_probability (d : ℝ≥0) : IsProbabilityMeasure (orchardLaw d) := by
  unfold orchardLaw cellLaw
  infer_instance

/-- The exact angular integrand appearing in H1/H2 is jointly measurable;
no eventual restriction to positive radius or positive scaled distance is needed. -/
theorem measurable_orchard_angularAverage (d : ℝ≥0) :
    Measurable (fun z : ℝ × ℝ => angularAverage (orchardLaw d) d z.1 z.2) :=
  measurable_angularAverage (orchardLaw d) d

theorem aestronglyMeasurable_orchard_angularAverage (d : ℝ≥0) (r : ℝ) :
    AEStronglyMeasurable (angularAverage (orchardLaw d) d r)
      (volume.restrict (Ioi 0)) :=
  ((measurable_orchard_angularAverage d).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable

end MO334845Measurable


/-! Private finite-cell Mecke identity.  The positions are independent with a common
measure; no symmetry of the function of the ordered remaining positions is assumed.
The count reindexing is the elementary identity (n+1) P(N=n+1)=d P(N=n).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace MO334845Mecke

noncomputable section

lemma poisson_succ_mass (d : ℝ≥0) (n : ℕ) :
    (n + 1 : ℝ≥0∞) * poissonMeasure d {n+1} =
      (d : ℝ≥0∞) * poissonMeasure d {n} := by
  have hr : ((n+1 : ℕ) : ℝ) * (Real.exp (-(d:ℝ)) * (d:ℝ)^(n+1) /
      ((n+1).factorial : ℝ)) =
      (d:ℝ) * (Real.exp (-(d:ℝ)) * (d:ℝ)^n / (n.factorial:ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn1 : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have he := congrArg ENNReal.ofReal hr
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg (n+1)),
    ENNReal.ofReal_mul d.coe_nonneg] at he
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal] at he
  simpa only [poissonMeasure_singleton, Nat.cast_add, Nat.cast_one] using he

/-- Poisson count reindexing, valid also for infinite nonnegative expectations. -/
theorem poisson_size_bias (d : ℝ≥0) (g : ℕ → ℝ≥0∞) :
    (∫⁻ n, (n : ℝ≥0∞) * g n ∂poissonMeasure d) =
      (d : ℝ≥0∞) * ∫⁻ n, g (n+1) ∂poissonMeasure d := by
  simp only [lintegral_countable']
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  calc
    ((n+1 : ℕ) : ℝ≥0∞) * g (n+1) * poissonMeasure d {n+1}
        = (((n+1 : ℕ) : ℝ≥0∞) * poissonMeasure d {n+1}) * g (n+1) := by ac_rfl
    _ = ((d : ℝ≥0∞) * poissonMeasure d {n}) * g (n+1) := by
      rw [show ((n+1 : ℕ) : ℝ≥0∞) = (n+1 : ℝ≥0∞) by push_cast; rfl,
        poisson_succ_mass]
    _ = (d : ℝ≥0∞) * (g (n+1) * poissonMeasure d {n}) := by ac_rfl

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- Integrating one selected coordinate and its ordered complement. -/
lemma delete_one_integral {n : ℕ} (i : Fin (n+1))
    (F : X → (Fin n → X) → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x, F (x i) (fun j => x (i.succAbove j)) ∂Measure.pi (fun _ : Fin (n+1) => μ)) =
      ∫⁻ y, ∫⁻ x, F y x ∂Measure.pi (fun _ : Fin n => μ) ∂μ := by
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i
  calc
    _ = ∫⁻ p, F p.1 p.2 ∂μ.prod (Measure.pi (fun _ : Fin n => μ)) := by
      exact hp.lintegral_comp hF
    _ = _ := lintegral_prod _ hF.aemeasurable

/-- The sum over all selected coordinates contributes exactly n+1 identical integrals. -/
lemma finite_mecke {n : ℕ} (F : X → (Fin n → X) → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x, ∑ i : Fin (n+1), F (x i) (fun j => x (i.succAbove j))
      ∂Measure.pi (fun _ : Fin (n+1) => μ)) =
      (n+1 : ℝ≥0∞) * ∫⁻ y, ∫⁻ x, F y x ∂Measure.pi (fun _ : Fin n => μ) ∂μ := by
  rw [lintegral_finsetSum]
  · simp_rw [delete_one_integral μ _ F hF]
    simp
  · intro i _
    exact hF.comp (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).measurable

/-- Contribution of one cell whose used positions are the first n coordinates. -/
def contribution (F : (n : ℕ) → X → (Fin n → X) → ℝ≥0∞) :
    (n : ℕ) → (Fin n → X) → ℝ≥0∞
  | 0, _ => 0
  | n+1, x => ∑ i : Fin (n+1), F n (x i) (fun j => x (i.succAbove j))

/-- Mecke's identity for a Poisson number of independent positions in one cell.
The right side inserts one independently distributed marked point. -/
theorem poisson_cell_mecke (d : ℝ≥0)
    (F : (n : ℕ) → X → (Fin n → X) → ℝ≥0∞)
    (hF : ∀ n, Measurable (Function.uncurry (F n))) :
    (∫⁻ n, ∫⁻ x, contribution F n x ∂Measure.pi (fun _ : Fin n => μ)
      ∂poissonMeasure d) =
      (d : ℝ≥0∞) * ∫⁻ n, ∫⁻ y, ∫⁻ x, F n y x
        ∂Measure.pi (fun _ : Fin n => μ) ∂μ ∂poissonMeasure d := by
  let g : ℕ → ℝ≥0∞ := fun n => match n with
    | 0 => 0
    | m+1 => ∫⁻ y, ∫⁻ x, F m y x ∂Measure.pi (fun _ : Fin m => μ) ∂μ
  calc
    _ = ∫⁻ n, (n : ℝ≥0∞) * g n ∂poissonMeasure d := by
      apply lintegral_congr
      intro n
      cases n with
      | zero => simp [contribution, g]
      | succ n => simpa [contribution, g] using finite_mecke μ (F n) (hF n)
    _ = _ := poisson_size_bias d g

lemma measurable_contribution
    (F : (n : ℕ) → X → (Fin n → X) → ℝ≥0∞)
    (hF : ∀ n, Measurable (Function.uncurry (F n))) (n : ℕ) :
    Measurable (contribution F n) := by
  cases n with
  | zero => exact measurable_const
  | succ n =>
      apply Finset.measurable_sum
      intro i _
      exact (hF n).comp
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) i).measurable

variable [IsProbabilityMeasure μ]

omit [SigmaFinite μ] in
lemma prefix_measurePreserving (n : ℕ) :
    MeasurePreserving (fun x : ℕ → X => fun i : Fin n => x i)
      (Measure.infinitePi (fun _ : ℕ => μ)) (Measure.pi (fun _ : Fin n => μ)) := by
  refine ⟨by fun_prop, ?_⟩
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
    Measure.infinitePi_eq_pi]

/-- The same identity for the actual cell representation: a Poisson count and an
independent infinite sequence, of which only the first count positions are used. -/
theorem sequence_cell_mecke (d : ℝ≥0)
    (F : (n : ℕ) → X → (Fin n → X) → ℝ≥0∞)
    (hF : ∀ n, Measurable (Function.uncurry (F n))) :
    (∫⁻ cell : ℕ × (ℕ → X),
        contribution F cell.1 (fun i : Fin cell.1 => cell.2 i)
      ∂(poissonMeasure d).prod (Measure.infinitePi (fun _ : ℕ => μ))) =
      (d : ℝ≥0∞) * ∫⁻ n, ∫⁻ y, ∫⁻ x, F n y x
        ∂Measure.pi (fun _ : Fin n => μ) ∂μ ∂poissonMeasure d := by
  have hm : Measurable (fun cell : ℕ × (ℕ → X) =>
      contribution F cell.1 (fun i : Fin cell.1 => cell.2 i)) := by
    apply measurable_from_prod_countable_right
    intro n
    exact (measurable_contribution F hF n).comp (prefix_measurePreserving μ n).measurable
  rw [lintegral_prod _ hm.aemeasurable]
  calc
    _ = ∫⁻ n, ∫⁻ x, contribution F n x ∂Measure.pi (fun _ : Fin n => μ)
        ∂poissonMeasure d := by
      apply lintegral_congr
      intro n
      exact (prefix_measurePreserving μ n).lintegral_comp (measurable_contribution F hF n)
    _ = _ := poisson_cell_mecke μ d F hF

/-- Insertion form on exactly the count-times-infinite-sequence cell law.
It applies in particular to uniform positions on the unit square. -/
theorem sequence_cell_insertion (d : ℝ≥0)
    (F : (n : ℕ) → X → (Fin n → X) → ℝ≥0∞)
    (hF : ∀ n, Measurable (Function.uncurry (F n))) :
    (∫⁻ cell : ℕ × (ℕ → X),
        contribution F cell.1 (fun i : Fin cell.1 => cell.2 i)
      ∂(poissonMeasure d).prod (Measure.infinitePi (fun _ : ℕ => μ))) =
      (d : ℝ≥0∞) * ∫⁻ cell : ℕ × (ℕ → X), ∫⁻ y,
        F cell.1 y (fun i : Fin cell.1 => cell.2 i) ∂μ
        ∂(poissonMeasure d).prod (Measure.infinitePi (fun _ : ℕ => μ)) := by
  rw [sequence_cell_mecke μ d F hF]
  congr 1
  have hm : Measurable (fun cell : ℕ × (ℕ → X) =>
      ∫⁻ y, F cell.1 y (fun i : Fin cell.1 => cell.2 i) ∂μ) := by
    apply measurable_from_prod_countable_right
    intro n
    exact ((hF n).lintegral_prod_left' (μ := μ)).comp (prefix_measurePreserving μ n).measurable
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro n
  calc
    _ = ∫⁻ x, ∫⁻ y, F n y x ∂μ ∂Measure.pi (fun _ : Fin n => μ) :=
      lintegral_lintegral_swap (hF n).aemeasurable
    _ = _ := ((prefix_measurePreserving μ n).lintegral_comp
      ((hF n).lintegral_prod_left' (μ := μ))).symm

end

end MO334845Mecke

namespace MO334845Mecke

open OMA.S_mo_334845

/-- The insertion identity specialized to the exact uniform-square cell law of the statement. -/
theorem uniform_cell_insertion (d : ℝ≥0)
    (F : (n : ℕ) → (unitInterval × unitInterval) →
      (Fin n → unitInterval × unitInterval) → ℝ≥0∞)
    (hF : ∀ n, Measurable (Function.uncurry (F n))) :
    (∫⁻ cell : Cell,
      contribution F cell.1 (fun i : Fin cell.1 => cell.2 i) ∂cellLaw d) =
      (d : ℝ≥0∞) * ∫⁻ cell : Cell, ∫⁻ y,
        F cell.1 y (fun i : Fin cell.1 => cell.2 i) ∂volume ∂cellLaw d := by
  exact sequence_cell_insertion volume d F hF

end MO334845Mecke

namespace MO334845GlobalMecke

open OMA.S_mo_334845 MO334845Measurable MeasureTheory Set
open scoped ENNReal NNReal BigOperators

noncomputable section

abbrev Square := unitInterval × unitInterval
abbrev CellIndex := ℕ × ℕ

def index (c : CellIndex) (j : ℕ) : TreeIndex := (c.1, c.2, j)
def cellIndex (t : TreeIndex) : CellIndex := (t.1, t.2.1)

def location (c : CellIndex) (y : Square) : Plane :=
  !₂[(c.1 : ℝ) + (y.1 : ℝ), (c.2 : ℝ) + (y.2 : ℝ)]

def finiteCell {n : ℕ} (v : Fin n → Square) : Cell :=
  (n, fun j => if h : j < n then v ⟨j,h⟩ else 0)

def replace {n : ℕ} (ω : Orchard) (c : CellIndex) (v : Fin n → Square) : Orchard :=
  Function.update ω c (finiteCell v)

def Clear (ω : Orchard) (p : Plane) (r : ℝ) : Prop :=
  ∀ t, IsTree ω t → ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω t)

lemma isTree_update_same (ω : Orchard) (c : CellIndex) (z : Cell) (j : ℕ) :
    IsTree (Function.update ω c z) (index c j) ↔ j < z.1 := by
  simp [IsTree, index]

lemma center_update_same (ω : Orchard) (c : CellIndex) (z : Cell) (j : ℕ) :
    center (Function.update ω c z) (index c j) = location c (z.2 j) := by
  simp [OMA.S_mo_334845.center, index, location]

lemma isTree_update_other (ω : Orchard) (c : CellIndex) (z : Cell) (t : TreeIndex)
    (ht : cellIndex t ≠ c) :
    IsTree (Function.update ω c z) t ↔ IsTree ω t := by
  change (t.1,t.2.1) ≠ c at ht
  simp [IsTree, ht]

lemma center_update_other (ω : Orchard) (c : CellIndex) (z : Cell) (t : TreeIndex)
    (ht : cellIndex t ≠ c) :
    center (Function.update ω c z) t = center ω t := by
  change (t.1,t.2.1) ≠ c at ht
  simp [OMA.S_mo_334845.center, ht]

lemma clear_update (ω : Orchard) (c : CellIndex) (z : Cell) (p : Plane) (r : ℝ) :
    Clear (Function.update ω c z) p r ↔
      (∀ j : Fin z.1, ∀ q ∈ segment ℝ (0 : Plane) p,
        r ≤ dist q (location c (z.2 j))) ∧
      (∀ t, cellIndex t ≠ c → IsTree ω t →
        ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω t)) := by
  constructor
  · intro h
    constructor
    · intro j q hq
      have hh := h (index c j) ((isTree_update_same ω c z j).mpr j.isLt) q hq
      simpa only [center_update_same] using hh
    · intro t htc ht q hq
      have hh := h t ((isTree_update_other ω c z t htc).mpr ht) q hq
      simpa only [center_update_other ω c z t htc] using hh
  · rintro ⟨hl, ho⟩ t ht q hq
    by_cases htc : cellIndex t = c
    · have he : t = index c t.2.2 := by
        rcases t with ⟨a,b,k⟩
        cases c with | mk c1 c2 =>
          simp only [cellIndex, Prod.mk.injEq] at htc
          simp [index, htc.1, htc.2]
      rw [he] at ht ⊢
      rw [isTree_update_same] at ht
      rw [center_update_same]
      exact hl ⟨t.2.2,ht⟩ q hq
    · rw [center_update_other ω c z t htc]
      exact ho t htc ((isTree_update_other ω c z t htc).mp ht) q hq

lemma clear_replace {n : ℕ} (ω : Orchard) (c : CellIndex) (v : Fin n → Square)
    (p : Plane) (r : ℝ) :
    Clear (replace ω c v) p r ↔
      (∀ j : Fin n, ∀ q ∈ segment ℝ (0 : Plane) p,
        r ≤ dist q (location c (v j))) ∧
      (∀ t, cellIndex t ≠ c → IsTree ω t →
        ∀ q ∈ segment ℝ (0 : Plane) p, r ≤ dist q (center ω t)) := by
  simpa [replace, finiteCell] using clear_update ω c (finiteCell v) p r

/-- Deleting a marked tree preserves exactly the other obstacle disks.  The marked
tree's own disk is retained by the self-disk clause of InsertionVisible. -/
theorem visible_delete_iff {n : ℕ} (ω : Orchard) (c : CellIndex)
    (v : Fin (n+1) → Square) (i : Fin (n+1)) (r : ℝ) :
    Visible (replace ω c v) r (index c i) ↔
      InsertionVisible (replace ω c (fun j => v (i.succAbove j))) (location c (v i)) r := by
  have hit : IsTree (replace ω c v) (index c i) := by
    exact (isTree_update_same ω c (finiteCell v) i).mpr i.isLt
  have hc : center (replace ω c v) (index c i) = location c (v i) := by
    unfold replace
    rw [center_update_same]
    simp only [finiteCell, dif_pos i.isLt]
  constructor
  · rintro ⟨_, p, hp, hall⟩
    rw [hc] at hp
    obtain ⟨hl,ho⟩ := (clear_replace ω c v p r).mp hall
    refine ⟨p,hp,hl i,?_⟩
    exact (clear_replace ω c (fun j => v (i.succAbove j)) p r).mpr
      ⟨fun j => hl (i.succAbove j),ho⟩
  · rintro ⟨p,hp,hself,hrest⟩
    refine ⟨hit,p,?_,?_⟩
    · simpa only [hc] using hp
    · obtain ⟨hl,ho⟩ := (clear_replace ω c (fun j => v (i.succAbove j)) p r).mp hrest
      apply (clear_replace ω c v p r).mpr
      refine ⟨?_,ho⟩
      exact (i.forall_iff_succAbove).mpr ⟨hself,hl⟩

/-- The unused coordinates of a cell do not affect insertion visibility. -/
theorem insertion_truncate (ω : Orchard) (c : CellIndex) (z : Cell) (x : Plane) (r : ℝ) :
    InsertionVisible (replace ω c (fun j : Fin z.1 => z.2 j)) x r ↔
      InsertionVisible (Function.update ω c z) x r := by
  simp only [InsertionVisible]
  apply exists_congr
  intro p
  rw [show (∀ i, IsTree (replace ω c (fun j : Fin z.1 => z.2 j)) i →
        ∀ q ∈ segment ℝ (0 : Plane) p,
          r ≤ dist q (center (replace ω c (fun j : Fin z.1 => z.2 j)) i)) ↔
      Clear (Function.update ω c z) p r from
      (clear_replace ω c (fun j : Fin z.1 => z.2 j) p r).trans
        (clear_update ω c z p r).symm]
  rfl

section Resample

variable {I Y : Type*} [DecidableEq I] [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ]

/-- Replacing one coordinate by a fresh independent sample preserves the product law. -/
theorem resample_measurePreserving (c : I) :
    MeasurePreserving (fun z : Y × (I → Y) => Function.update z.2 c z.1)
      (μ.prod (Measure.infinitePi (fun _ : I => μ)))
      (Measure.infinitePi (fun _ : I => μ)) := by
  have hm : Measurable (fun z : Y × (I → Y) => Function.update z.2 c z.1) := by fun_prop
  refine ⟨hm, Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  rw [Measure.map_apply hm (MeasurableSet.pi s.finite_toSet.countable (fun i _ => ht i))]
  by_cases hc : c ∈ s
  · have he : (fun z : Y × (I → Y) => Function.update z.2 c z.1) ⁻¹' Set.pi s t =
        (t c) ×ˢ Set.pi (s.erase c) t := by
      ext ⟨y,ω⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod]
      constructor
      · intro h
        refine ⟨by simpa using h c hc,?_⟩
        intro i hi
        exact (Function.update_of_ne (Finset.mem_erase.mp hi).1 y ω) ▸ h i (Finset.mem_erase.mp hi).2
      · rintro ⟨hy,hω⟩ i hi
        by_cases hic : i = c
        · subst i; simpa using hy
        · simpa [Function.update_of_ne hic] using hω i (Finset.mem_erase.mpr ⟨hic,hi⟩)
    rw [he, Measure.prod_prod, Measure.infinitePi_pi (fun _ : I => μ) (fun i _ => ht i)]
    exact Finset.mul_prod_erase s (fun i => μ (t i)) hc
  · have he : (fun z : Y × (I → Y) => Function.update z.2 c z.1) ⁻¹' Set.pi s t =
        Set.univ ×ˢ Set.pi s t := by
      ext ⟨y,ω⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ, true_and]
      apply forall_congr'
      intro i
      apply imp_congr_right
      intro hi
      have hic : i ≠ c := by rintro rfl; exact hc hi
      simp [Function.update_of_ne hic]
    rw [he, Measure.prod_prod, measure_univ, one_mul,
      Measure.infinitePi_pi (fun _ : I => μ) (fun i _ => ht i)]

theorem lintegral_resample (c : I) (f : (I → Y) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f ω ∂Measure.infinitePi (fun _ : I => μ)) =
      ∫⁻ ω, ∫⁻ y, f (Function.update ω c y) ∂μ
        ∂Measure.infinitePi (fun _ : I => μ) := by
  have hm : Measurable (fun z : Y × (I → Y) => f (Function.update z.2 c z.1)) :=
    hf.comp (resample_measurePreserving μ c).measurable
  calc
    _ = ∫⁻ z : Y × (I → Y), f (Function.update z.2 c z.1)
        ∂μ.prod (Measure.infinitePi (fun _ : I => μ)) :=
      ((resample_measurePreserving μ c).lintegral_comp hf).symm
    _ = ∫⁻ y, ∫⁻ ω, f (Function.update ω c y)
        ∂Measure.infinitePi (fun _ : I => μ) ∂μ := lintegral_prod _ hm.aemeasurable
    _ = _ := lintegral_lintegral_swap hm.aemeasurable

end Resample

def visibleScore (ω : Orchard) (r : ℝ) (t : TreeIndex) : ℝ≥0∞ := by
  classical
  exact if Visible ω r t then 1 else 0

def cellScore (ω : Orchard) (c : CellIndex) (r : ℝ) : ℝ≥0∞ :=
  ∑' j, visibleScore ω r (index c j)

def insertedScore (ω : Orchard) (x : Plane) (r : ℝ) : ℝ≥0∞ := by
  classical
  exact if InsertionVisible ω x r then 1 else 0

def kernel (ω : Orchard) (c : CellIndex) (r : ℝ) (n : ℕ)
    (y : Square) (v : Fin n → Square) : ℝ≥0∞ :=
  insertedScore (replace ω c v) (location c y) r

lemma measurable_visibleScore (r : ℝ) (t : TreeIndex) :
    Measurable (fun ω => visibleScore ω r t) := by
  apply Measurable.ite _ measurable_const measurable_const
  exact (isClosed_visible t).measurableSet.preimage
    (measurable_id.prodMk measurable_const)

lemma measurable_cellScore (c : CellIndex) (r : ℝ) :
    Measurable (fun ω => cellScore ω c r) :=
  Measurable.tsum (fun j => measurable_visibleScore r (index c j))

lemma measurable_insertedScore :
    Measurable (fun z : Orchard × Plane × ℝ => insertedScore z.1 z.2.1 z.2.2) :=
  Measurable.ite measurableSet_insertionVisible measurable_const measurable_const

lemma measurable_location (c : CellIndex) : Measurable (location c) := by
  unfold location
  fun_prop

lemma measurable_finiteCell (n : ℕ) :
    Measurable (fun v : Fin n → Square => finiteCell v) := by
  apply measurable_const.prodMk
  apply measurable_pi_lambda
  intro j
  by_cases hj : j < n
  · simpa only [finiteCell, dif_pos hj] using
      (measurable_pi_apply (⟨j,hj⟩ : Fin n) : Measurable (fun v : Fin n → Square => v ⟨j,hj⟩))
  · simpa only [finiteCell, dif_neg hj] using
      (measurable_const : Measurable (fun _ : Fin n → Square => (0 : Square)))

lemma measurable_replace (ω : Orchard) (c : CellIndex) (n : ℕ) :
    Measurable (fun v : Fin n → Square => replace ω c v) := by
  unfold replace
  exact (measurable_update ω (a := c)).comp (measurable_finiteCell n)

lemma measurable_kernel (ω : Orchard) (c : CellIndex) (r : ℝ) (n : ℕ) :
    Measurable (Function.uncurry (kernel ω c r n)) := by
  change Measurable ((fun z : Orchard × Plane × ℝ => insertedScore z.1 z.2.1 z.2.2) ∘
    (fun z : Square × (Fin n → Square) => (replace ω c z.2, location c z.1, r)))
  exact measurable_insertedScore.comp
    (((measurable_replace ω c n).comp measurable_snd).prodMk
      (((measurable_location c).comp measurable_fst).prodMk measurable_const))

lemma cellScore_update (ω : Orchard) (c : CellIndex) (z : Cell) (r : ℝ) :
    cellScore (Function.update ω c z) c r =
      ∑ i : Fin z.1, visibleScore (Function.update ω c z) r (index c i) := by
  unfold cellScore
  rw [tsum_eq_sum (s := Finset.range z.1)]
  · exact (Fin.sum_univ_eq_sum_range _ _).symm
  · intro j hj
    have hn : ¬ Visible (Function.update ω c z) r (index c j) := by
      intro hv
      exact hj (Finset.mem_range.mpr ((isTree_update_same ω c z j).mp hv.1))
    simp [visibleScore,hn]

lemma visible_update_truncate (ω : Orchard) (c : CellIndex) (z : Cell)
    (i : Fin z.1) (r : ℝ) :
    Visible (Function.update ω c z) r (index c i) ↔
      Visible (replace ω c (fun j : Fin z.1 => z.2 j)) r (index c i) := by
  rw [visible_iff_insertion, visible_iff_insertion]
  have hit : IsTree (Function.update ω c z) (index c i) :=
    (isTree_update_same ω c z i).mpr i.isLt
  have hit' : IsTree (replace ω c (fun j : Fin z.1 => z.2 j)) (index c i) :=
    (isTree_update_same ω c (finiteCell (fun j : Fin z.1 => z.2 j)) i).mpr i.isLt
  have hc : center (replace ω c (fun j : Fin z.1 => z.2 j)) (index c i) =
      location c (z.2 i) := by
    unfold replace
    rw [center_update_same]
    simp only [finiteCell, dif_pos i.isLt]
  simp only [hit,hit',true_and,center_update_same,hc,insertion_truncate]

lemma cellScore_contribution (ω : Orchard) (c : CellIndex) (z : Cell) (r : ℝ) :
    cellScore (Function.update ω c z) c r =
      MO334845Mecke.contribution (kernel ω c r) z.1 (fun i : Fin z.1 => z.2 i) := by
  rw [cellScore_update]
  rcases z with ⟨n,s⟩
  cases n with
  | zero => simp [MO334845Mecke.contribution]
  | succ n =>
      apply Finset.sum_congr rfl
      intro i _
      simp only [visibleScore,kernel,insertedScore]
      rw [visible_update_truncate ω c (n+1,s) i r,
        visible_delete_iff ω c (fun j : Fin (n+1) => s j) i r]

/-- Mecke after fixing every exterior cell, using the exact visibility predicate. -/
theorem fixed_exterior_mecke (ω : Orchard) (c : CellIndex) (d : ℝ≥0) (r : ℝ) :
    (∫⁻ z, cellScore (Function.update ω c z) c r ∂cellLaw d) =
      (d : ℝ≥0∞) * ∫⁻ z, ∫⁻ y,
        insertedScore (Function.update ω c z) (location c y) r ∂volume ∂cellLaw d := by
  simp_rw [cellScore_contribution]
  rw [MO334845Mecke.uniform_cell_insertion d (kernel ω c r) (measurable_kernel ω c r)]
  congr 1
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro y
  simp only [kernel,insertedScore]
  rw [insertion_truncate ω c z (location c y) r]

lemma visibleCount_eq_cellScore (ω : Orchard) (r : ℝ) :
    (visibleCount ω r : ℝ≥0∞) = ∑' c : CellIndex, cellScore ω c r := by
  classical
  unfold visibleCount
  rw [← ENNReal.tsum_set_one, tsum_subtype _ (fun _ : TreeIndex => (1 : ℝ≥0∞))]
  change (∑' t : TreeIndex, if Visible ω r t then (1 : ℝ≥0∞) else 0) = _
  simp only [cellScore, visibleScore, index, ENNReal.tsum_prod']
  rfl

lemma measurable_insert_cell (c : CellIndex) (r : ℝ) :
    Measurable (fun z : Orchard × Square => insertedScore z.1 (location c z.2) r) := by
  change Measurable ((fun z : Orchard × Plane × ℝ => insertedScore z.1 z.2.1 z.2.2) ∘
    (fun z : Orchard × Square => (z.1,location c z.2,r)))
  exact measurable_insertedScore.comp
    (measurable_fst.prodMk
      (((measurable_location c).comp measurable_snd).prodMk measurable_const))

lemma expected_cell (c : CellIndex) (d : ℝ≥0) (r : ℝ) :
    (∫⁻ ω, cellScore ω c r ∂orchardLaw d) =
      (d : ℝ≥0∞) * ∫⁻ ω, ∫⁻ y, insertedScore ω (location c y) r ∂volume ∂orchardLaw d := by
  let : IsProbabilityMeasure (cellLaw d) := by unfold cellLaw; infer_instance
  have hr₁ := lintegral_resample (cellLaw d) c (fun ω => cellScore ω c r)
    (measurable_cellScore c r)
  have hm : Measurable (fun ω => ∫⁻ y, insertedScore ω (location c y) r ∂volume) :=
    (measurable_insert_cell c r).lintegral_prod_right'
  have hr₂ := lintegral_resample (cellLaw d) c
    (fun ω => ∫⁻ y, insertedScore ω (location c y) r ∂volume) hm
  change (∫⁻ ω, cellScore ω c r ∂Measure.infinitePi (fun _ : CellIndex => cellLaw d)) = _
  rw [hr₁]
  simp_rw [fixed_exterior_mecke]
  rw [lintegral_const_mul' (d : ℝ≥0∞) _ ENNReal.coe_ne_top]
  exact congrArg (fun z : ℝ≥0∞ => (d : ℝ≥0∞) * z) hr₂.symm

lemma measurableSet_fixed_insertion (x : Plane) (r : ℝ) :
    MeasurableSet {ω : Orchard | InsertionVisible ω x r} := by
  change MeasurableSet ((fun ω : Orchard => (ω,x,r)) ⁻¹'
    {z : Parameters | InsertionVisible z.1 z.2.1 z.2.2})
  exact measurableSet_insertionVisible.preimage
    (show Measurable (fun ω : Orchard => (ω,x,r)) from by fun_prop)

/-- Global Mecke for the exact orchard, before the geometric change to polar coordinates.
The formula holds for every real radius and every nonnegative intensity, and permits
infinite expectations. -/
theorem global_mecke (d : ℝ≥0) (r : ℝ) :
    (∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d) =
      (d : ℝ≥0∞) * ∑' c : CellIndex, ∫⁻ y : Square,
        (orchardLaw d) {ω | InsertionVisible ω (location c y) r} ∂volume := by
  simp_rw [visibleCount_eq_cellScore]
  rw [lintegral_tsum (fun c => (measurable_cellScore c r).aemeasurable)]
  simp_rw [expected_cell]
  rw [ENNReal.tsum_mul_left]
  congr 1
  apply tsum_congr
  intro c
  rw [lintegral_lintegral_swap (measurable_insert_cell c r).aemeasurable]
  apply lintegral_congr
  intro y
  change (∫⁻ ω, {ω | InsertionVisible ω (location c y) r}.indicator
    (fun _ => (1 : ℝ≥0∞)) ω ∂orchardLaw d) = _
  apply lintegral_indicator_one
  exact measurableSet_fixed_insertion (location c y) r

end
end MO334845GlobalMecke


/-! Private void probabilities for the actual Poisson-count / iid-sequence model.
No Mecke identity is used. -/
namespace MO334845Void

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def CellAvoids (A : Set X) (c : ℕ × (ℕ → X)) : Prop :=
  ∀ k : ℕ, k < c.1 → c.2 k ∉ A

noncomputable def markedCellLaw (d : ℝ≥0) : Measure (ℕ × (ℕ → X)) :=
  (poissonMeasure d).prod (Measure.infinitePi (fun _ : ℕ => μ))

instance markedCellLaw_probability (d : ℝ≥0) : IsProbabilityMeasure (markedCellLaw μ d) := by
  unfold markedCellLaw
  infer_instance

lemma measurableSet_cellAvoids {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet {c : ℕ × (ℕ → X) | CellAvoids A c} := by
  simp only [CellAvoids, imp_iff_not_or, not_lt, ofPred_forall]
  exact MeasurableSet.iInter fun k =>
    (measurableSet_le measurable_fst measurable_const).union
      (hA.compl.preimage ((measurable_pi_apply k).comp measurable_snd))

lemma prefix_avoid_probability {A : Set X} (hA : MeasurableSet A) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)) {x : ℕ → X | ∀ k, k < n → x k ∉ A} =
      μ Aᶜ ^ n := by
  have he : {x : ℕ → X | ∀ k, k < n → x k ∉ A} =
      Set.pi (Finset.range n) (fun _ => Aᶜ) := by
    ext x
    simp [Set.pi]
  rw [he, Measure.infinitePi_pi (fun _ : ℕ => μ) (fun _ _ => hA.compl)]
  simp

lemma poisson_power_integral (d : ℝ≥0) (q : ℝ) (hq : 0 ≤ q) :
    (∫⁻ n : ℕ, ENNReal.ofReal q ^ n ∂poissonMeasure d) =
      ENNReal.ofReal (Real.exp ((d : ℝ) * (q - 1))) := by
  have hs : HasSum (fun n : ℕ => Real.exp (-(d : ℝ)) *
      ((d : ℝ) * q) ^ n / (n.factorial : ℝ))
      (Real.exp ((d : ℝ) * (q - 1))) := by
    have hb := (NormedSpace.expSeries_div_hasSum_exp ((d : ℝ) * q)).mul_left
      (Real.exp (-(d : ℝ)))
    have he : Real.exp (-(d : ℝ)) * NormedSpace.exp ((d : ℝ) * q) =
        Real.exp ((d : ℝ) * (q - 1)) := by
      rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
      congr 1
      ring
    rw [he] at hb
    simpa only [mul_div_assoc] using hb
  rw [lintegral_countable', ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
  apply tsum_congr
  intro n
  rw [poissonMeasure_singleton, ← ENNReal.ofReal_pow hq,
    ← ENNReal.ofReal_mul (pow_nonneg hq n)]
  congr 1
  rw [mul_pow]
  ring

/-- Exact void probability in a cell, including empty/full forbidden mark sets. -/
theorem cell_void_probability (d : ℝ≥0) {A : Set X} (hA : MeasurableSet A) :
    markedCellLaw μ d {c | CellAvoids A c} =
      ENNReal.ofReal (Real.exp (-(d : ℝ) * μ.real A)) := by
  unfold markedCellLaw
  rw [Measure.prod_apply (measurableSet_cellAvoids hA)]
  change (∫⁻ n : ℕ, (Measure.infinitePi (fun _ : ℕ => μ))
    {x : ℕ → X | ∀ k, k < n → x k ∉ A} ∂poissonMeasure d) = _
  simp_rw [prefix_avoid_probability μ hA]
  have hq : ENNReal.ofReal (μ.real Aᶜ) = μ Aᶜ :=
    ENNReal.ofReal_toReal (measure_ne_top μ Aᶜ)
  rw [← hq, poisson_power_integral d _ measureReal_nonneg]
  have hc : μ.real A + μ.real Aᶜ = 1 := by
    simpa using measureReal_add_measureReal_compl (μ := μ) hA
  congr 2
  nlinarith

variable {ι : Type*}

/-- Independence gives the exact void probability for any finite collection of cells. -/
theorem finite_cells_void_probability (d : ℝ≥0) (s : Finset ι) (A : ι → Set X)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    (Measure.infinitePi (fun _ : ι => markedCellLaw μ d))
      {ω | ∀ i ∈ s, CellAvoids (A i) (ω i)} =
      ENNReal.ofReal (Real.exp (-(d : ℝ) * ∑ i ∈ s, μ.real (A i))) := by
  classical
  have he : {ω : ι → ℕ × (ℕ → X) | ∀ i ∈ s, CellAvoids (A i) (ω i)} =
      Set.pi s (fun i => {c | CellAvoids (A i) c}) := rfl
  rw [he, Measure.infinitePi_pi (fun _ : ι => markedCellLaw μ d)
    (fun i hi => measurableSet_cellAvoids (hA i hi))]
  have hp : (∏ i ∈ s, markedCellLaw μ d {c | CellAvoids (A i) c}) =
      ∏ i ∈ s, ENNReal.ofReal (Real.exp (-(d : ℝ) * μ.real (A i))) :=
    Finset.prod_congr rfl (fun i hi => cell_void_probability μ d (hA i hi))
  rw [hp, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le),
    ← Real.exp_sum]
  congr 2
  rw [Finset.mul_sum]

end MO334845Void


namespace MO334845Void

open OMA.S_mo_334845 MeasureTheory Set
open scoped ENNReal NNReal BigOperators

def cellPoint (c : ℕ × ℕ) (u : unitInterval × unitInterval) : Plane :=
  !₂[(c.1 : ℝ) + (u.1 : ℝ), (c.2 : ℝ) + (u.2 : ℝ)]

def OrchardAvoids (B : Set Plane) (ω : Orchard) : Prop :=
  ∀ i, IsTree ω i → OMA.S_mo_334845.center ω i ∉ B

lemma continuous_cellPoint (c : ℕ × ℕ) : Continuous (cellPoint c) := by
  unfold cellPoint
  fun_prop

lemma orchardAvoids_iff_cells (B : Set Plane) (ω : Orchard) :
    OrchardAvoids B ω ↔ ∀ c : ℕ × ℕ, CellAvoids (cellPoint c ⁻¹' B) (ω c) := by
  constructor
  · intro h c k hk
    exact h (c.1, c.2, k) hk
  · intro h i hi
    exact h (i.1, i.2.1) i.2.2 hi

/-- Exact void probability in the imported orchard, when the region meets
only cells from the explicitly given finite set. -/
theorem orchard_void_probability_finite_cover (d : ℝ≥0) (B : Set Plane)
    (hB : MeasurableSet B) (s : Finset (ℕ × ℕ))
    (hcover : ∀ c u, cellPoint c u ∈ B → c ∈ s) :
    orchardLaw d {ω | OrchardAvoids B ω} =
      ENNReal.ofReal (Real.exp (-(d : ℝ) * ∑ c ∈ s,
        (volume : Measure (unitInterval × unitInterval)).real (cellPoint c ⁻¹' B))) := by
  have he : {ω : Orchard | OrchardAvoids B ω} =
      {ω | ∀ c ∈ s, CellAvoids (cellPoint c ⁻¹' B) (ω c)} := by
    ext ω
    rw [mem_ofPred_eq, orchardAvoids_iff_cells]
    constructor
    · exact fun h c _ => h c
    · intro h c k hk hc
      exact h c (hcover c ((ω c).2 k) hc) k hk hc
  rw [he]
  exact finite_cells_void_probability (volume : Measure (unitInterval × unitInterval))
    d s (fun c => cellPoint c ⁻¹' B)
    (fun c _ => hB.preimage (continuous_cellPoint c).measurable)

/-- A coordinate bound gives a concrete finite cover by lattice cells. -/
lemma finite_cover_of_coordinate_bound (B : Set Plane) (M : ℕ)
    (hB : ∀ z ∈ B, z 0 ≤ M ∧ z 1 ≤ M) :
    ∀ c u, cellPoint c u ∈ B →
      c ∈ (Finset.range (M+1)).product (Finset.range (M+1)) := by
  intro c u hu
  have hb := hB (cellPoint c u) hu
  have h0 : (c.1 : ℝ) + (u.1 : ℝ) ≤ M := hb.1
  have h1 : (c.2 : ℝ) + (u.2 : ℝ) ≤ M := hb.2
  have hc0 : c.1 ≤ M := by
    exact_mod_cast (show (c.1 : ℝ) ≤ M by linarith [u.1.property.1])
  have hc1 : c.2 ≤ M := by
    exact_mod_cast (show (c.2 : ℝ) ≤ M by linarith [u.2.property.1])
  exact Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hc0),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hc1)⟩

theorem orchard_void_probability_bounded (d : ℝ≥0) (B : Set Plane)
    (hB : MeasurableSet B) (M : ℕ) (hbound : ∀ z ∈ B, z 0 ≤ M ∧ z 1 ≤ M) :
    orchardLaw d {ω | OrchardAvoids B ω} =
      ENNReal.ofReal (Real.exp (-(d : ℝ) *
        ∑ c ∈ (Finset.range (M+1)).product (Finset.range (M+1)),
          (volume : Measure (unitInterval × unitInterval)).real (cellPoint c ⁻¹' B))) :=
  orchard_void_probability_finite_cover d B hB _ (finite_cover_of_coordinate_bound B M hbound)

end MO334845Void


namespace MO334845Void

open OMA.S_mo_334845 MeasureTheory Set
open scoped ENNReal NNReal BigOperators

def pairToPlane (z : ℝ × ℝ) : Plane := !₂[z.1, z.2]

lemma pairToPlane_measurePreserving : MeasurePreserving pairToPlane := by
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow)

lemma shifted_unit_interval (i : ℕ) :
    MeasurePreserving (fun u : unitInterval => (i : ℝ) + (u : ℝ)) volume
      (volume.restrict (Ico (i : ℝ) ((i : ℝ) + 1))) := by
  have ht := (measurePreserving_add_left (volume : Measure ℝ) (i : ℝ)).restrict_preimage
    (measurableSet_Icc (a := (i : ℝ)) (b := (i : ℝ) + 1))
  have he : (fun x : ℝ => (i : ℝ) + x) ⁻¹' Icc (i : ℝ) ((i : ℝ) + 1) = Icc 0 1 := by
    ext x
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h0,h1⟩ <;> constructor <;> linarith
  rw [he] at ht
  rw [restrict_Ico_eq_restrict_Icc]
  exact ht.comp unitInterval.measurePreserving_coe

def coordinateCell (c : ℕ × ℕ) (u : unitInterval × unitInterval) : ℝ × ℝ :=
  ((c.1 : ℝ) + (u.1 : ℝ), (c.2 : ℝ) + (u.2 : ℝ))

def cellRectangle (c : ℕ × ℕ) : Set (ℝ × ℝ) :=
  Ico (c.1 : ℝ) ((c.1 : ℝ) + 1) ×ˢ Ico (c.2 : ℝ) ((c.2 : ℝ) + 1)

lemma coordinateCell_measurePreserving (c : ℕ × ℕ) :
    MeasurePreserving (coordinateCell c) volume (volume.restrict (cellRectangle c)) := by
  have h := (shifted_unit_interval c.1).prod (shifted_unit_interval c.2)
  rw [Measure.prod_restrict] at h
  exact h

lemma cell_mass_eq {B : Set Plane} (hB : MeasurableSet B) (c : ℕ × ℕ) :
    (volume : Measure (unitInterval × unitInterval)) (cellPoint c ⁻¹' B) =
      volume ((pairToPlane ⁻¹' B) ∩ cellRectangle c) := by
  have hpre : MeasurableSet (pairToPlane ⁻¹' B) :=
    hB.preimage pairToPlane_measurePreserving.measurable
  have hm := (coordinateCell_measurePreserving c).measure_preimage hpre.nullMeasurableSet
  rw [Measure.restrict_apply hpre] at hm
  exact hm

lemma rectangle_index_unique {c d : ℕ × ℕ} {z : ℝ × ℝ}
    (hc : z ∈ cellRectangle c) (hd : z ∈ cellRectangle d) : c = d := by
  have hc0 := (Nat.floor_eq_iff ((Nat.cast_nonneg c.1).trans hc.1.1)).mpr hc.1
  have hd0 := (Nat.floor_eq_iff ((Nat.cast_nonneg d.1).trans hd.1.1)).mpr hd.1
  have hc1 := (Nat.floor_eq_iff ((Nat.cast_nonneg c.2).trans hc.2.1)).mpr hc.2
  have hd1 := (Nat.floor_eq_iff ((Nat.cast_nonneg d.2).trans hd.2.1)).mpr hd.2
  exact Prod.ext (hc0.symm.trans hd0) (hc1.symm.trans hd1)

lemma grid_union (M : ℕ) :
    (⋃ c ∈ (Finset.range M).product (Finset.range M), cellRectangle c) =
      Ico (0 : ℝ) M ×ˢ Ico (0 : ℝ) M := by
  ext z
  constructor
  · intro hz
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.mp hz
    obtain ⟨hc0, hc1⟩ := Finset.mem_product.mp hc
    have h0 : (c.1 : ℝ) + 1 ≤ M := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hc0)
    have h1 : (c.2 : ℝ) + 1 ≤ M := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hc1)
    exact ⟨⟨(Nat.cast_nonneg c.1).trans hzc.1.1, hzc.1.2.trans_le h0⟩,
      ⟨(Nat.cast_nonneg c.2).trans hzc.2.1, hzc.2.2.trans_le h1⟩⟩
  · rintro ⟨hz0,hz1⟩
    refine mem_iUnion₂.mpr ⟨(⌊z.1⌋₊,⌊z.2⌋₊), ?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr ((Nat.floor_lt hz0.1).mpr hz0.2),
          Finset.mem_range.mpr ((Nat.floor_lt hz1.1).mpr hz1.2)⟩
    · exact ⟨⟨Nat.floor_le hz0.1, Nat.lt_floor_add_one z.1⟩,
        ⟨Nat.floor_le hz1.1, Nat.lt_floor_add_one z.2⟩⟩

theorem sum_cell_masses {B : Set Plane} (hB : MeasurableSet B) (M : ℕ) :
    (∑ c ∈ (Finset.range M).product (Finset.range M),
      (volume : Measure (unitInterval × unitInterval)) (cellPoint c ⁻¹' B)) =
        volume ((pairToPlane ⁻¹' B) ∩ (Ico (0 : ℝ) M ×ˢ Ico (0 : ℝ) M)) := by
  classical
  simp_rw [cell_mass_eq hB]
  have hd : PairwiseDisjoint (↑((Finset.range M).product (Finset.range M)))
      (fun c => (pairToPlane ⁻¹' B) ∩ cellRectangle c) := by
    intro c _ d _ hcd
    apply Set.disjoint_left.mpr
    intro z hzc hzd
    exact hcd (rectangle_index_unique hzc.2 hzd.2)
  rw [← measure_biUnion_finset hd (fun c _ =>
    (hB.preimage pairToPlane_measurePreserving.measurable).inter
      (measurableSet_Ico.prod measurableSet_Ico))]
  congr 1
  rw [← grid_union M]
  ext z
  simp only [mem_iUnion, mem_inter_iff]
  constructor
  · rintro ⟨c,hc,hBz,hcz⟩
    exact ⟨hBz,c,hc,hcz⟩
  · rintro ⟨hBz,c,hc,hcz⟩
    exact ⟨c,hc,hBz,hcz⟩

/-- Exact area identity: overlaps of the original closed cells have disappeared
through the atomless replacement of each Icc by Ico. -/
theorem sum_cell_masses_eq_area {B : Set Plane} (hB : MeasurableSet B) (M : ℕ)
    (hbox : ∀ z ∈ B, (0 ≤ z 0 ∧ z 0 < M) ∧ (0 ≤ z 1 ∧ z 1 < M)) :
    (∑ c ∈ (Finset.range M).product (Finset.range M),
      (volume : Measure (unitInterval × unitInterval)) (cellPoint c ⁻¹' B)) = volume B := by
  rw [sum_cell_masses hB M]
  have hs : pairToPlane ⁻¹' B ⊆ Ico (0 : ℝ) M ×ˢ Ico (0 : ℝ) M := by
    intro z hz
    exact hbox (pairToPlane z) hz
  rw [inter_eq_left.mpr hs]
  exact pairToPlane_measurePreserving.measure_preimage hB.nullMeasurableSet

theorem sum_cell_real_masses_eq_area {B : Set Plane} (hB : MeasurableSet B) (M : ℕ)
    (hbox : ∀ z ∈ B, (0 ≤ z 0 ∧ z 0 < M) ∧ (0 ≤ z 1 ∧ z 1 < M)) :
    (∑ c ∈ (Finset.range M).product (Finset.range M),
      (volume : Measure (unitInterval × unitInterval)).real (cellPoint c ⁻¹' B)) =
      (volume : Measure Plane).real B := by
  have he := congrArg ENNReal.toReal (sum_cell_masses_eq_area hB M hbox)
  simpa only [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), measureReal_def] using he

/-- The imported cell process has the usual Poisson void law for every measurable
region in a bounded quadrant box. -/
theorem orchard_void_probability_area (d : ℝ≥0) (B : Set Plane) (hB : MeasurableSet B)
    (M : ℕ) (hbox : ∀ z ∈ B, (0 ≤ z 0 ∧ z 0 ≤ M) ∧ (0 ≤ z 1 ∧ z 1 ≤ M)) :
    orchardLaw d {ω | OrchardAvoids B ω} =
      ENNReal.ofReal (Real.exp (-(d : ℝ) * (volume : Measure Plane).real B)) := by
  rw [orchard_void_probability_bounded d B hB M (fun z hz =>
    ⟨(hbox z hz).1.2, (hbox z hz).2.2⟩)]
  rw [sum_cell_real_masses_eq_area hB (M+1) (fun z hz => ?_)]
  have h := hbox z hz
  push_cast
  exact ⟨⟨h.1.1, by linarith [h.1.2]⟩, ⟨h.2.1, by linarith [h.2.2]⟩⟩

end MO334845Void




namespace MO334845Polar

open OMA.S_mo_334845 MO334845Measurable MO334845GlobalMecke MO334845Void
  MeasureTheory Set Real
open scoped ENNReal NNReal BigOperators

noncomputable section

def quadrant : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0
def openQuadrant : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
def polarQuadrant : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo 0 (Real.pi/2)

lemma cells_union : (⋃ c : ℕ × ℕ, cellRectangle c) = quadrant := by
  ext z
  constructor
  · intro hz
    obtain ⟨c,hc⟩ := mem_iUnion.mp hz
    exact ⟨(Nat.cast_nonneg c.1).trans hc.1.1,
      (Nat.cast_nonneg c.2).trans hc.2.1⟩
  · rintro ⟨hx,hy⟩
    exact mem_iUnion.mpr ⟨(⌊z.1⌋₊,⌊z.2⌋₊),
      ⟨⟨Nat.floor_le hx,Nat.lt_floor_add_one z.1⟩,
        ⟨Nat.floor_le hy,Nat.lt_floor_add_one z.2⟩⟩⟩

lemma cells_disjoint : Pairwise (fun c d => Disjoint (cellRectangle c) (cellRectangle d)) := by
  intro c d hcd
  apply Set.disjoint_left.mpr
  intro z hc hd
  exact hcd (rectangle_index_unique hc hd)

theorem sum_cell_lintegrals (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∑' c : ℕ × ℕ, ∫⁻ y : unitInterval × unitInterval, g (coordinateCell c y)) =
      ∫⁻ z in quadrant, g z := by
  simp_rw [(coordinateCell_measurePreserving _).lintegral_comp hg]
  have he := lintegral_iUnion (μ := volume) (s := cellRectangle)
    (fun c => measurableSet_Ico.prod measurableSet_Ico) cells_disjoint g
  rw [cells_union] at he
  exact he.symm

def insertionProb (d : ℝ≥0) (r : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  (orchardLaw d) {ω | InsertionVisible ω (pairToPlane z) r}

lemma measurable_insertionProb (d : ℝ≥0) (r : ℝ) : Measurable (insertionProb d r) := by
  change Measurable ((fun z : Plane × ℝ => (orchardLaw d)
    {ω | InsertionVisible ω z.1 z.2}) ∘ (fun z : ℝ × ℝ => (pairToPlane z,r)))
  exact (measurable_measure_prodMk_right (μ := orchardLaw d)
    measurableSet_insertionVisible).comp
      (pairToPlane_measurePreserving.measurable.prodMk measurable_const)

theorem mecke_quadrant (d : ℝ≥0) (r : ℝ) :
    (∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d) =
      (d : ℝ≥0∞) * ∫⁻ z in quadrant, insertionProb d r z := by
  rw [global_mecke]
  congr 1
  exact sum_cell_lintegrals (insertionProb d r) (measurable_insertionProb d r)

lemma quadrant_restrict : (volume : Measure (ℝ × ℝ)).restrict quadrant =
    volume.restrict openQuadrant := by
  change (volume.prod volume).restrict (Ici 0 ×ˢ Ici 0) =
    (volume.prod volume).restrict (Ioi 0 ×ˢ Ioi 0)
  rw [← Measure.prod_restrict, ← Measure.prod_restrict,
    restrict_Ioi_eq_restrict_Ici]

lemma polar_mem_openQuadrant {s θ : ℝ} (hs : 0 < s)
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    (s * Real.cos θ,s * Real.sin θ) ∈ openQuadrant ↔ θ ∈ Ioo 0 (Real.pi/2) := by
  change (0 < s * Real.cos θ ∧ 0 < s * Real.sin θ) ↔ _
  simp only [mul_pos_iff_of_pos_left hs]
  constructor
  · rintro ⟨hc,hn⟩
    have hpos : 0 < θ := by
      by_contra ht
      have ht' : θ ≤ 0 := le_of_not_gt ht
      rcases lt_or_eq_of_le ht' with hlt | rfl
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt hlt hθ.1).not_gt hn
      · simp at hn
    have hhalf : θ < Real.pi/2 := by
      by_contra ht
      have ht' : Real.pi/2 ≤ θ := le_of_not_gt ht
      rcases lt_or_eq_of_le ht' with hlt | he
      · exact (Real.cos_neg_of_pi_div_two_lt_of_lt hlt
          (by linarith [Real.pi_pos,hθ.2])).not_gt hc
      · rw [← he,Real.cos_pi_div_two] at hc
        exact lt_irrefl _ hc
    exact ⟨hpos,hhalf⟩
  · rintro ⟨h0,h1⟩
    exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],h1⟩,
      Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])⟩

lemma polarQuadrant_subset : polarQuadrant ⊆ polarCoord.target := by
  rintro ⟨s,θ⟩ ⟨hs,hθ⟩
  exact ⟨hs,by constructor <;> linarith [hθ.1,hθ.2,Real.pi_pos]⟩

/-- Polar coordinates on the first quadrant; boundaries are null, without any
finiteness requirement on the nonnegative integral. -/
theorem quadrant_polar_lintegral (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in quadrant, g z) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) (Real.pi/2),
        ENNReal.ofReal s * g (s * Real.cos θ,s * Real.sin θ) := by
  rw [quadrant_restrict]
  have hQ : MeasurableSet openQuadrant := measurableSet_Ioi.prod measurableSet_Ioi
  have hP : MeasurableSet polarQuadrant := measurableSet_Ioi.prod measurableSet_Ioo
  have hp := lintegral_comp_polarCoord_symm (openQuadrant.indicator g)
  rw [lintegral_indicator hQ] at hp
  rw [← hp]
  have he : (∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 • openQuadrant.indicator g (polarCoord.symm p)) =
      ∫⁻ p in polarCoord.target,
        polarQuadrant.indicator (fun p => ENNReal.ofReal p.1 * g (polarCoord.symm p)) p := by
    apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    change ENNReal.ofReal p.1 • openQuadrant.indicator g
      (p.1 * Real.cos p.2,p.1 * Real.sin p.2) = _
    have hm := polar_mem_openQuadrant hp.1 hp.2
    change (p.1 * Real.cos p.2,p.1 * Real.sin p.2) ∈ openQuadrant ↔ _ at hm
    by_cases hθ : p.2 ∈ Ioo 0 (Real.pi/2)
    · have hpol : p ∈ polarQuadrant := ⟨hp.1,hθ⟩
      rw [Set.indicator_of_mem (hm.mpr hθ), Set.indicator_of_mem hpol]
      rfl
    · have hpol : p ∉ polarQuadrant := fun h => hθ h.2
      rw [Set.indicator_of_notMem (fun h => hθ (hm.mp h)), Set.indicator_of_notMem hpol]
      simp
  rw [he,setLIntegral_indicator hP,inter_eq_left.mpr polarQuadrant_subset]
  change (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi/2),
    ENNReal.ofReal p.1 * g (p.1 * Real.cos p.2,p.1 * Real.sin p.2)) = _
  change (∫⁻ p, ENNReal.ofReal p.1 * g (p.1 * Real.cos p.2,p.1 * Real.sin p.2)
    ∂(volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi/2))) = _
  rw [← Measure.prod_restrict]
  exact lintegral_prod _ ((measurable_fst.ennreal_ofReal.mul
    (hg.comp (show Measurable (fun p : ℝ × ℝ =>
      (p.1 * Real.cos p.2,p.1 * Real.sin p.2)) from by fun_prop))).aemeasurable)

theorem mecke_polar (d : ℝ≥0) (r : ℝ) :
    (∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d) =
      (d : ℝ≥0∞) * ∫⁻ s in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) (Real.pi/2),
        ENNReal.ofReal s * insertionProb d r (s * Real.cos θ,s * Real.sin θ) := by
  rw [mecke_quadrant,quadrant_polar_lintegral _ (measurable_insertionProb d r)]

/-- Positive radial rescaling, with the Jacobian and the radial weight both explicit. -/
lemma radial_rescale (a : ℝ) (ha : 0 < a) (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    (ENNReal.ofReal a)^2 * (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * h s) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t * h (t/a) := by
  have hm : MeasurePreserving (fun s : ℝ => a*s)
      (ENNReal.ofReal a • volume) volume := by
    refine ⟨by fun_prop,?_⟩
    rw [Measure.map_smul]
    simpa only [abs_of_pos ha] using Real.smul_map_volume_mul_left ha.ne'
  have hp := hm.restrict_preimage (measurableSet_Ioi (a := (0 : ℝ)))
  have hs : (fun s : ℝ => a*s) ⁻¹' Ioi 0 = Ioi 0 := by
    ext s
    simp only [mem_preimage,mem_Ioi,mul_pos_iff_of_pos_left ha]
  rw [hs,Measure.restrict_smul] at hp
  have hf : Measurable (fun t : ℝ => ENNReal.ofReal t * h (t/a)) := by
    exact measurable_id.ennreal_ofReal.mul (hh.comp (by fun_prop))
  have he := hp.lintegral_comp hf
  have harg (s : ℝ) : a*s/a = s := by field_simp [ha.ne']
  rw [lintegral_smul_measure] at he
  simp only [smul_eq_mul] at he
  simp_rw [harg, ENNReal.ofReal_mul ha.le] at he
  simp_rw [mul_assoc] at he
  rw [lintegral_const_mul' (ENNReal.ofReal a) _ ENNReal.ofReal_ne_top] at he
  simpa only [pow_two,mul_assoc] using he

def angularProb (d : ℝ≥0) (r s : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioo (0 : ℝ) (Real.pi/2),
    insertionProb d r (s * Real.cos θ,s * Real.sin θ)

lemma measurable_angularProb (d : ℝ≥0) (r : ℝ) : Measurable (angularProb d r) := by
  have hm : Measurable (fun z : ℝ × ℝ =>
      insertionProb d r (z.1 * Real.cos z.2,z.1 * Real.sin z.2)) :=
    (measurable_insertionProb d r).comp (by fun_prop)
  exact hm.lintegral_prod_right' (ν := volume.restrict (Ioo 0 (Real.pi/2)))

/-- Scaled Mecke identity in ENNReal.  This is the identity part of H1 before
conversion to Bochner integrals and the normalization 2/pi. -/
theorem mecke_scaled (d : ℝ≥0) (hd : 0 < d) (r : ℝ) (hr : 0 < r) :
    ENNReal.ofReal (r^2) * (∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d) =
      (d : ℝ≥0∞)⁻¹ * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal t * angularProb d r (t/((d:ℝ)*r)) := by
  have hdR : (0 : ℝ) < d := hd
  have hscale := radial_rescale ((d:ℝ)*r) (mul_pos hdR hr)
    (angularProb d r) (measurable_angularProb d r)
  rw [mecke_polar]
  simp_rw [lintegral_const_mul' (ENNReal.ofReal _) _ ENNReal.ofReal_ne_top]
  change ENNReal.ofReal (r^2) * ((d : ℝ≥0∞) *
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * angularProb d r s)) = _
  rw [← hscale]
  have hdE : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  have hc : ENNReal.ofReal (r^2) * (d : ℝ≥0∞) =
      (d : ℝ≥0∞)⁻¹ * (ENNReal.ofReal ((d:ℝ)*r))^2 := by
    rw [ENNReal.ofReal_mul d.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_pow hr.le]
    calc
      _ = (d : ℝ≥0∞) * (ENNReal.ofReal r)^2 := by ac_rfl
      _ = ((d : ℝ≥0∞)⁻¹ * d) * ((d : ℝ≥0∞) * (ENNReal.ofReal r)^2) := by
        rw [ENNReal.inv_mul_cancel hdE ENNReal.coe_ne_top,one_mul]
      _ = _ := by simp only [pow_two]; ac_rfl
  rw [← mul_assoc, hc, mul_assoc]

end
end MO334845Polar

namespace MO334845Polar

open OMA.S_mo_334845 MO334845Measurable MO334845Void MeasureTheory Set Real
open scoped ENNReal NNReal BigOperators

noncomputable section

lemma angularProb_ne_top (d : ℝ≥0) (r s : ℝ) : angularProb d r s ≠ ∞ := by
  have hb : angularProb d r s ≤ volume (Ioo (0 : ℝ) (Real.pi/2)) := by
    calc
      _ ≤ ∫⁻ θ in Ioo (0 : ℝ) (Real.pi/2), (1 : ℝ≥0∞) :=
        lintegral_mono fun _ => prob_le_one
      _ = _ := by simp
  exact ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) hb

lemma angularProb_ofReal_integral (d : ℝ≥0) (r s : ℝ) :
    ENNReal.ofReal (∫ θ in Ioo (0 : ℝ) (Real.pi/2),
      insertionProbability (orchardLaw d) !₂[s*Real.cos θ,s*Real.sin θ] r) =
        angularProb d r s := by
  have hm : Measurable (fun θ : ℝ => insertionProb d r (s*Real.cos θ,s*Real.sin θ)) :=
    (measurable_insertionProb d r).comp (by fun_prop)
  change ENNReal.ofReal (∫ θ in Ioo (0 : ℝ) (Real.pi/2),
    (insertionProb d r (s*Real.cos θ,s*Real.sin θ)).toReal) = _
  rw [integral_toReal hm.aemeasurable
    (Filter.Eventually.of_forall fun _ => (prob_le_one.trans_lt ENNReal.one_lt_top))]
  exact ENNReal.ofReal_toReal (angularProb_ne_top d r s)

lemma angularAverage_nonneg (d : ℝ≥0) (r t : ℝ) (ht : 0 ≤ t) :
    0 ≤ angularAverage (orchardLaw d) (d : ℝ) r t := by
  unfold angularAverage
  exact mul_nonneg (mul_nonneg (by positivity) ht)
    (integral_nonneg fun _ => measureReal_nonneg)

lemma ofReal_angularAverage (d : ℝ≥0) (r t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (angularAverage (orchardLaw d) (d : ℝ) r t) =
      ENNReal.ofReal (2/Real.pi) * ENNReal.ofReal t *
        angularProb d r (t/((d : ℝ)*r)) := by
  unfold angularAverage
  rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) ht),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (2/Real.pi : ℝ)),
    angularProb_ofReal_integral]

/-- Exact real-integral form of the Mecke identity.  Integrability is the only
extra premise; it is supplied by the separately proved exponential majorant. -/
theorem mecke_real (d : ℝ≥0) (hd : 0 < d) (r : ℝ) (hr : 0 < r)
    (hF : IntegrableOn (angularAverage (orchardLaw d) (d : ℝ) r) (Ioi 0)) :
    ENNReal.ofReal (r^2) * (∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d) =
      ENNReal.ofReal ((Real.pi / (2*(d : ℝ))) *
        ∫ t in Ioi 0, angularAverage (orchardLaw d) (d : ℝ) r t) := by
  have hdR : (0 : ℝ) < d := hd
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      angularAverage (orchardLaw d) (d : ℝ) r :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => angularAverage_nonneg d r t ht.le
  have hc : ENNReal.ofReal (Real.pi/(2*(d : ℝ))) * ENNReal.ofReal (2/Real.pi) =
      (d : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi/(2*(d : ℝ)))]
    have he : Real.pi/(2*(d : ℝ))*(2/Real.pi) = (d : ℝ)⁻¹ := by
      field_simp [Real.pi_ne_zero, hdR.ne']
    rw [he, ENNReal.ofReal_inv_of_pos hdR, ENNReal.ofReal_coe_nnreal]
  rw [mecke_scaled d hd r hr, ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi/(2*(d : ℝ))),
    ofReal_integral_eq_lintegral_ofReal hF hnonneg]
  have he : (∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (angularAverage (orchardLaw d) (d : ℝ) r t)) =
      ENNReal.ofReal (2/Real.pi) * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal t * angularProb d r (t/((d : ℝ)*r)) := by
    calc
      _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (2/Real.pi) *
          (ENNReal.ofReal t * angularProb d r (t/((d : ℝ)*r))) := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro t ht
        change ENNReal.ofReal (angularAverage (orchardLaw d) (d : ℝ) r t) = _
        rw [ofReal_angularAverage d r t ht.le, mul_assoc]
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [he, ← mul_assoc, hc]

end
end MO334845Polar


/-! Private blocking geometry for MO334845, with exact Euclidean distances.
The elementary witness uses the same horizontal coordinate as the blocking center.
No trigonometric approximation or visibility probability is assumed. -/
namespace MO334845BlockingRectangle

open OMA.S_mo_334845 Set MeasureTheory
open scoped ENNReal NNReal

lemma norm_vertical (b : ℝ) : ‖(!₂[0,b] : Plane)‖ = |b| := by
  have hs := EuclideanSpace.real_norm_sq_eq (!₂[0,b] : Plane)
  simp [Fin.sum_univ_two] at hs
  nlinarith [norm_nonneg (!₂[0,b] : Plane), abs_nonneg b, sq_abs b]

/-- A blocker in the central rectangle intersects every segment to the unit disk. -/
theorem horizontal_blocking_parameter (s v w : ℝ) (hs : 12 ≤ s)
    (hv : s/6 ≤ v ∧ v ≤ s/3) (hw : |w| ≤ 1/3)
    (p : Plane) (hp : dist p (!₂[s,0] : Plane) ≤ 1) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ dist (τ • p) (!₂[v,w] : Plane) < 1 := by
  have hpx : |p 0 - s| ≤ 1 := by
    have h := (PiLp.norm_apply_le (p - (!₂[s,0] : Plane)) 0).trans
      (show ‖p - (!₂[s,0] : Plane)‖ ≤ 1 by simpa only [dist_eq_norm] using hp)
    simpa using h
  have hpy : |p 1| ≤ 1 := by
    have h := (PiLp.norm_apply_le (p - (!₂[s,0] : Plane)) 1).trans
      (show ‖p - (!₂[s,0] : Plane)‖ ≤ 1 by simpa only [dist_eq_norm] using hp)
    simpa using h
  have hp0 : 0 < p 0 := by linarith [(abs_le.mp hpx).1]
  have hv0 : 0 ≤ v := by linarith [hv.1]
  let τ : ℝ := v / p 0
  have hτ0 : 0 ≤ τ := div_nonneg hv0 hp0.le
  have hτhalf : τ ≤ 1/2 := by
    apply (div_le_iff₀ hp0).mpr
    linarith [hv.2, (abs_le.mp hpx).1]
  have hprod : |τ * p 1| ≤ τ := by
    rw [abs_mul, abs_of_nonneg hτ0]
    simpa using mul_le_mul_of_nonneg_left hpy hτ0
  have hb : |τ * p 1 - w| ≤ 5/6 := by
    have ht := abs_sub_le (τ * p 1) 0 w
    simp only [sub_zero, zero_sub, abs_neg] at ht
    linarith
  have he : τ • p - (!₂[v,w] : Plane) = (!₂[0,τ * p 1 - w] : Plane) := by
    ext i
    fin_cases i
    · simp [τ, div_mul_cancel₀ v hp0.ne']
    · simp
  refine ⟨τ,hτ0,by linarith,?_⟩
  rw [dist_eq_norm,he,norm_vertical]
  linarith

theorem horizontal_blocking_segment (s v w : ℝ) (hs : 12 ≤ s)
    (hv : s/6 ≤ v ∧ v ≤ s/3) (hw : |w| ≤ 1/3)
    (p : Plane) (hp : dist p (!₂[s,0] : Plane) ≤ 1) :
    ∃ q ∈ segment ℝ (0 : Plane) p, dist q (!₂[v,w] : Plane) < 1 := by
  obtain ⟨τ,hτ0,hτ1,hτ⟩ := horizontal_blocking_parameter s v w hs hv hw p hp
  refine ⟨τ • p,?_,hτ⟩
  rw [segment_eq_image]
  exact ⟨τ,⟨hτ0,hτ1⟩,by simp⟩

def rotate (c d : ℝ) (p : Plane) : Plane :=
  !₂[c*p 0-d*p 1, d*p 0+c*p 1]

noncomputable def rotation (c d : ℝ) (hunit : c^2+d^2=1) : Plane ≃ₗᵢ[ℝ] Plane where
  toLinearEquiv :=
    { toFun := rotate c d
      invFun := rotate c (-d)
      left_inv := by
        intro p
        ext i
        fin_cases i <;> simp [rotate]
        · linear_combination p 0 * hunit
        · linear_combination p 1 * hunit
      right_inv := by
        intro p
        ext i
        fin_cases i <;> simp [rotate]
        · linear_combination p 0 * hunit
        · linear_combination p 1 * hunit
      map_add' := by
        intro p q
        ext i
        fin_cases i <;> simp [rotate] <;> ring
      map_smul' := by
        intro a p
        ext i
        fin_cases i <;> simp [rotate] <;> ring }
  norm_map' := by
    intro p
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    calc
      (c*p 0-d*p 1)^2+(d*p 0+c*p 1)^2 = (c^2+d^2)*((p 0)^2+(p 1)^2) := by ring
      _ = _ := by rw [hunit,one_mul]

theorem rotated_blocking_segment (R : Plane ≃ₗᵢ[ℝ] Plane) (s v w : ℝ)
    (hs : 12 ≤ s) (hv : s/6 ≤ v ∧ v ≤ s/3) (hw : |w| ≤ 1/3)
    (p : Plane) (hp : dist p (R (!₂[s,0] : Plane)) ≤ 1) :
    ∃ q ∈ segment ℝ (0 : Plane) p, dist q (R (!₂[v,w] : Plane)) < 1 := by
  have hp' : dist (R.symm p) (!₂[s,0] : Plane) ≤ 1 := by
    calc
      dist (R.symm p) (!₂[s,0] : Plane) = dist p (R (!₂[s,0] : Plane)) := by
        simpa using R.symm.isometry.dist_eq p (R (!₂[s,0] : Plane))
      _ ≤ 1 := hp
  obtain ⟨τ,hτ0,hτ1,hτ⟩ := horizontal_blocking_parameter s v w hs hv hw (R.symm p) hp'
  refine ⟨τ • p,?_,?_⟩
  · rw [segment_eq_image]
    exact ⟨τ,⟨hτ0,hτ1⟩,by simp⟩
  · have h := R.isometry.dist_eq (τ • R.symm p) (!₂[v,w] : Plane)
    simpa only [map_smul,R.apply_symm_apply] using h.trans_lt hτ

end MO334845BlockingRectangle


namespace MO334845BlockingRectangle

open OMA.S_mo_334845 Set MeasureTheory
open scoped ENNReal NNReal

def baseRectangle (s : ℝ) (upper : Bool) : Set Plane :=
  (fun p : Plane => (p 0,p 1)) ⁻¹'
    (Icc (s/6) (s/3) ×ˢ if upper then Icc 0 (1/3) else Icc (-1/3) 0)

def rotatedRectangle (R : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ) (upper : Bool) : Set Plane :=
  R.symm ⁻¹' baseRectangle s upper

lemma measurableSet_baseRectangle (s : ℝ) (upper : Bool) : MeasurableSet (baseRectangle s upper) := by
  unfold baseRectangle
  split_ifs <;> exact (measurableSet_Icc.prod measurableSet_Icc).preimage (by fun_prop)

lemma measurableSet_rotatedRectangle (R : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ) (upper : Bool) :
    MeasurableSet (rotatedRectangle R s upper) :=
  (measurableSet_baseRectangle s upper).preimage R.symm.continuous.measurable

lemma planeToPair_measurePreserving : MeasurePreserving (fun p : Plane => (p 0,p 1)) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

lemma volume_baseRectangle (s : ℝ) (hs : 0 ≤ s) (upper : Bool) :
    volume (baseRectangle s upper) = ENNReal.ofReal (s/18) := by
  have hw : 0 ≤ s/3-s/6 := by linarith
  unfold baseRectangle
  split_ifs
  all_goals
    rw [planeToPair_measurePreserving.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
    change (volume : Measure ℝ).prod volume (_ ×ˢ _) = _
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul hw]
    congr 1
    ring

theorem volume_rotatedRectangle (R : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ) (hs : 0 ≤ s) (upper : Bool) :
    volume (rotatedRectangle R s upper) = ENNReal.ofReal (s/18) := by
  rw [rotatedRectangle, R.symm.measurePreserving.measure_preimage
    (measurableSet_baseRectangle s upper).nullMeasurableSet, volume_baseRectangle s hs]

lemma upper_rectangle_nonnegative (c d s : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hdc : d ≤ c) (hs : 12 ≤ s) {p : Plane} (hp : p ∈ baseRectangle s true) :
    0 ≤ rotate c d p 0 ∧ 0 ≤ rotate c d p 1 := by
  change (s/6 ≤ p 0 ∧ p 0 ≤ s/3) ∧ (0 ≤ p 1 ∧ p 1 ≤ 1/3) at hp
  have hv : 0 ≤ p 0 := by linarith [hp.1.1]
  have hm : 0 ≤ p 0-p 1 := by linarith [hp.1.1,hp.2.2]
  change 0 ≤ c*p 0-d*p 1 ∧ 0 ≤ d*p 0+c*p 1
  constructor
  · nlinarith [mul_nonneg hc hm, mul_nonneg (sub_nonneg.mpr hdc) hp.2.1]
  · exact add_nonneg (mul_nonneg hd hv) (mul_nonneg hc hp.2.1)

lemma lower_rectangle_nonnegative (c d s : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c ≤ d) (hs : 12 ≤ s) {p : Plane} (hp : p ∈ baseRectangle s false) :
    0 ≤ rotate c d p 0 ∧ 0 ≤ rotate c d p 1 := by
  change (s/6 ≤ p 0 ∧ p 0 ≤ s/3) ∧ (-1/3 ≤ p 1 ∧ p 1 ≤ 0) at hp
  have hv : 0 ≤ p 0 := by linarith [hp.1.1]
  have hm : 0 ≤ p 0+p 1 := by linarith [hp.1.1,hp.2.1]
  change 0 ≤ c*p 0-d*p 1 ∧ 0 ≤ d*p 0+c*p 1
  constructor
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hd hp.2.2).trans (mul_nonneg hc hv))
  · nlinarith [mul_nonneg hd hm, mul_nonneg (sub_nonneg.mpr hcd) (neg_nonneg.mpr hp.2.2)]

theorem rotatedRectangle_subset_quadrant (c d s : ℝ) (hunit : c^2+d^2=1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : 12 ≤ s) :
    rotatedRectangle (rotation c d hunit) s (decide (d ≤ c)) ⊆
      {p : Plane | 0 ≤ p 0 ∧ 0 ≤ p 1} := by
  intro z hz
  let R := rotation c d hunit
  by_cases hdc : d ≤ c
  · have hp : R.symm z ∈ baseRectangle s true := by simpa [rotatedRectangle,hdc,R] using hz
    have h := upper_rectangle_nonnegative c d s hc hd hdc hs hp
    change 0 ≤ (R (R.symm z)) 0 ∧ 0 ≤ (R (R.symm z)) 1 at h
    simpa using h
  · have hp : R.symm z ∈ baseRectangle s false := by simpa [rotatedRectangle,hdc,R] using hz
    have h := lower_rectangle_nonnegative c d s hc hd (le_of_not_ge hdc) hs hp
    change 0 ≤ (R (R.symm z)) 0 ∧ 0 ≤ (R (R.symm z)) 1 at h
    simpa using h

theorem every_point_blocks (R : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ) (hs : 12 ≤ s)
    (upper : Bool) {z : Plane} (hz : z ∈ rotatedRectangle R s upper)
    (p : Plane) (hp : dist p (R (!₂[s,0] : Plane)) ≤ 1) :
    ∃ q ∈ segment ℝ (0 : Plane) p, dist q z < 1 := by
  have hbase : R.symm z ∈ baseRectangle s upper := hz
  have hv : s/6 ≤ R.symm z 0 ∧ R.symm z 0 ≤ s/3 := hbase.1
  have hw : |R.symm z 1| ≤ 1/3 := by
    cases upper
    · have h : -1/3 ≤ R.symm z 1 ∧ R.symm z 1 ≤ 0 := hbase.2
      exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
    · have h : 0 ≤ R.symm z 1 ∧ R.symm z 1 ≤ 1/3 := hbase.2
      exact abs_le.mpr ⟨by linarith [h.1],h.2⟩
  have he : (!₂[R.symm z 0,R.symm z 1] : Plane) = R.symm z := by
    ext i
    fin_cases i <;> simp
  simpa only [he,R.apply_symm_apply] using
    rotated_blocking_segment R s (R.symm z 0) (R.symm z 1) hs hv hw p hp

/-- A measurable rectangle of area s/18 inside the quadrant blocks every
segment from the origin to any point of the closed unit target disk. -/
theorem exists_blocking_rectangle (c d s : ℝ) (hunit : c^2+d^2=1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : 12 ≤ s) :
    ∃ B : Set Plane, MeasurableSet B ∧
      B ⊆ {p : Plane | 0 ≤ p 0 ∧ 0 ≤ p 1} ∧
      volume B = ENNReal.ofReal (s/18) ∧
      ∀ z ∈ B, ∀ p : Plane, dist p (!₂[s*c,s*d] : Plane) ≤ 1 →
        ∃ q ∈ segment ℝ (0 : Plane) p, dist q z < 1 := by
  let R := rotation c d hunit
  refine ⟨rotatedRectangle R s (decide (d ≤ c)),
    measurableSet_rotatedRectangle R s _,
    rotatedRectangle_subset_quadrant c d s hunit hc hd hs,
    volume_rotatedRectangle R s (by linarith) _, ?_⟩
  intro z hz p hp
  have he : R (!₂[s,0] : Plane) = (!₂[s*c,s*d] : Plane) := by
    ext i
    fin_cases i <;> simp [R,rotation,rotate,mul_comm]
  exact every_point_blocks R s hs _ hz p (he ▸ hp)

lemma rotatedRectangle_coordinate_bound (R : Plane ≃ₗᵢ[ℝ] Plane) (s : ℝ)
    (hs : 12 ≤ s) (upper : Bool) {z : Plane} (hz : z ∈ rotatedRectangle R s upper)
    (i : Fin 2) : |z i| ≤ s/3+1/3 := by
  have hb : R.symm z ∈ baseRectangle s upper := hz
  have hv : s/6 ≤ R.symm z 0 ∧ R.symm z 0 ≤ s/3 := hb.1
  have hv0 : 0 ≤ R.symm z 0 := by linarith [hv.1]
  have hw : |R.symm z 1| ≤ 1/3 := by
    cases upper
    · have h : -1/3 ≤ R.symm z 1 ∧ R.symm z 1 ≤ 0 := hb.2
      exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
    · have h : 0 ≤ R.symm z 1 ∧ R.symm z 1 ≤ 1/3 := hb.2
      exact abs_le.mpr ⟨by linarith [h.1],h.2⟩
  have hsq := EuclideanSpace.real_norm_sq_eq (R.symm z)
  simp only [Fin.sum_univ_two] at hsq
  have hn : ‖R.symm z‖ ≤ R.symm z 0 + |R.symm z 1| := by
    nlinarith [norm_nonneg (R.symm z), abs_nonneg (R.symm z 1),
      sq_abs (R.symm z 1), mul_nonneg hv0 (abs_nonneg (R.symm z 1))]
  have hzNorm : ‖z‖ ≤ s/3+1/3 := by
    rw [← R.symm.norm_map z]
    linarith [hv.2]
  have hcoord : |z i| ≤ ‖z‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  exact hcoord.trans hzNorm

/-- The same witness with an explicit finite quadrant box, ready for the void law. -/
theorem exists_blocking_rectangle_bounded (c d s : ℝ) (hunit : c^2+d^2=1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : 12 ≤ s) :
    ∃ (M : ℕ) (B : Set Plane), MeasurableSet B ∧
      (∀ z ∈ B, (0 ≤ z 0 ∧ z 0 ≤ M) ∧ (0 ≤ z 1 ∧ z 1 ≤ M)) ∧
      volume B = ENNReal.ofReal (s/18) ∧
      ∀ z ∈ B, ∀ p : Plane, dist p (!₂[s*c,s*d] : Plane) ≤ 1 →
        ∃ q ∈ segment ℝ (0 : Plane) p, dist q z < 1 := by
  let R := rotation c d hunit
  let B := rotatedRectangle R s (decide (d ≤ c))
  let M : ℕ := ⌈s/3+1/3⌉₊
  refine ⟨M,B,measurableSet_rotatedRectangle R s _,?_,
    volume_rotatedRectangle R s (by linarith) _,?_⟩
  · intro z hz
    have hq := rotatedRectangle_subset_quadrant c d s hunit hc hd hs hz
    have h0 := rotatedRectangle_coordinate_bound R s hs _ hz 0
    have h1 := rotatedRectangle_coordinate_bound R s hs _ hz 1
    have hM : s/3+1/3 ≤ (M : ℝ) := Nat.le_ceil _
    exact ⟨⟨hq.1,(le_abs_self _).trans (h0.trans hM)⟩,
      ⟨hq.2,(le_abs_self _).trans (h1.trans hM)⟩⟩
  · intro z hz p hp
    have he : R (!₂[s,0] : Plane) = (!₂[s*c,s*d] : Plane) := by
      ext i
      fin_cases i <;> simp [R,rotation,rotate,mul_comm]
    exact every_point_blocks R s hs _ hz p (he ▸ hp)

end MO334845BlockingRectangle

namespace MO334845BlockingRectangle

open OMA.S_mo_334845 MO334845Measurable MO334845Void MeasureTheory Set
open scoped ENNReal NNReal Pointwise

/-- Positive dilations preserve the blocking geometry and multiply its area by r². -/
theorem exists_blocking_rectangle_radius (c d s r : ℝ) (hunit : c^2+d^2=1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 < r) (hs : 12*r ≤ s) :
    ∃ (M : ℕ) (B : Set Plane), MeasurableSet B ∧
      (∀ z ∈ B, (0 ≤ z 0 ∧ z 0 ≤ M) ∧ (0 ≤ z 1 ∧ z 1 ≤ M)) ∧
      volume B = ENNReal.ofReal (r*s/18) ∧
      ∀ z ∈ B, ∀ p : Plane, dist p (!₂[s*c,s*d] : Plane) ≤ r →
        ∃ q ∈ segment ℝ (0 : Plane) p, dist q z < r := by
  have hs' : 12 ≤ s/r := (le_div_iff₀ hr).mpr hs
  obtain ⟨M,B,hB,hbox,harea,hblocks⟩ :=
    exists_blocking_rectangle_bounded c d (s/r) hunit hc hd hs'
  let M' : ℕ := ⌈r*(M:ℝ)⌉₊
  refine ⟨M',r • B,hB.const_smul_of_ne_zero hr.ne',?_,?_,?_⟩
  · rintro z ⟨w,hw,rfl⟩
    have hh := hbox w hw
    have hM : r*(M:ℝ) ≤ (M':ℝ) := Nat.le_ceil _
    exact ⟨⟨mul_nonneg hr.le hh.1.1,(mul_le_mul_of_nonneg_left hh.1.2 hr.le).trans hM⟩,
      ⟨mul_nonneg hr.le hh.2.1,(mul_le_mul_of_nonneg_left hh.2.2 hr.le).trans hM⟩⟩
  · rw [Measure.addHaar_smul_of_nonneg volume hr.le, harea]
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    rw [← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    field_simp [hr.ne']
  · rintro z ⟨w,hw,rfl⟩ p hp
    have htarget : r⁻¹ • (!₂[s*c,s*d] : Plane) = (!₂[(s/r)*c,(s/r)*d] : Plane) := by
      ext i
      fin_cases i <;> simp [div_eq_mul_inv] <;> ring
    have hp' : dist (r⁻¹ • p) (!₂[(s/r)*c,(s/r)*d] : Plane) ≤ 1 := by
      rw [← htarget,dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
      calc
        r⁻¹ * dist p (!₂[s*c,s*d] : Plane) ≤ r⁻¹*r :=
          mul_le_mul_of_nonneg_left hp (inv_pos.mpr hr).le
        _ = 1 := inv_mul_cancel₀ hr.ne'
    obtain ⟨q,hq,hclose⟩ := hblocks w hw (r⁻¹ • p) hp'
    refine ⟨r • q,?_,?_⟩
    · rw [segment_eq_image] at hq ⊢
      obtain ⟨τ,hτ,rfl⟩ := hq
      refine ⟨τ,hτ,?_⟩
      simp only [smul_zero,zero_add,smul_smul]
      congr 1
      field_simp [hr.ne']
    · rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos hr]
      simpa using mul_lt_mul_of_pos_left hclose hr

theorem insertion_probability_radius_le_exp (intensity : ℝ≥0) (c d s r : ℝ)
    (hunit : c^2+d^2=1) (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 < r)
    (hs : 12*r ≤ s) :
    orchardLaw intensity {ω | InsertionVisible ω (!₂[s*c,s*d] : Plane) r} ≤
      ENNReal.ofReal (Real.exp (-(intensity : ℝ)*r*s/18)) := by
  obtain ⟨M,B,hB,hbox,harea,hblocks⟩ :=
    exists_blocking_rectangle_radius c d s r hunit hc hd hr hs
  have hsub : {ω | InsertionVisible ω (!₂[s*c,s*d] : Plane) r} ⊆
      {ω | OrchardAvoids B ω} := by
    intro ω hω i hi hz
    obtain ⟨p,hp,_,hclear⟩ := hω
    obtain ⟨q,hq,hclose⟩ := hblocks (OMA.S_mo_334845.center ω i) hz p hp.le
    exact hclose.not_ge (hclear i hi q hq)
  have hareaReal : (volume : Measure Plane).real B = r*s/18 := by
    have hh := congrArg ENNReal.toReal harea
    have hs0 : 0 ≤ s := by linarith
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ r*s/18)] using hh
  calc
    _ ≤ orchardLaw intensity {ω | OrchardAvoids B ω} := measure_mono hsub
    _ = _ := by
      rw [orchard_void_probability_area intensity B hB M hbox,hareaReal]
      congr 2
      ring

theorem insertion_probability_radius_real_le_exp (intensity : ℝ≥0) (c d s r : ℝ)
    (hunit : c^2+d^2=1) (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 < r)
    (hs : 12*r ≤ s) :
    (orchardLaw intensity).real {ω | InsertionVisible ω (!₂[s*c,s*d] : Plane) r} ≤
      Real.exp (-(intensity : ℝ)*r*s/18) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (insertion_probability_radius_le_exp intensity c d s r hunit hc hd hr hs)
  simpa only [measureReal_def, ENNReal.toReal_ofReal (Real.exp_pos _).le] using h

end MO334845BlockingRectangle

namespace MO334845Domination

open OMA.S_mo_334845 MO334845Measurable MO334845BlockingRectangle
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

lemma insertion_probability_scaled_bound (intensity : ℝ≥0) (hd : 0 < intensity)
    (r t θ : ℝ) (hr : 0 < r) (ht : 0 < t)
    (hsmall : (intensity:ℝ)*r^2 ≤ 1) (hθ : θ ∈ Ioo 0 (Real.pi/2)) :
    insertionProbability (orchardLaw intensity)
      (!₂[(t/((intensity:ℝ)*r))*Real.cos θ,
        (t/((intensity:ℝ)*r))*Real.sin θ] : Plane) r ≤
      3*Real.exp (-(1/18:ℝ)*t) := by
  have hd' : (0:ℝ) < intensity := by exact_mod_cast hd
  have hunit : Real.cos θ^2+Real.sin θ^2=1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos,hθ.1],hθ.2.le⟩
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc
    ⟨hθ.1.le,by linarith [Real.pi_pos,hθ.2]⟩
  by_cases hfar : 12*r ≤ t/((intensity:ℝ)*r)
  · have hb := insertion_probability_radius_real_le_exp intensity
      (Real.cos θ) (Real.sin θ) (t/((intensity:ℝ)*r)) r hunit hc hs hr hfar
    have he : -(intensity:ℝ)*r*(t/((intensity:ℝ)*r))/18 = -(1/18:ℝ)*t := by
      field_simp [hd'.ne',hr.ne']
    rw [he] at hb
    exact hb.trans (by nlinarith [Real.exp_pos (-(1/18:ℝ)*t)])
  · have ht12 : t < 12 := by
      have hh := (div_lt_iff₀ (mul_pos hd' hr)).mp (lt_of_not_ge hfar)
      nlinarith
    have he := Real.add_one_le_exp (-(1/18:ℝ)*t)
    have hp : insertionProbability (orchardLaw intensity)
        (!₂[(t/((intensity:ℝ)*r))*Real.cos θ,
          (t/((intensity:ℝ)*r))*Real.sin θ] : Plane) r ≤ 1 :=
      measureReal_le_one
    linarith

lemma angularAverage_nonneg (intensity : ℝ≥0) (r t : ℝ) (ht : 0 ≤ t) :
    0 ≤ angularAverage (orchardLaw intensity) intensity r t := by
  unfold angularAverage
  apply mul_nonneg (mul_nonneg (by positivity) ht)
  exact integral_nonneg fun _ => measureReal_nonneg

lemma angular_probability_integrable (intensity : ℝ≥0) (r t : ℝ) :
    IntegrableOn (fun θ : ℝ => insertionProbability (orchardLaw intensity)
      (!₂[(t/((intensity:ℝ)*r))*Real.cos θ,
        (t/((intensity:ℝ)*r))*Real.sin θ] : Plane) r) (Ioo 0 (Real.pi/2)) := by
  have hm : Measurable (fun θ : ℝ =>
      ((!₂[(t/((intensity:ℝ)*r))*Real.cos θ,
        (t/((intensity:ℝ)*r))*Real.sin θ] : Plane), r)) := by fun_prop
  apply (integrableOn_const (C := (1:ℝ)) (by simp [Real.volume_Ioo])).mono'
    ((measurable_insertionProbability (orchardLaw intensity)).comp hm).aestronglyMeasurable
  exact ae_of_all _ fun θ => by
    simp only [Function.comp_apply]
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ insertionProbability _ _ _ from measureReal_nonneg)]
    exact measureReal_le_one

theorem angularAverage_domination (intensity : ℝ≥0) (hd : 0 < intensity)
    (r : ℝ) (hr : 0 < r) (hsmall : (intensity:ℝ)*r^2 ≤ 1)
    (t : ℝ) (ht : 0 < t) :
    ‖angularAverage (orchardLaw intensity) intensity r t‖ ≤
      3*(t*Real.exp (-(1/18:ℝ)*t)) := by
  rw [Real.norm_eq_abs,abs_of_nonneg (angularAverage_nonneg intensity r t ht.le)]
  have hb := setIntegral_mono_on (angular_probability_integrable intensity r t)
    (integrableOn_const (C := 3*Real.exp (-(1/18:ℝ)*t))
      (by simp [Real.volume_Ioo])) measurableSet_Ioo
    (fun θ hθ => insertion_probability_scaled_bound intensity hd r t θ hr ht hsmall hθ)
  have hi : (∫ θ : ℝ in Ioo 0 (Real.pi/2),
      (3*Real.exp (-(1/18:ℝ)*t))) =
      (Real.pi/2)*(3*Real.exp (-(1/18:ℝ)*t)) := by
    rw [setIntegral_const,Real.volume_real_Ioo_of_le (by positivity)]
    simp
  rw [hi] at hb
  unfold angularAverage
  calc
    _ ≤ ((2/Real.pi)*t)*((Real.pi/2)*(3*Real.exp (-(1/18:ℝ)*t))) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
      field_simp

theorem eventually_angularAverage_domination (intensity : ℝ≥0) (hd : 0 < intensity) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      AEStronglyMeasurable (angularAverage (orchardLaw intensity) intensity r)
        (volume.restrict (Ioi 0)) ∧
      ∀ t : ℝ, 0 < t → ‖angularAverage (orchardLaw intensity) intensity r t‖ ≤
        3*(t*Real.exp (-(1/18:ℝ)*t)) := by
  have hlim : Tendsto (fun r : ℝ => (intensity:ℝ)*r^2) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ => (intensity:ℝ)*r^2) := by fun_prop
    simpa using (hcont.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, (intensity:ℝ)*r^2 < 1 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [self_mem_nhdsWithin,hsmall] with r hr hs
  exact ⟨aestronglyMeasurable_orchard_angularAverage intensity r,
    angularAverage_domination intensity hd r hr hs.le⟩

theorem integrable_majorant :
    IntegrableOn (fun t : ℝ => 3*(t*Real.exp (-(1/18:ℝ)*t))) (Ioi 0) := by
  have hh := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1:ℝ)) (p := 1)
    (by norm_num) (by norm_num) (by norm_num : 0 < (1/18:ℝ))
  simpa only [IntegrableOn,Real.rpow_one,Pi.mul_apply,Pi.ofNat_apply] using hh.const_mul (3:ℝ)

theorem eventually_angularAverage_integrable_domination (intensity : ℝ≥0)
    (hd : 0 < intensity) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      IntegrableOn (angularAverage (orchardLaw intensity) intensity r) (Ioi 0) ∧
      AEStronglyMeasurable (angularAverage (orchardLaw intensity) intensity r)
        (volume.restrict (Ioi 0)) ∧
      ∀ᵐ t ∂volume.restrict (Ioi 0),
        ‖angularAverage (orchardLaw intensity) intensity r t‖ ≤
          3*(t*Real.exp (-(1/18:ℝ)*t)) := by
  filter_upwards [eventually_angularAverage_domination intensity hd] with r hr
  have hb := (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun t ht => hr.2 t ht
  exact ⟨integrable_majorant.mono' hr.1 hb,hr.1,hb⟩

end MO334845Domination

open OMA.S_mo_334845 MO334845Measurable MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

theorem OMA.solution : OMA.R_mo_334845_R1.H1 := by
  intro d hd
  change ∀ᶠ r : ℝ in 𝓝[>] 0,
    (ENNReal.ofReal (r^2) * (∫⁻ ω, (visibleCount ω r : ℝ≥0∞) ∂orchardLaw d) =
      ENNReal.ofReal ((Real.pi / (2*(d : ℝ))) *
        ∫ t in Ioi 0, angularAverage (orchardLaw d) (d : ℝ) r t)) ∧
    AEStronglyMeasurable (angularAverage (orchardLaw d) (d : ℝ) r)
      (volume.restrict (Ioi 0)) ∧
    ∀ᵐ t ∂volume.restrict (Ioi 0),
      ‖angularAverage (orchardLaw d) (d : ℝ) r t‖ ≤
        3*(t*Real.exp (-(1/18:ℝ)*t))
  filter_upwards [self_mem_nhdsWithin,
    MO334845Domination.eventually_angularAverage_integrable_domination d hd] with r hr hdom
  exact ⟨MO334845Polar.mecke_real d hd r hr hdom.1,hdom.2⟩
