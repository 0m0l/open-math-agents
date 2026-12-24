import OMAStatements.S_mo_358140

noncomputable section

open Filter Set MeasureTheory
open scoped BigOperators Topology

namespace OMA.S_mo_358140

variable {G B C : Type*} [Group G] [DecidableEq G]
  [Fintype B] [Fintype C] [TopologicalSpace B] [TopologicalSpace C]

private theorem cylinder_bdd {T : Type*} (p : T → Prop) (u : T → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hu : ∀ t, u t ≤ M) :
    BddAbove (insert 0 (u '' {t | p t})) := by
  refine ⟨M, ?_⟩
  intro r hr
  rcases Set.mem_insert_iff.mp hr with rfl | ⟨t, _, rfl⟩
  · exact hM
  · exact hu t

private theorem cylinder_nonneg {T : Type*} (p : T → Prop) (u : T → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hu : ∀ t, u t ≤ M) :
    0 ≤ cylinderWeight p u :=
  le_csSup (cylinder_bdd p u hM hu) (by simp)

private theorem le_cylinder {T : Type*} {p : T → Prop} {u : T → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hu : ∀ t, u t ≤ M) {t : T} (ht : p t) :
    u t ≤ cylinderWeight p u :=
  le_csSup (cylinder_bdd p u hM hu) (Set.mem_insert_of_mem _ ⟨t, ht, rfl⟩)

private theorem cylinder_le {T : Type*} {p : T → Prop} {u : T → ℝ}
    {a : ℝ} (ha : 0 ≤ a) (hu : ∀ t, p t → u t ≤ a) :
    cylinderWeight p u ≤ a := by
  apply csSup_le ⟨0, by simp⟩
  intro r hr
  rcases Set.mem_insert_iff.mp hr with rfl | ⟨t, ht, rfl⟩
  · exact ha
  · exact hu t ht

private theorem potential_bdd [DiscreteTopology B] (Y : Subshift G B)
    (f : Y.Point → ℝ) (hf : Continuous f) : ∃ M : ℝ, ∀ y, f y ≤ M := by
  letI : CompactSpace Y.Point := isCompact_iff_compactSpace.mp Y.closed.isCompact
  obtain ⟨M, hM⟩ := (isCompact_range hf).bddAbove
  exact ⟨M, fun y => hM (mem_range_self y)⟩

private theorem orbit_le (Y : Subshift G B) (F : Finset G) {f : Y.Point → ℝ}
    {M : ℝ} (hM : ∀ y, f y ≤ M) (y : Y.Point) :
    orbitWeight Y F f y ≤ Real.exp ((F.card : ℝ) * M) := by
  unfold orbitWeight
  apply Real.exp_le_exp.mpr
  have h : ∑ g ∈ F, f (Y.shift g y) ≤ ∑ _g ∈ F, M :=
    Finset.sum_le_sum fun g _ => hM (Y.shift g y)
  simpa only [Finset.sum_const, nsmul_eq_mul] using h

private theorem mem_lifts (X : Subshift G (B × C)) (W : Finset G)
    (b : Word B W) (c : Word C W) :
    c ∈ lifts X W b ↔
      ∃ x : X.Point, word W (first x.1) = b ∧ word W (second x.1) = c := by
  classical
  simp [lifts]

private theorem mem_auxiliaryWords (Z : Set (G → C)) (W : Finset G) (c : Word C W) :
    c ∈ auxiliaryWords Z W ↔ ∃ z ∈ Z, word W z = c := by
  classical
  simp [auxiliaryWords]

private theorem partition_comparison (X : Subshift G (B × C)) (Y : Subshift G B)
    (hπ : ∀ x : X.Point, first x.1 ∈ Y.carrier)
    (hsurj : Function.Surjective (factor X Y hπ))
    (F W : Finset G) (f : Y.Point → ℝ) {M R : ℝ} (hM : ∀ y, f y ≤ M)
    (hcount : ∀ b : Word B W, ((lifts X W b).card : ℝ) ≤ R) :
    yPartition Y f F W ≤ xPartition X Y hπ f F W ∧
      xPartition X Y hπ f F W ≤ R * yPartition Y f F W := by
  have hExp : 0 ≤ Real.exp ((F.card : ℝ) * M) := (Real.exp_pos _).le
  have hy (b : Word B W) : 0 ≤ yCylinder Y F W f b :=
    cylinder_nonneg _ _ hExp (orbit_le Y F hM)
  have hx (b : Word B W) (c : Word C W) : 0 ≤ xCylinder X Y hπ F W f b c :=
    cylinder_nonneg _ _ hExp (fun x => orbit_le Y F hM (factor X Y hπ x))
  have hxy (b : Word B W) (c : Word C W) :
      xCylinder X Y hπ F W f b c ≤ yCylinder Y F W f b := by
    unfold xCylinder
    apply cylinder_le (hy b)
    intro x hxw
    exact le_cylinder hExp (orbit_le Y F hM) (t := factor X Y hπ x) hxw.1
  constructor
  · unfold yPartition xPartition
    apply Finset.sum_le_sum
    intro b _
    unfold yCylinder
    apply cylinder_le (Finset.sum_nonneg fun c _ => hx b c)
    intro y hyw
    obtain ⟨x, rfl⟩ := hsurj y
    let c := word W (second x.1)
    have hc : c ∈ lifts X W b := (mem_lifts X W b c).mpr ⟨x, hyw, rfl⟩
    calc
      orbitWeight Y F f (factor X Y hπ x) ≤ xCylinder X Y hπ F W f b c :=
        le_cylinder hExp (fun z => orbit_le Y F hM (factor X Y hπ z))
          (t := x) ⟨hyw, rfl⟩
      _ ≤ ∑ c' ∈ lifts X W b, xCylinder X Y hπ F W f b c' :=
        Finset.single_le_sum (fun c' _ => hx b c') hc
  · unfold xPartition yPartition
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    calc
      ∑ c ∈ lifts X W b, xCylinder X Y hπ F W f b c
          ≤ ∑ _c ∈ lifts X W b, yCylinder Y F W f b :=
        Finset.sum_le_sum fun c _ => hxy b c
      _ = ((lifts X W b).card : ℝ) * yCylinder Y F W f b := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ R * yCylinder Y F W f b := mul_le_mul_of_nonneg_right (hcount b) (hy b)

private theorem pressure_criterion : PressureCriterion G B C := by
  intro _ _ X Y hπ hsurj F
  constructor
  · intro hLift f hf
    obtain ⟨M, hM⟩ := potential_bdd Y f hf
    unfold upperPressure
    apply congrArg (fun S : Set ℝ => sInf ((fun r : ℝ => (r : EReal)) '' S))
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hX D ε hε
      filter_upwards [hX D ε hε, hLift D ε hε] with n hn hcount
      exact (partition_comparison X Y hπ hsurj (F n) (window (F n) D) f hM hcount).1.trans hn
    · intro hY D ε hε
      have hhalf : 0 < ε / 2 := by positivity
      filter_upwards [hY D (ε / 2) hhalf, hLift D (ε / 2) hhalf] with n hn hcount
      calc
        xPartition X Y hπ f (F n) (window (F n) D)
            ≤ Real.exp (ε / 2 * (F n).card) * yPartition Y f (F n) (window (F n) D) :=
          (partition_comparison X Y hπ hsurj (F n) (window (F n) D) f hM hcount).2
        _ ≤ Real.exp (ε / 2 * (F n).card) * Real.exp ((r + ε / 2) * (F n).card) :=
          mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
        _ = Real.exp ((r + ε) * (F n).card) := by
          rw [← Real.exp_add]
          congr 1
          ring
  · intro Z hZ hAux D ε hε
    filter_upwards [hAux D ε hε] with n hn
    intro b
    have hsub : lifts X (window (F n) D) b ⊆ auxiliaryWords Z (window (F n) D) := by
      intro c hc
      obtain ⟨x, _, hx⟩ := (mem_lifts X _ b c).mp hc
      exact (mem_auxiliaryWords Z _ c).mpr ⟨second x.1, hZ x, hx⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hn

private theorem mem_intInterval {a b : ℤ} {x : IntGroup} :
    x ∈ intInterval a b ↔ a ≤ x.toAdd ∧ x.toAdd < b := by
  unfold intInterval
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact Finset.mem_Ico.mp hj
  · intro hx
    exact ⟨x.toAdd, Finset.mem_Ico.mpr hx, rfl⟩

private theorem intInterval_card (a b : ℤ) : (intInterval a b).card = (b - a).toNat := by
  simp [intInterval, Int.card_Ico]

private theorem integerWindows_card (n : ℕ) : (integerWindows n).card = n + 1 := by
  rw [integerWindows, intInterval_card]
  omega

private theorem mem_shifted_window (n : ℕ) (g x : IntGroup) :
    x ∈ (integerWindows n).image (fun y => y * g) ↔
      g.toAdd ≤ x.toAdd ∧ x.toAdd < (n : ℤ) + 1 + g.toAdd := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hy' := mem_intInterval.mp hy
    change g.toAdd ≤ y.toAdd + g.toAdd ∧ y.toAdd + g.toAdd < (n : ℤ) + 1 + g.toAdd
    omega
  · intro hx
    refine Finset.mem_image.mpr ⟨x * g⁻¹, mem_intInterval.mpr ?_, by simp⟩
    change 0 ≤ x.toAdd + -g.toAdd ∧ x.toAdd + -g.toAdd < (n : ℤ) + 1
    omega

private def integerBoundary (n : ℕ) (g : IntGroup) : Finset IntGroup :=
  let shifted := (integerWindows n).image (fun x => x * g)
  (integerWindows n \ shifted) ∪ (shifted \ integerWindows n)

private theorem integerBoundary_card (n : ℕ) (g : IntGroup) :
    (integerBoundary n g).card ≤ 2 * (2 * |g.toAdd|).toNat := by
  let k : ℤ := |g.toAdd|
  have hlo : -k ≤ g.toAdd := neg_abs_le _
  have hhi : g.toAdd ≤ k := le_abs_self _
  -- Only points within distance k of an endpoint can change membership.
  have hsub : integerBoundary n g ⊆
      intInterval (-k) k ∪ intInterval ((n : ℤ) + 1 - k) ((n : ℤ) + 1 + k) := by
    intro i hi
    simp only [integerBoundary, Finset.mem_union, Finset.mem_sdiff, mem_shifted_window] at hi
    simp only [Finset.mem_union, integerWindows, mem_intInterval] at hi ⊢
    omega
  apply (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  change _ ≤ 2 * (2 * k).toNat
  simp only [intInterval_card]
  omega

private theorem integerWindows_folner : RightFolner integerWindows := by
  constructor
  · intro n
    refine ⟨Multiplicative.ofAdd 0, mem_intInterval.mpr ?_⟩
    change 0 ≤ (0 : ℤ) ∧ (0 : ℤ) < (n : ℤ) + 1
    omega
  · intro g
    change Tendsto (fun n => ((integerBoundary n g).card : ℝ) /
      (integerWindows n).card) atTop (𝓝 0)
    let K : ℕ := 2 * (2 * |g.toAdd|).toNat
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((K : ℝ) / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hpos : 0 < ((integerWindows n).card : ℝ) := by rw [integerWindows_card]; positivity
    have hcast : (N : ℝ) ≤ ((integerWindows n).card : ℝ) := by
      rw [integerWindows_card]
      exact_mod_cast (show N ≤ n + 1 by omega)
    have hcard : ((integerBoundary n g).card : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast integerBoundary_card n g
    apply (div_lt_iff₀ hpos).2
    exact hcard.trans_lt (lt_of_lt_of_le ((div_lt_iff₀ hε).mp hN) (by
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_right hcast hε.le))

private theorem marker_mem_iff {H : Type*} {z : H → Bool} :
    z ∈ markerSet H ↔ ∀ i j, i ≠ j → z i = false ∨ z j = false := by
  simp only [markerSet, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq]

private theorem marker_word_count (W : Finset IntGroup) :
    (auxiliaryWords (markerSet IntGroup) W).card ≤ W.card + 1 := by
  classical
  let encode : Option W → Word Bool W := fun p j => decide (some j = p)
  have hsub : auxiliaryWords (markerSet IntGroup) W ⊆ Finset.univ.image encode := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := (mem_auxiliaryWords _ _ w).mp hw
    by_cases hmark : ∃ i : W, z i = true
    · obtain ⟨i, hi⟩ := hmark
      refine Finset.mem_image.mpr ⟨some i, Finset.mem_univ _, ?_⟩
      funext j
      by_cases he : j = i
      · subst j
        simp [encode, word, hi]
      · have hji : (j : IntGroup) ≠ (i : IntGroup) := fun h => he (Subtype.ext h)
        have hj := ((marker_mem_iff.mp hz) j i hji).resolve_right (by simp [hi])
        simp [encode, word, he, hj]
    · refine Finset.mem_image.mpr ⟨none, Finset.mem_univ _, ?_⟩
      funext j
      cases hj : z (j : IntGroup)
      · simp [encode, word, hj]
      · exact (hmark ⟨j, hj⟩).elim
  calc
    _ ≤ (Finset.univ.image encode).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Option W)).card := Finset.card_image_le
    _ = W.card + 1 := by simp

private theorem window_card_le (F D : Finset G) :
    (window F D).card ≤ F.card * (D.card + 1) := by
  classical
  calc
    (window F D).card ≤ ∑ g ∈ F, ((insert 1 D).image fun h => g * h).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ F, (D.card + 1) :=
      Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (Finset.card_insert_le _ _)
    _ = _ := by simp

private theorem marker_subexponential :
    SubexponentialAuxiliary (markerSet IntGroup) integerWindows := by
  intro D ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * ((D.card : ℝ) + 2) / ε ^ 2)
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  let m : ℝ := (integerWindows n).card
  have hm : 1 ≤ m := by
    dsimp [m]
    rw [integerWindows_card]
    exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hNm : (N : ℝ) ≤ m := by
    dsimp [m]
    rw [integerWindows_card]
    exact_mod_cast (show N ≤ n + 1 by omega)
  have hlin : (D.card : ℝ) + 2 ≤ (ε / 2) ^ 2 * m := by
    have hscale := (div_le_iff₀ (sq_pos_of_pos hε)).mp (hN.trans hNm)
    nlinarith only [hscale]
  have hpoly : m * ((D.card : ℝ) + 1) + 1 ≤ (ε * m / 2) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hlin (zero_le_one.trans hm), hm]
  calc
    ((auxiliaryWords (markerSet IntGroup) (window (integerWindows n) D)).card : ℝ)
        ≤ ((window (integerWindows n) D).card : ℝ) + 1 := by
      exact_mod_cast marker_word_count (window (integerWindows n) D)
    _ ≤ m * ((D.card : ℝ) + 1) + 1 := by
      have hw : ((window (integerWindows n) D).card : ℝ) ≤ m * ((D.card : ℝ) + 1) := by
        dsimp [m]
        exact_mod_cast window_card_le (integerWindows n) D
      linarith only [hw]
    _ ≤ (ε * m / 2) ^ 2 := hpoly
    _ ≤ (Real.exp (ε * m / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (ε * m / 2)]) _
    _ = Real.exp (ε * m) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring

private theorem projectMarker_continuous : Continuous projectMarker := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_pi fun i => continuous_fst.comp ((continuous_apply i).comp continuous_subtype_val)

private theorem projectMarker_surjective : Function.Surjective projectMarker := by
  intro y
  refine ⟨⟨fun i => (y.1 i, false), ?_⟩, Subtype.ext rfl⟩
  change (fun _ : IntGroup => false) ∈ markerSet IntGroup
  simp [marker_mem_iff]

private def markAt (i j : IntGroup) : Bool := decide (j = i)

private theorem markAt_mem (i : IntGroup) : markAt i ∈ markerSet IntGroup := by
  apply marker_mem_iff.mpr
  intro j k hjk
  by_cases hj : j = i
  · exact Or.inr (by simp [markAt, show k ≠ i from fun hk => hjk (hj.trans hk.symm)])
  · exact Or.inl (by simp [markAt, hj])

private theorem infinite_fiber (y : binaryShift.Point) : Set.Infinite (projectMarker ⁻¹' {y}) := by
  letI : Infinite IntGroup :=
    Infinite.of_injective (Multiplicative.ofAdd : ℤ → IntGroup)
      (fun _ _ h => congrArg Multiplicative.toAdd h)
  let liftAt : IntGroup → markerProduct.Point :=
    fun i => ⟨fun j => (y.1 j, markAt i j), markAt_mem i⟩
  have hinj : Function.Injective liftAt := by
    intro i j h
    have hcoord := congrArg (fun x : markerProduct.Point => (x.1 i).2) h
    simpa [liftAt, markAt, eq_comm] using hcoord
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨i, rfl⟩
  exact Set.mem_singleton_iff.mpr (Subtype.ext rfl)

private def constantPoint (b : Bool) : binaryShift.Point :=
  ⟨fun _ => b, Set.mem_univ _⟩

private theorem invariant_dirac (b : Bool) (g : IntGroup) :
    MeasurePreserving (binaryShift.shift g) (Measure.dirac (constantPoint b))
      (Measure.dirac (constantPoint b)) := by
  have hc : Continuous (binaryShift.shift g) := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun i => (continuous_apply (g * i)).comp continuous_subtype_val
  refine ⟨hc.measurable, ?_⟩
  exact Measure.map_dirac' hc.measurable _

private theorem marker_example : MarkerExample := by
  have h := pressure_criterion (G := IntGroup) (B := Bool) (C := Bool) markerProduct
    binaryShift (fun _ => Set.mem_univ _) projectMarker_surjective integerWindows
  have hLift : SubexponentialLifts markerProduct integerWindows :=
    h.2 (markerSet IntGroup) (fun x => x.2) marker_subexponential
  refine ⟨integerWindows_folner, marker_word_count, marker_subexponential, hLift,
    projectMarker_continuous, projectMarker_surjective, fun _ _ => rfl, infinite_fiber, ?_,
    h.1 hLift (fun _ => 0) continuous_const⟩
  refine ⟨Measure.dirac (constantPoint false), Measure.dirac (constantPoint true),
    inferInstance, inferInstance, ?_, fun g => ⟨invariant_dirac false g, invariant_dirac true g⟩⟩
  intro he
  have hpoint : constantPoint true ≠ constantPoint false := by
    intro hp
    have hcoord : true = false := congrArg (fun y : binaryShift.Point => y.1 1) hp
    cases hcoord
  have heval := congrArg (fun μ : Measure binaryShift.Point => μ {constantPoint false}) he
  simp [Measure.dirac_apply, hpoint] at heval

end OMA.S_mo_358140

open OMA.S_mo_358140

theorem OMA.solution : type_of% @OMA.S_mo_358140.main :=
  ⟨fun _ _ _ => pressure_criterion, marker_example⟩
