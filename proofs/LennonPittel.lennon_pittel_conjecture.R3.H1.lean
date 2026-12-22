import OMAReductions.R_LennonPittel_lennon_pittel_conjecture_R3


-- Port of Bo Cowgill, bocowgill/lennon-pittel @cf950d059659, Apache-2.0.

-- Credit: @marcusbuffett

section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace LennonPittelFormalization

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]

theorem ae_injective_iid (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ), Function.Injective (x : Fin n → ℝ) := by
  let law : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have hind : iIndepFun (fun i (x : Fin n → ℝ) ↦ x i) law :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ _ ↦ hij
  have hi := (measurable_pi_apply i : Measurable (fun x : Fin n → ℝ ↦ x i))
  have hj := (measurable_pi_apply j : Measurable (fun x : Fin n → ℝ ↦ x j))
  
  have hpair : law.map (fun x ↦ (x i, x j)) = μ.prod μ :=
    ((indepFun_iff_map_prod_eq_prod_map_map hi.aemeasurable hj.aemeasurable).1
      (hind.indepFun hij)).trans
        (congrArg₂ Measure.prod (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq
          (measurePreserving_eval (fun _ : Fin n ↦ μ) j).map_eq)
  let diagonal : Set (ℝ × ℝ) := {z | z.1 = z.2}
  have hd : MeasurableSet diagonal := measurableSet_eq_fun measurable_fst measurable_snd
  have hnull : (μ.prod μ) diagonal = 0 := by
    rw [Measure.prod_apply hd]
    have hsection (u : ℝ) : Prod.mk u ⁻¹' diagonal = {u} :=
      Set.ext fun _ ↦ eq_comm
    simp [hsection]
  have hpull : law {x | x i = x j} = 0 := by
    rw [← hpair, Measure.map_apply (hi.prodMk hj) hd] at hnull
    exact hnull
  exact ae_iff.2 (by simpa [hij] using hpull)

private theorem perm_eq_of_lt_iff {n : ℕ} {p q : Equiv.Perm (Fin n)}
    (h : ∀ i j, p i < p j ↔ q i < q j) : p = q := by
  let f := fun i ↦ q (p.symm i)
  have hf : StrictMono f := fun i j hij ↦ (h (p.symm i) (p.symm j)).1
    (by simpa using hij)
  exact Equiv.ext fun i ↦ by
    simpa [f] using (hf.id_le (p i)).antisymm (hf.le_id (p i))

theorem measurePreserving_rank_of_iid {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {r : (Fin n → ℝ) → Equiv.Perm (Fin n)} (hr : Measurable r)
    (hcmp : ∀ x, Function.Injective x → ∀ i j, r x i < r x j ↔ x i < x j) :
    MeasurePreserving r (Measure.pi fun _ : Fin n ↦ μ)
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure := by
  let law : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  let ν : Measure (Equiv.Perm (Fin n)) := law.map r
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hr.aemeasurable
  
  have hequal (p q : Equiv.Perm (Fin n)) : ν {p} = ν {q} := by
    let e : Equiv.Perm (Fin n) := q.trans p.symm
    let reindex := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e.symm
    have hm : MeasurePreserving reindex law law :=
      measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) e.symm
    have he (x : Fin n → ℝ) (i : Fin n) : reindex x i = x (e i) := by
      simp [reindex, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    have hcongr : r ⁻¹' ({p} : Set (Equiv.Perm (Fin n))) =ᶠ[ae law] reindex ⁻¹' (r ⁻¹' {q}) :=
      (ae_injective_iid μ n).mono fun x hx ↦ by
        have hre : r (reindex x) = e.trans (r x) := perm_eq_of_lt_iff fun i j ↦
          (hcmp (reindex x) (by
            simpa only [Function.Injective, Function.comp_apply, he] using hx.comp e.injective) i j).trans
            (by simpa only [he, Equiv.trans_apply] using (hcmp x hx (e i) (e j)).symm)
        apply propext
        change (r x = p) ↔ r (reindex x) = q
        rw [hre]
        constructor
        · rintro rfl
          simp [e, Equiv.trans_assoc]
        · intro h
          apply Equiv.ext
          intro i
          have hi := DFunLike.congr_fun h (e.symm i)
          simpa [e] using hi
    change law.map r {p} = law.map r {q}
    rw [Measure.map_apply hr (measurableSet_singleton p),
      Measure.map_apply hr (measurableSet_singleton q)]
    exact (measure_congr hcongr).trans
      (hm.measure_preimage (hr (measurableSet_singleton q)).nullMeasurableSet)
  refine ⟨hr, Measure.ext_of_singleton fun p ↦ ?_⟩
  
  have hsum : ν {p} * (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) = 1 := by
    calc
      _ = ∑' q : Equiv.Perm (Fin n), ν {q} := by
        rw [tsum_fintype, Finset.sum_congr rfl (fun q _ ↦ hequal q p), Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_comm]
      _ = 1 := by simpa only [Measure.toPMF_apply] using ν.toPMF.tsum_coe
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p), PMF.uniformOfFintype_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left hsum

end LennonPittelFormalization

end

section

open MeasureTheory Set

open scoped BigOperators ENNReal

namespace LennonPittelFormalization

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [Fintype A] [Nonempty A]

noncomputable def aM (A : Type*) [MeasurableSpace A] [Fintype A] [Nonempty A] :
    Measure A :=
  (PMF.uniformOfFintype A).toMeasure

instance uniformMarkLaw_isProbabilityMeasure : IsProbabilityMeasure (aM A) :=
  inferInstanceAs (IsProbabilityMeasure (PMF.uniformOfFintype A).toMeasure)

noncomputable def markedLaw (P : Measure Ω) (E : Set (Ω × A)) : Measure (Ω × A) :=
  ProbabilityTheory.cond (P.prod (aM A)) E

noncomputable def markedNormalizer (P : Measure Ω) (E : Set (Ω × A)) : ℝ≥0∞ :=
  ∫⁻ ω, ∑ a, E.indicator 1 (ω, a) ∂P

theorem markedLaw_isProbabilityMeasure (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Set (Ω × A)} (hpos : (P.prod (aM A)) E ≠ 0) :
    IsProbabilityMeasure (markedLaw P E) :=
  ProbabilityTheory.cond_isProbabilityMeasure hpos

variable [MeasurableSingletonClass A]

private theorem lintegral_restrict_uniformMarkLaw (P : Measure Ω)
    {E : Set (Ω × A)} (hE : MeasurableSet E) {f : Ω × A → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z in E, f z ∂P.prod (aM A)) =
      (Fintype.card A : ℝ≥0∞)⁻¹ * (∫⁻ ω, ∑ a, E.indicator f (ω, a) ∂P) := by
  rw [← lintegral_indicator hE, lintegral_prod _ (hf.indicator hE).aemeasurable]
  simp only [lintegral_fintype, aM, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton _), PMF.uniformOfFintype_apply, ← Finset.sum_mul]
  rw [lintegral_mul_const' _ _ (by simp [Fintype.card_ne_zero]), mul_comm]

theorem uniform_mark_event_mass (P : Measure Ω) {E : Set (Ω × A)} (hE : MeasurableSet E) :
    (P.prod (aM A)) E = (Fintype.card A : ℝ≥0∞)⁻¹ * markedNormalizer P E := by
  simpa [markedNormalizer] using
    lintegral_restrict_uniformMarkLaw P hE (f := 1) measurable_const

theorem marked_counting_identity (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Set (Ω × A)} (hE : MeasurableSet E)
    (hpos : (P.prod (aM A)) E ≠ 0)
    {f : Ω × A → ℝ≥0∞} (hf : Measurable f) :
    markedNormalizer P E * (∫⁻ z, f z ∂markedLaw P E) =
      ∫⁻ ω, ∑ a, E.indicator f (ω, a) ∂P := by
  have hscaled : (Fintype.card A : ℝ≥0∞) * (P.prod (aM A)) E =
      markedNormalizer P E := by
    rw [uniform_mark_event_mass P hE, ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp [Fintype.card_ne_zero]) (by simp), one_mul]
  rw [← hscaled, markedLaw, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul,
    lintegral_restrict_uniformMarkLaw P hE hf]
  rw [mul_assoc, ← mul_assoc ((P.prod (aM A)) E),
    ENNReal.mul_inv_cancel hpos (measure_lt_top _ _).ne, one_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp [Fintype.card_ne_zero]) (by simp), one_mul]

section StableMarriage

open StableMarriage


scoped instance matchingMeasurableSpace (n : ℕ) : MeasurableSpace (Matching n) := ⊤

scoped instance matchingDiscreteMeasurableSpace (n : ℕ) :
    DiscreteMeasurableSpace (Matching n) :=
  ⟨fun _ ↦ trivial⟩

scoped instance profileDiscreteMeasurableSpace (n : ℕ) : DiscreteMeasurableSpace (Profile n) :=
  ⟨fun _ ↦ trivial⟩

def stableMarkEvent (n : ℕ) : Set (Profile n × Matching n) :=
  {z | IsStable z.1 z.2}

theorem measurableSet_stableMarkEvent (n : ℕ) : MeasurableSet (stableMarkEvent n) :=
  .of_discrete

theorem sum_stableMarkEvent_indicator_one {n : ℕ} (p : Profile n) :
    (∑ a : Matching n, (stableMarkEvent n).indicator 1 (p, a)) =
      (numStableMatchings p : ℝ≥0∞) := by
  classical
  change (∑ a : Matching n, if IsStable p a then (1 : ℝ≥0∞) else 0) =
    (Fintype.card {a : Matching n // IsStable p a} : ℝ≥0∞)
  rw [Fintype.card_subtype, ← Finset.sum_filter]
  simp

theorem markedNormalizer_stableMarkEvent (n : ℕ) :
    markedNormalizer (uniformProfile n).toMeasure (stableMarkEvent n) =
      ENNReal.ofReal (expectedNumStableMatchings n) := by
  rw [expectedNumStableMatchings, ofReal_integral_eq_lintegral_ofReal
    (memLp_one_iff_integrable.mp MemLp.of_discrete)
    (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
  simp [markedNormalizer, sum_stableMarkEvent_indicator_one]

theorem uniform_profile_stable_mark_ne_zero (n : ℕ) :
    ((uniformProfile n).toMeasure.prod (aM (Matching n))) (stableMarkEvent n) ≠ 0 := by
  let p : Profile n := ⟨fun _ ↦ Equiv.refl _, fun _ ↦ Equiv.refl _⟩
  let m : Matching n := Equiv.refl _
  have hm : IsStable p m := fun _ _ hb ↦ lt_asymm hb.2.1 hb.2.2
  exact ne_of_gt <| calc
    0 < ((uniformProfile n).toMeasure.prod (aM (Matching n))) {(p, m)} := by
      rw [← Set.singleton_prod_singleton, Measure.prod_prod]
      simp only [uniformProfile, aM, PMF.toMeasure_apply_singleton _ _
        (measurableSet_singleton _), PMF.uniformOfFintype_apply]
      simp [pos_iff_ne_zero]
    _ ≤ ((uniformProfile n).toMeasure.prod (aM (Matching n))) (stableMarkEvent n) :=
      measure_mono (Set.singleton_subset_iff.mpr hm)

end StableMarriage

end LennonPittelFormalization

end

section

open Function MeasureTheory Set

namespace LennonPittelFormalization

private noncomputable def scoreImage {n : ℕ} (x : Fin n → ℝ) : Finset ℝ :=
  Finset.univ.image x

private theorem card_scoreImage {n : ℕ} {x : Fin n → ℝ} (hx : Injective x) :
    (scoreImage x).card = n := by
  rw [scoreImage, Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]

private noncomputable def scoreEquiv {n : ℕ} (x : Fin n → ℝ) (hx : Injective x) :
    Fin n ≃ (scoreImage x : Set ℝ) :=
  Equiv.ofBijective (fun i ↦ ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩)
    ⟨fun _ _ h ↦ hx (congrArg Subtype.val h), fun y ↦
      let ⟨i, _, hi⟩ := Finset.mem_image.mp (show y.val ∈ Finset.univ.image x from y.property)
      ⟨i, Subtype.ext hi⟩⟩

noncomputable def rankPermutation {n : ℕ} (x : Fin n → ℝ) : Equiv.Perm (Fin n) := by
  classical
  exact if h : Injective x then
    (scoreEquiv x h).trans ((scoreImage x).orderIsoOfFin (card_scoreImage h)).symm.toEquiv
  else Equiv.refl _

theorem rankPermutation_lt_iff {n : ℕ} {x : Fin n → ℝ} (hx : Injective x) (i j : Fin n) :
    rankPermutation x i < rankPermutation x j ↔ x i < x j := by
  classical
  unfold rankPermutation
  rw [dif_pos hx]
  exact ((scoreImage x).orderIsoOfFin (card_scoreImage hx)).symm.lt_iff_lt
    (x := scoreEquiv x hx i) (y := scoreEquiv x hx j)

private def rankChamber {n : ℕ} (p : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {x | ∀ i j, p i < p j → x i < x j}

private theorem measurableSet_rankChamber {n : ℕ} (p : Equiv.Perm (Fin n)) :
    MeasurableSet (rankChamber p) := by
  unfold rankChamber
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j ↦ ?_
  by_cases h : p i < p j
  · simpa only [h, true_implies] using
      (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j) :
        MeasurableSet {x : Fin n → ℝ | x i < x j})
  · simp [h]

private theorem measurableSet_injective_row (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | Injective x} := by
  unfold Injective
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j ↦ ?_
  by_cases h : i = j
  · simp [h]
  · exact ((measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j) :
      MeasurableSet {x : Fin n → ℝ | x i = x j}).compl).congr (by ext x; simp [h])

private theorem rankPermutation_eq_iff {n : ℕ} {x : Fin n → ℝ} (hx : Injective x)
    (p : Equiv.Perm (Fin n)) : rankPermutation x = p ↔ x ∈ rankChamber p := by
  constructor
  · rintro rfl i j hij
    exact (rankPermutation_lt_iff hx i j).mp hij
  · intro hp
    have hmono : StrictMono (rankPermutation x ∘ p.symm) := fun i j hij ↦
      (rankPermutation_lt_iff hx (p.symm i) (p.symm j)).mpr <|
        hp (p.symm i) (p.symm j) (by simpa using hij)
    apply Equiv.ext
    intro i
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, id_eq] using
      le_antisymm (hmono.le_id (p i)) (hmono.id_le (p i))

theorem measurable_rankPermutation (n : ℕ) :
    @Measurable (Fin n → ℝ) (Equiv.Perm (Fin n)) inferInstance ⊤ rankPermutation := by
  classical
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  apply measurable_to_countable'
  intro p
  have hpre : rankPermutation ⁻¹' {p} =
      ({x : Fin n → ℝ | Injective x} ∩ rankChamber p) ∪
        ({x : Fin n → ℝ | Injective x}ᶜ ∩ {x : Fin n → ℝ | Equiv.refl (Fin n) = p}) := by
    ext x
    by_cases hx : Injective x
    · simpa only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
        mem_compl_iff, hx, not_true_eq_false, true_and, false_and, or_false] using
          rankPermutation_eq_iff hx p
    · simp [rankPermutation, hx]
  rw [hpre]
  exact ((measurableSet_injective_row n).inter (measurableSet_rankChamber p)).union
    ((measurableSet_injective_row n).compl.inter (MeasurableSet.const _))

abbrev aJ (n : ℕ) := (Fin n ⊕ Fin n) → Fin n → ℝ

noncomputable def profileOfScores {n : ℕ} (x : aJ n) : StableMarriage.Profile n :=
  ⟨fun m ↦ rankPermutation (x (.inl m)), fun w ↦ rankPermutation (x (.inr w))⟩

def IsScoreBlockingPair {n : ℕ} (x : aJ n) (μ : StableMarriage.Matching n)
    (m w : Fin n) : Prop :=
  μ m ≠ w ∧ x (.inl m) w < x (.inl m) (μ m) ∧ x (.inr w) m < x (.inr w) (μ.symm w)

def aE {n : ℕ} (x : aJ n) (μ : StableMarriage.Matching n) : Prop :=
  ∀ m w, ¬ IsScoreBlockingPair x μ m w

theorem isBlockingPair_profileOfScores_iff {n : ℕ} {x : aJ n}
    (hx : ∀ r, Injective (x r)) (μ : StableMarriage.Matching n) (m w : Fin n) :
    StableMarriage.IsBlockingPair (profileOfScores x) μ m w ↔ IsScoreBlockingPair x μ m w := by
  simp only [StableMarriage.IsBlockingPair, profileOfScores, IsScoreBlockingPair,
    rankPermutation_lt_iff (hx (.inl m)), rankPermutation_lt_iff (hx (.inr w))]

theorem isStable_profileOfScores_iff {n : ℕ} {x : aJ n}
    (hx : ∀ r, Injective (x r)) (μ : StableMarriage.Matching n) :
    StableMarriage.IsStable (profileOfScores x) μ ↔ aE x μ := by
  simp only [StableMarriage.IsStable, aE, isBlockingPair_profileOfScores_iff hx]

theorem measurableSet_isScoreStable {n : ℕ} (μ : StableMarriage.Matching n) :
    MeasurableSet {x : aJ n | aE x μ} := by
  have hcell (r : Fin n ⊕ Fin n) (a : Fin n) : Measurable (fun x : aJ n ↦ x r a) :=
    (measurable_pi_apply a).comp (measurable_pi_apply r)
  unfold aE
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun m ↦ ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun w ↦ ?_
  by_cases h : μ m = w
  · simp [IsScoreBlockingPair, h]
  · exact ((measurableSet_lt (hcell (.inl m) w) (hcell (.inl m) (μ m))).inter
      (measurableSet_lt (hcell (.inr w) m) (hcell (.inr w) (μ.symm w)))).compl.congr
        (Set.ext fun x ↦ by simp [IsScoreBlockingPair, h])

theorem measurableSet_scoreStableEvent (n : ℕ) [MeasurableSpace (StableMarriage.Matching n)]
    [MeasurableSingletonClass (StableMarriage.Matching n)] :
    MeasurableSet {z : aJ n × StableMarriage.Matching n | aE z.1 z.2} :=
  (measurable_from_prod_countable_left fun μ ↦
    measurableSet_setOfPred.mp (measurableSet_isScoreStable μ)).setOf

end LennonPittelFormalization

end

section

open scoped BigOperators ENNReal LennonPittelFormalization

open MeasureTheory Set

namespace LennonPittelFormalization

noncomputable def aD : Measure ℝ :=
  volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure aD :=
  ⟨by simp [aD, Real.volume_Icc]⟩

instance : NullSingletonClass aD :=
  Measure.restrict.instNullSingletonClass _

private noncomputable def rankRowsEquiv (n : ℕ) :
    ((Fin n ⊕ Fin n) → Equiv.Perm (Fin n)) ≃ StableMarriage.Profile n where
  toFun p := ⟨p ∘ Sum.inl, p ∘ Sum.inr⟩
  invFun p := Sum.elim p.manRank p.womanRank
  left_inv _ := funext fun i ↦ Sum.rec (fun _ ↦ rfl) (fun _ ↦ rfl) i
  right_inv := fun ⟨_, _⟩ ↦ rfl

private theorem measurePreserving_rankRowsEquiv (n : ℕ) :
    MeasurePreserving (rankRowsEquiv n)
      (Measure.pi fun _ : Fin n ⊕ Fin n ↦
        (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure)
      (StableMarriage.uniformProfile n).toMeasure := by
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun p ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton p)]
  rw [show (rankRowsEquiv n) ⁻¹' {p} = {(rankRowsEquiv n).symm p} by
    ext x
    simp [← Equiv.eq_symm_apply]]
  rw [StableMarriage.uniformProfile, PMF.toMeasure_apply_singleton _ p (measurableSet_singleton _)]
  simp [← Fintype.card_congr (rankRowsEquiv n), ENNReal.inv_pow]

noncomputable def aC (n : ℕ) : Measure (aJ n) :=
  Measure.pi fun _ : Fin n ⊕ Fin n ↦ Measure.pi fun _ : Fin n ↦ aD

instance (n : ℕ) : IsProbabilityMeasure (aC n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n ⊕ Fin n ↦
    Measure.pi fun _ : Fin n ↦ aD))

theorem ae_injective_rows (n : ℕ) :
    ∀ᵐ x ∂aC n, ∀ r, Function.Injective (x r) :=
  ae_all_iff.2 fun _ ↦ Measure.tendsto_eval_ae_ae.eventually (ae_injective_iid aD n)

theorem measurePreserving_profileOfScores (n : ℕ) :
    MeasurePreserving (@profileOfScores n) (aC n)
      (StableMarriage.uniformProfile n).toMeasure :=
  (measurePreserving_rankRowsEquiv n).comp
    (measurePreserving_pi _ _ fun _ ↦
      measurePreserving_rank_of_iid aD (measurable_rankPermutation n)
        (fun _ hx ↦ rankPermutation_lt_iff hx))

def scoreMarkEvent (n : ℕ) : Set (aJ n × StableMarriage.Matching n) :=
  {z | aE z.1 z.2}

private theorem measurableSet_scoreMarkEvent (n : ℕ) :
    MeasurableSet (scoreMarkEvent n) :=
  measurableSet_scoreStableEvent n

theorem measurePreserving_scoreAndMark (n : ℕ) :
    MeasurePreserving (Prod.map (@profileOfScores n) id)
      ((aC n).prod (aM (StableMarriage.Matching n)))
      ((StableMarriage.uniformProfile n).toMeasure.prod
        (aM (StableMarriage.Matching n))) :=
  (measurePreserving_profileOfScores n).prod (MeasurePreserving.id _)

theorem score_mark_event_ae_eq (n : ℕ) :
    scoreMarkEvent n =ᵐ[((aC n).prod
      (aM (StableMarriage.Matching n)))]
      (Prod.map (@profileOfScores n) id) ⁻¹' stableMarkEvent n :=
  ((Measure.quasiMeasurePreserving_fst
    (μ := aC n) (ν := aM (StableMarriage.Matching n))).ae
      (ae_injective_rows n)).mono fun z hz ↦
    propext (isStable_profileOfScores_iff hz z.2).symm

theorem score_mark_event_mass_eq (n : ℕ) :
    ((aC n).prod (aM (StableMarriage.Matching n))) (scoreMarkEvent n) =
    ((StableMarriage.uniformProfile n).toMeasure.prod
      (aM (StableMarriage.Matching n))) (stableMarkEvent n) :=
  (measure_congr (score_mark_event_ae_eq n)).trans
    ((measurePreserving_scoreAndMark n).measure_preimage
      (measurableSet_stableMarkEvent n).nullMeasurableSet)

noncomputable def scoreMarkedLaw (n : ℕ) :
    Measure (aJ n × StableMarriage.Matching n) :=
  markedLaw (aC n) (scoreMarkEvent n)

instance (n : ℕ) : IsProbabilityMeasure (scoreMarkedLaw n) :=
  markedLaw_isProbabilityMeasure (aC n)
    ((score_mark_event_mass_eq n).trans_ne (uniform_profile_stable_mark_ne_zero n))

theorem markedNormalizer_scoreMarkEvent (n : ℕ) :
    markedNormalizer (aC n) (scoreMarkEvent n) =
      ENNReal.ofReal (StableMarriage.expectedNumStableMatchings n) := by
  have h := congrArg ((Fintype.card (StableMarriage.Matching n) : ℝ≥0∞) * ·)
    (score_mark_event_mass_eq n)
  simpa only [uniform_mark_event_mass _ (measurableSet_scoreMarkEvent n),
    uniform_mark_event_mass _ (measurableSet_stableMarkEvent n), ← mul_assoc,
    ENNReal.mul_inv_cancel (a := (Fintype.card (StableMarriage.Matching n) : ℝ≥0∞))
      (by simp [Fintype.card_ne_zero]) (by simp), one_mul,
    markedNormalizer_stableMarkEvent] using h

theorem continuous_mark_counting_identity (n : ℕ)
    {f : aJ n × StableMarriage.Matching n → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (StableMarriage.expectedNumStableMatchings n) *
      (∫⁻ z, f z ∂scoreMarkedLaw n) =
      ∫⁻ x, ∑ m, (scoreMarkEvent n).indicator f (x, m) ∂aC n := by
  simpa only [markedNormalizer_scoreMarkEvent, scoreMarkedLaw] using
    marked_counting_identity (aC n) (measurableSet_scoreMarkEvent n)
      ((score_mark_event_mass_eq n).trans_ne (uniform_profile_stable_mark_ne_zero n)) hf

end LennonPittelFormalization

end

section

open Filter MeasureTheory Set StableMarriage

open scoped BigOperators ENNReal LennonPittelFormalization

namespace LennonPittelFormalization

variable {n : ℕ}

def maleSpouseScore (x : aJ n) (μ : Matching n) (i : Fin n) : ℝ :=
  x (.inl i) (μ i)

def femaleSpouseScore (x : aJ n) (μ : Matching n) (j : Fin n) : ℝ :=
  x (.inr j) (μ.symm j)

def femaleSpouseTotal (x : aJ n) (μ : Matching n) : ℝ :=
  ∑ j, femaleSpouseScore x μ j

end LennonPittelFormalization

end

section

open Filter MeasureTheory Set StableMarriage

open scoped ENNReal BigOperators Topology

namespace LennonPittelFormalization

def aN (n : ℕ) (s : ℝ) : Set (Fin n → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ s}

theorem measurableSet_scoreSimplex (n : ℕ) (s : ℝ) :
    MeasurableSet (aN n s) := by
  unfold aN
  rw [ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)).inter
    (measurableSet_le (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const)

theorem volume_scoreSimplex (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    volume (aN n s) = ENNReal.ofReal (s ^ n / (n.factorial : ℝ)) := by
  induction n generalizing s with
  | zero =>
    simp [aN, hs, volume_pi]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    let S : Set (ℝ × (Fin n → ℝ)) :=
      {a | 0 ≤ a.1 ∧ a.2 ∈ aN n (s - a.1)}
    have heq : e ⁻¹' S = aN (n + 1) s := by
      ext y
      simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
        Fin.removeNth, Fin.succAbove_zero, Set.mem_preimage, S, aN, mem_ofPred_eq,
        Fin.forall_fin_succ, Fin.sum_univ_succ]
      exact ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, by linarith [h.2.2]⟩,
        fun h ↦ ⟨h.1.1, h.1.2, by linarith [h.2]⟩⟩
    have hS : MeasurableSet S :=
      e.measurableSet_preimage.mp (heq.symm ▸ measurableSet_scoreSimplex _ _)
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove _ _
    rw [← heq, he.measure_preimage_emb e.measurableEmbedding]
    change ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) S = _
    rw [Measure.prod_apply hS]
    let f (t : ℝ) : ℝ := (s - t) ^ n / (n.factorial : ℝ)
    have hslice (t : ℝ) :
        volume (Prod.mk t ⁻¹' S) = (Icc 0 s).indicator (fun t ↦ ENNReal.ofReal (f t)) t := by
      by_cases ht : t ∈ Icc 0 s
      · rw [indicator_of_mem ht, ← ih (sub_nonneg.mpr ht.2)]
        congr 1
        ext y
        change (0 ≤ t ∧ y ∈ aN n (s - t)) ↔ y ∈ aN n (s - t)
        exact and_iff_right ht.1
      · rw [indicator_of_notMem ht]
        have hempty : Prod.mk t ⁻¹' S = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro y hy
          change 0 ≤ t ∧ (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ s - t at hy
          have hsum : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ ↦ hy.2.1 i
          exact ht ⟨hy.1, by linarith [hy.2.2]⟩
        rw [hempty, measure_empty]
    rw [lintegral_congr hslice, lintegral_indicator measurableSet_Icc]
    have hfi : IntegrableOn f (Icc 0 s) := (by fun_prop : Continuous f).integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hfi
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
        dsimp only [f]
        exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (Nat.cast_nonneg _))]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs]
    congr 1
    dsimp only [f]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ n) s, sub_self,
      sub_zero, integral_pow, zero_pow (by omega : n + 1 ≠ 0), sub_zero, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ]
    simp [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm]

end LennonPittelFormalization

end

section

open Set

open scoped BigOperators

namespace LennonPittelFormalization

variable {ι : Type*}

noncomputable def aO (J : Finset ι) (y : ι → ℝ) (x : ℝ) : ℝ :=
  ∏ j ∈ J, (1 - x * y j)

noncomputable def aS (J : Finset ι) (y : ι → ℝ) (a b : ℝ) : ℝ :=
  ∫ x in a..b, aO J y x

theorem continuous_scoreRowKernel (J : Finset ι) (y : ι → ℝ) :
    Continuous (aO J y) := by
  unfold aO
  fun_prop

private theorem scoreRowKernel_nonneg {J : Finset ι} {y : ι → ℝ}
    (hy₀ : ∀ j ∈ J, 0 ≤ y j) (hy₁ : ∀ j ∈ J, y j ≤ 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ aO J y x := by
  unfold aO
  exact Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (calc
    x * y j ≤ 1 * y j := mul_le_mul_of_nonneg_right hx.2 (hy₀ j hj)
    _ ≤ 1 := by simpa using hy₁ j hj)

theorem scoreRowKernel_le_exp {J : Finset ι} {y : ι → ℝ}
    (hy₀ : ∀ j ∈ J, 0 ≤ y j) (hy₁ : ∀ j ∈ J, y j ≤ 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    aO J y x ≤ Real.exp (-(∑ j ∈ J, y j) * x) := by
  unfold aO
  rw [show -(∑ j ∈ J, y j) * x = ∑ j ∈ J, -(x * y j) by
    calc
      -(∑ j ∈ J, y j) * x = -(x * ∑ j ∈ J, y j) := by ring
      _ = _ := by rw [Finset.mul_sum, Finset.sum_neg_distrib], Real.exp_sum]
  exact Finset.prod_le_prod
    (fun j hj ↦ sub_nonneg.mpr (calc
      x * y j ≤ 1 * y j := mul_le_mul_of_nonneg_right hx.2 (hy₀ j hj)
      _ ≤ 1 := by simpa using hy₁ j hj))
    (fun j _ ↦ Real.one_sub_le_exp_neg _)

private theorem integral_exp_neg_mul {r a b : ℝ} (hr : 0 < r) :
    (∫ x in a..b, Real.exp (-r * x)) = (Real.exp (-r * a) - Real.exp (-r * b)) / r := by
  have h := intervalIntegral.mul_integral_comp_mul_left (a := a) (b := b) (f := Real.exp) (-r)
  rw [integral_exp] at h
  apply (eq_div_iff hr.ne').2
  linarith only [h]

theorem scoreRowMass_le_exp_tail {J : Finset ι} {y : ι → ℝ}
    (hy₀ : ∀ j ∈ J, 0 ≤ y j) (hy₁ : ∀ j ∈ J, y j ≤ 1)
    {r a b : ℝ} (hr : 0 < r) (hrsum : r ≤ ∑ j ∈ J, y j)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    aS J y a b ≤ Real.exp (-r * a) / r := by
  calc
    aS J y a b ≤ ∫ x in a..b, Real.exp (-r * x) := by
      unfold aS
      refine intervalIntegral.integral_mono_on hab
        ((continuous_scoreRowKernel J y).intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx ↦ ?_
      have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hx.1, hx.2.trans hb⟩
      exact (scoreRowKernel_le_exp hy₀ hy₁ hx').trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hrsum) hx'.1))
    _ = (Real.exp (-r * a) - Real.exp (-r * b)) / r := integral_exp_neg_mul hr
    _ ≤ Real.exp (-r * a) / r :=
      div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) hr.le

theorem scoreRowMass_le_finite_exp {J : Finset ι} {y : ι → ℝ}
    (hy₀ : ∀ j ∈ J, 0 ≤ y j) (hy₁ : ∀ j ∈ J, y j ≤ 1)
    {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hsum : s - c ≤ ∑ j ∈ J, y j) :
    aS J y 0 1 ≤ Real.exp c * ((1 - Real.exp (-s)) / s) := by
  calc
    aS J y 0 1 ≤ ∫ x in (0 : ℝ)..1, Real.exp c * Real.exp (-s * x) := by
      unfold aS
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_scoreRowKernel J y).intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx ↦ ?_
      refine (scoreRowKernel_le_exp hy₀ hy₁ hx).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h₁ := mul_le_mul_of_nonneg_right (neg_le_neg hsum) hx.1
      have h₂ := mul_le_mul_of_nonneg_left hx.2 hc
      nlinarith only [h₁, h₂]
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul hs]; simp

section FiniteRows

variable [Fintype ι] [DecidableEq ι]

private theorem sum_erase_eq_total_sub (y : ι → ℝ) (i : ι) :
    ∑ j ∈ Finset.univ.erase i, y j = (∑ j, y j) - y i := by
  linarith only [Finset.sum_erase_add Finset.univ y (Finset.mem_univ i)]

theorem scoreRowMass_erase_le_inv (y : ι → ℝ) (i : ι)
    (hy : ∀ j, y j ∈ Icc (0 : ℝ) 1) (hs : 2 ≤ ∑ j, y j) :
    aS (Finset.univ.erase i) y 0 1 ≤ 1 / ((∑ j, y j) - y i) := by
  have hr : 0 < (∑ j, y j) - y i := by linarith [(hy i).2]
  simpa using scoreRowMass_le_exp_tail
    (J := Finset.univ.erase i) (y := y)
    (fun j _ ↦ (hy j).1) (fun j _ ↦ (hy j).2) hr
    (sum_erase_eq_total_sub y i).ge le_rfl (by norm_num) le_rfl

theorem scoreRowMass_erase_le_finite_exp (y : ι → ℝ) (i : ι)
    (hy : ∀ j, y j ∈ Icc (0 : ℝ) 1) (hs : 0 < ∑ j, y j) :
    aS (Finset.univ.erase i) y 0 1 ≤
      Real.exp (y i) * ((1 - Real.exp (-(∑ j, y j))) / (∑ j, y j)) :=
  scoreRowMass_le_finite_exp (fun j _ ↦ (hy j).1) (fun j _ ↦ (hy j).2)
    hs (hy i).1 (sum_erase_eq_total_sub y i).ge

theorem scoreRowMass_prod_le_finite_exp (y : ι → ℝ)
    (hy : ∀ j, y j ∈ Icc (0 : ℝ) 1) (hs : 0 < ∑ j, y j) :
    (∏ i, aS (Finset.univ.erase i) y 0 1) ≤
      Real.exp (∑ j, y j) * ((1 - Real.exp (-(∑ j, y j))) / (∑ j, y j)) ^
        Fintype.card ι := by
  calc
    _ ≤ ∏ i, Real.exp (y i) * ((1 - Real.exp (-(∑ j, y j))) / (∑ j, y j)) :=
      Finset.prod_le_prod (fun _ _ ↦ intervalIntegral.integral_nonneg (by norm_num)
        fun _ hx ↦ scoreRowKernel_nonneg (fun j _ ↦ (hy j).1) (fun j _ ↦ (hy j).2) hx)
        (fun i _ ↦ scoreRowMass_erase_le_finite_exp y i hy hs)
    _ = _ := by rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_const,
      Finset.card_univ]

theorem scoreRowMass_prod_le_inv_pow (y : ι → ℝ)
    (hy : ∀ j, y j ∈ Icc (0 : ℝ) 1) (hs : 2 ≤ ∑ j, y j) :
    (∏ i, aS (Finset.univ.erase i) y 0 1) ≤
      Real.exp 2 / (∑ j, y j) ^ Fintype.card ι := by
  let s := ∑ j, y j
  have hs₀ : 0 < s := by dsimp [s]; linarith
  have hi (i : ι) : 1 / (s - y i) ≤ Real.exp (2 * (y i / s)) / s := by
    let z := y i / s
    have hz₀ : 0 ≤ z := div_nonneg (hy i).1 hs₀.le
    have hz₁ : z ≤ 1 / 2 := by
      dsimp [z]
      rw [div_le_iff₀ hs₀]
      dsimp [s]
      linarith [(hy i).2]
    have hprod : 1 ≤ (1 + 2 * z) * (1 - z) := by
      have hmul := mul_nonneg hz₀ (show 0 ≤ 1 - 2 * z by linarith)
      nlinarith only [hmul]
    have hlinear : 1 + 2 * z ≤ Real.exp (2 * z) := by
      simpa only [add_comm] using Real.add_one_le_exp (2 * z)
    have hexp : 1 ≤ Real.exp (2 * z) * (1 - z) :=
      hprod.trans (mul_le_mul_of_nonneg_right hlinear (by linarith))
    have hsi : 0 < s - y i := by dsimp [s]; linarith [(hy i).2]
    have heq : (s - y i) / s = 1 - z := by rw [sub_div, div_self hs₀.ne']
    rw [div_le_div_iff₀ hsi hs₀, one_mul]
    calc
      s = 1 * s := (one_mul s).symm
      _ ≤ Real.exp (2 * (y i / s)) * (s - y i) := (le_div_iff₀ hs₀).mp (by
        change 1 ≤ (Real.exp (2 * z) * (s - y i)) / s
        rw [mul_div_assoc, heq]
        exact hexp)
  calc
    _ ≤ ∏ i, Real.exp (2 * (y i / s)) / s :=
      Finset.prod_le_prod (fun _ _ ↦ intervalIntegral.integral_nonneg (by norm_num)
        fun _ hx ↦ scoreRowKernel_nonneg (fun j _ ↦ (hy j).1) (fun j _ ↦ (hy j).2) hx)
        (fun i _ ↦ (scoreRowMass_erase_le_inv y i hy hs).trans (hi i))
    _ = _ := by
      rw [Finset.prod_div_distrib, ← Real.exp_sum, ← Finset.mul_sum, ← Finset.sum_div]
      simp [show (∑ j, y j) / s = 1 by dsimp [s]; exact div_self hs₀.ne']
      rfl

end FiniteRows

section SuccessorMass

open MeasureTheory

open scoped ENNReal

noncomputable def rowNonblockingLaw (x y : ℝ) : Measure (ℝ × ℝ) :=
  (aD.prod aD).restrict (Iio x ×ˢ Iio y)ᶜ

instance (x y : ℝ) : IsFiniteMeasure (rowNonblockingLaw x y) := by
  unfold rowNonblockingLaw
  infer_instance

end SuccessorMass

end LennonPittelFormalization

end

section

open StableMarriage

namespace LennonPittelFormalization

variable {n : ℕ}

variable {p : Profile n} {μ : Matching n} {ρ : Equiv.Perm (Fin n)}

end LennonPittelFormalization

end

section

open MeasureTheory Set StableMarriage

open scoped BigOperators ENNReal

namespace LennonPittelFormalization

abbrev aF (n : ℕ) := Fin n × Fin n

abbrev aQ (n : ℕ) := {q : aF n // q.1 = q.2} → ℝ × ℝ

abbrev OffDiagonalScorePairs (n : ℕ) := {q : aF n // q.1 ≠ q.2} → ℝ × ℝ

noncomputable def aP : Measure (ℝ × ℝ) :=
  aD.prod aD

instance : IsProbabilityMeasure aP :=
  inferInstanceAs (IsProbabilityMeasure (aD.prod aD))

noncomputable def diagonalScoreLaw (n : ℕ) : Measure (aQ n) :=
  Measure.pi fun _ ↦ aP

instance (n : ℕ) : IsProbabilityMeasure (diagonalScoreLaw n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : {q : aF n // q.1 = q.2} ↦
    aP))

noncomputable def offDiagonalScoreLaw (n : ℕ) : Measure (OffDiagonalScorePairs n) :=
  Measure.pi fun _ ↦ aP

instance (n : ℕ) : IsProbabilityMeasure (offDiagonalScoreLaw n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : {q : aF n // q.1 ≠ q.2} ↦
    aP))

private theorem measurePreserving_scoreUncurry (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ aD)
      (Measure.pi fun _ : aF n ↦ aD) := by
  refine ⟨(MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [MeasurableEquiv.map_apply]
  rw [show (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i ↦ Set.univ.pi fun j ↦ s (i,j)) by
    ext x
    simp [Set.mem_pi, Prod.forall]]
  simp_rw [Measure.pi_pi]
  rw [← Finset.prod_product']
  simp

def manScoreIndex {n : ℕ} (μ : Matching n) : aF n ≃ aF n :=
  Equiv.prodCongr (Equiv.refl _) μ

def womanScoreIndex {n : ℕ} (μ : Matching n) : aF n ≃ aF n :=
  (manScoreIndex μ).trans (Equiv.prodComm _ _)

def scorePairEquiv {n : ℕ} (μ : Matching n) :
    aJ n ≃ᵐ (aF n → ℝ × ℝ) :=
  ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ Fin n → ℝ)).trans
    (((MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : aF n ↦ ℝ) (manScoreIndex μ).symm)).prodCongr
    ((MeasurableEquiv.curry (Fin n) (Fin n) ℝ).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : aF n ↦ ℝ)
        (womanScoreIndex μ).symm)))).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (aF n)).symm

private theorem scorePairEquiv_apply {n : ℕ} (μ : Matching n) (x : aJ n)
    (i j : Fin n) :
    scorePairEquiv μ x (i,j) = (x (.inl i) (μ j), x (.inr (μ j)) i) := by
  change ((MeasurableEquiv.piCongrLeft (fun _ : aF n ↦ ℝ)
      (manScoreIndex μ).symm) (fun q ↦ x (.inl q.1) q.2) (i,j),
    (MeasurableEquiv.piCongrLeft (fun _ : aF n ↦ ℝ)
      (womanScoreIndex μ).symm) (fun q ↦ x (.inr q.1) q.2) (i,j)) = _
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
    manScoreIndex, womanScoreIndex]

private theorem measurePreserving_scorePairEquiv {n : ℕ} (μ : Matching n) :
    MeasurePreserving (scorePairEquiv μ) (aC n)
      (Measure.pi fun _ : aF n ↦ aP) := by
  exact ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ (aF n)
    (fun _ ↦ aD) (fun _ ↦ aD)).symm).comp
    ((((measurePreserving_piCongrLeft (fun _ ↦ aD) (manScoreIndex μ).symm).comp
      (measurePreserving_scoreUncurry n)).prod
      ((measurePreserving_piCongrLeft (fun _ ↦ aD) (womanScoreIndex μ).symm).comp
        (measurePreserving_scoreUncurry n))).comp
      (measurePreserving_sumPiEquivProdPi (fun _ ↦ Measure.pi fun _ : Fin n ↦ aD)))

def aR {n : ℕ} (μ : Matching n) :
    aJ n ≃ᵐ aQ n × OffDiagonalScorePairs n :=
  (scorePairEquiv μ).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : aF n ↦ ℝ × ℝ)
      fun q ↦ q.1 = q.2)

theorem measurePreserving_splitScorePairs {n : ℕ} (μ : Matching n) :
    MeasurePreserving (aR μ) (aC n)
      ((diagonalScoreLaw n).prod (offDiagonalScoreLaw n)) :=
  (measurePreserving_piEquivPiSubtypeProd (fun _ ↦ aP)
    fun q : aF n ↦ q.1 = q.2).comp
    (measurePreserving_scorePairEquiv μ)

def aK {n : ℕ} (d : aQ n) (i : Fin n) : ℝ × ℝ :=
  d ⟨(i,i), rfl⟩

theorem diagonalPairAt_splitScorePairs {n : ℕ} (μ : Matching n) (x : aJ n)
    (i : Fin n) :
    aK (aR μ x).1 i = (x (.inl i) (μ i), x (.inr (μ i)) i) :=
  scorePairEquiv_apply μ x i i

theorem splitScorePairs_offDiagonal_apply {n : ℕ} (μ : Matching n) (x : aJ n)
    (q : {q : aF n // q.1 ≠ q.2}) :
    (aR μ x).2 q =
      (x (.inl q.val.1) (μ q.val.2), x (.inr (μ q.val.2)) q.val.1) :=
  scorePairEquiv_apply μ x q.val.1 q.val.2

theorem unitScoreLaw_Iio_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    aD (Set.Iio x) = ENNReal.ofReal x := by
  rw [aD, Measure.restrict_apply measurableSet_Iio]
  rw [show Set.Iio x ∩ Set.Icc 0 1 = Set.Ico 0 x by
    ext t
    exact ⟨fun ⟨hlt, hlo, _⟩ ↦ ⟨hlo, hlt⟩,
      fun ⟨hlo, hlt⟩ ↦ ⟨hlt, hlo, hlt.le.trans hx.2⟩⟩]
  rw [Real.volume_Ico, sub_zero]

def nonblockingScoreCell (x y : ℝ) : Set (ℝ × ℝ) :=
  (Set.Iio x ×ˢ Set.Iio y)ᶜ

theorem unitScorePairLaw_nonblockingScoreCell (x y : ℝ) :
    aP (nonblockingScoreCell x y) =
      1 - aD (Set.Iio x) * aD (Set.Iio y) := by
  rw [nonblockingScoreCell, measure_compl (measurableSet_Iio.prod measurableSet_Iio)
    (measure_ne_top _ _), measure_univ, aP, Measure.prod_prod]

theorem unitScorePairLaw_nonblockingScoreCell_of_mem_Icc {x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    aP (nonblockingScoreCell x y) = ENNReal.ofReal (1 - x * y) := by
  rw [unitScorePairLaw_nonblockingScoreCell, unitScoreLaw_Iio_of_mem_Icc hx,
    unitScoreLaw_Iio_of_mem_Icc hy, ← ENNReal.ofReal_mul hx.1, ENNReal.ofReal_sub _]
  · rw [ENNReal.ofReal_one]
  · exact mul_nonneg hx.1 hy.1

def offDiagonalNonblocking {n : ℕ} (d : aQ n) :
    Set (OffDiagonalScorePairs n) :=
  Set.univ.pi fun q ↦
    nonblockingScoreCell (aK d q.val.1).1 (aK d q.val.2).2

theorem offDiagonalScoreLaw_nonblocking {n : ℕ} (d : aQ n) :
    offDiagonalScoreLaw n (offDiagonalNonblocking d) =
      ∏ q : {q : aF n // q.1 ≠ q.2},
        aP
          (nonblockingScoreCell (aK d q.val.1).1 (aK d q.val.2).2) :=
  Measure.pi_pi _ _

theorem offDiagonalScoreLaw_nonblocking_of_mem_Icc {n : ℕ} (d : aQ n)
    (hd : ∀ i, (aK d i).1 ∈ Set.Icc 0 1 ∧
      (aK d i).2 ∈ Set.Icc 0 1) :
    offDiagonalScoreLaw n (offDiagonalNonblocking d) =
      ∏ q : {q : aF n // q.1 ≠ q.2},
        ENNReal.ofReal (1 - (aK d q.val.1).1 * (aK d q.val.2).2) := by
  rw [offDiagonalScoreLaw_nonblocking]
  exact Finset.prod_congr rfl fun q _ ↦
    unitScorePairLaw_nonblockingScoreCell_of_mem_Icc (hd q.val.1).1 (hd q.val.2).2

theorem isScoreStable_iff_splitScorePairs {n : ℕ} (μ : Matching n) (x : aJ n) :
    aE x μ ↔ (aR μ x).2 ∈
      offDiagonalNonblocking (aR μ x).1 := by
  constructor
  · intro h q _
    simp only [nonblockingScoreCell, Set.mem_compl_iff, Set.mem_prod, Set.mem_Iio,
      splitScorePairs_offDiagonal_apply, diagonalPairAt_splitScorePairs]
    exact fun ⟨hm, hw⟩ ↦ h q.val.1 (μ q.val.2)
      ⟨μ.injective.ne q.property, hm, by simpa only [Equiv.symm_apply_apply] using hw⟩
  · intro h i w hw
    let j := μ.symm w
    have hj : μ j = w := μ.apply_symm_apply w
    have hij : i ≠ j := fun he ↦ hw.1 ((congrArg μ he).trans hj)
    have hcell := h (i := ⟨(i,j), hij⟩) (Set.mem_univ _)
    simp only [nonblockingScoreCell, Set.mem_compl_iff, Set.mem_prod, Set.mem_Iio,
      splitScorePairs_offDiagonal_apply, diagonalPairAt_splitScorePairs] at hcell
    apply hcell
    exact ⟨by simpa only [hj] using hw.2.1, by simpa only [hj] using hw.2.2⟩

private def diagonalIndexEquiv (n : ℕ) :
    {q : aF n // q.1 = q.2} ≃ Fin n where
  toFun q := q.val.1
  invFun i := ⟨(i,i), rfl⟩
  left_inv q := Subtype.ext (Prod.ext rfl q.property)
  right_inv _ := rfl

theorem measurePreserving_diagonalScoreVectors (n : ℕ) :
    MeasurePreserving (fun d : aQ n ↦
      ((fun i ↦ (aK d i).1), (fun i ↦ (aK d i).2)))
      (diagonalScoreLaw n)
      ((Measure.pi fun _ : Fin n ↦ aD).prod
        (Measure.pi fun _ : Fin n ↦ aD)) := by
  exact (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ ↦ aD) (fun _ ↦ aD)).comp
    (measurePreserving_piCongrLeft (fun _ ↦ aP) (diagonalIndexEquiv n))

theorem ae_diagonalPairAt_mem_Icc (n : ℕ) :
    ∀ᵐ d ∂diagonalScoreLaw n, ∀ i, (aK d i).1 ∈ Set.Icc 0 1 ∧
      (aK d i).2 ∈ Set.Icc 0 1 := by
  have hu : ∀ᵐ t ∂aD, t ∈ Set.Icc 0 1 := ae_restrict_mem measurableSet_Icc
  have hp : ∀ᵐ z ∂aP, z.1 ∈ Set.Icc 0 1 ∧ z.2 ∈ Set.Icc 0 1 :=
    ((Measure.quasiMeasurePreserving_fst (μ := aD)
      (ν := aD)).ae hu).and
      ((Measure.quasiMeasurePreserving_snd (μ := aD)
        (ν := aD)).ae hu)
  exact ae_all_iff.2 fun i ↦ (Measure.tendsto_eval_ae_ae
    (μ := fun _ : {q : aF n // q.1 = q.2} ↦ aP)
    (i := ⟨(i,i), rfl⟩)).eventually hp

theorem continuousScoreLaw_stable_and_diagonal {n : ℕ} (μ : Matching n)
    {C : Set (aQ n)} (hC : MeasurableSet C) :
    aC n {x | aE x μ ∧ (aR μ x).1 ∈ C} =
      ∫⁻ d, C.indicator (fun d ↦ offDiagonalScoreLaw n (offDiagonalNonblocking d)) d
        ∂diagonalScoreLaw n := by
  let E : Set (aQ n × OffDiagonalScorePairs n) :=
    {z | z.1 ∈ C ∧ z.2 ∈ offDiagonalNonblocking z.1}
  have hE_pre : E = (aR μ).symm ⁻¹'
      {x | aE x μ ∧ (aR μ x).1 ∈ C} := by
    ext z
    have h := isScoreStable_iff_splitScorePairs μ ((aR μ).symm z)
    simpa [E, and_comm] using
      (and_congr_right fun _ : z.1 ∈ C ↦ h.symm)
  have hE : MeasurableSet E := hE_pre ▸
    (((measurableSet_isScoreStable μ).inter
      ((measurable_fst.comp (aR μ).measurable) hC)).preimage
      (aR μ).symm.measurable)
  calc
    _ = (aC n) ((aR μ) ⁻¹' E) := by
      congr 1
      ext x
      simp [E, ← isScoreStable_iff_splitScorePairs, and_comm]
    _ = (diagonalScoreLaw n).prod (offDiagonalScoreLaw n) E :=
      (measurePreserving_splitScorePairs μ).measure_preimage hE.nullMeasurableSet
    _ = _ := by
      rw [Measure.prod_apply hE]
      refine lintegral_congr fun d ↦ ?_
      by_cases hd : d ∈ C
      · rw [Set.indicator_of_mem hd]
        congr 1
        ext v
        simp [E, hd]
      · rw [Set.indicator_of_notMem hd]
        have hempty : Prod.mk d ⁻¹' E = ∅ := by
          ext v
          simp [E, hd]
        rw [hempty, measure_empty]

theorem continuousScoreLaw_stable_and_diagonal_prod {n : ℕ} (μ : Matching n)
    {C : Set (aQ n)} (hC : MeasurableSet C) :
    aC n {x | aE x μ ∧ (aR μ x).1 ∈ C} =
      ∫⁻ d, C.indicator (fun d ↦ ∏ q : {q : aF n // q.1 ≠ q.2},
        ENNReal.ofReal (1 - (aK d q.val.1).1 * (aK d q.val.2).2)) d
        ∂diagonalScoreLaw n := by
  rw [continuousScoreLaw_stable_and_diagonal μ hC]
  apply lintegral_congr_ae
  filter_upwards [ae_diagonalPairAt_mem_Icc n] with d hd
  by_cases hc : d ∈ C
  · simpa only [Set.indicator_of_mem hc] using offDiagonalScoreLaw_nonblocking_of_mem_Icc d hd
  · simp only [Set.indicator_of_notMem hc]

noncomputable def stableScoreRowLaw {n : ℕ} (d : aQ n) (i : Fin n) :
    Measure ({j : Fin n // i ≠ j} → ℝ × ℝ) :=
  Measure.pi fun j ↦ aP.restrict
    (nonblockingScoreCell (aK d i).1 (aK d j.val).2)

instance {n : ℕ} (d : aQ n) (i : Fin n) :
    IsFiniteMeasure (stableScoreRowLaw d i) :=
  inferInstanceAs (IsFiniteMeasure (Measure.pi fun j : {j : Fin n // i ≠ j} ↦
    aP.restrict
      (nonblockingScoreCell (aK d i).1 (aK d j.val).2)))

end LennonPittelFormalization

end

section

open Filter MeasureTheory ProbabilityTheory Set StableMarriage

open scoped BigOperators ENNReal Topology

namespace LennonPittelFormalization

noncomputable def aH (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ aD

instance (n : ℕ) : IsProbabilityMeasure (aH n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ aD))

theorem spouseVectorLaw_eq_restrict_volume (n : ℕ) :
    aH n =
      (volume : Measure (Fin n → ℝ)).restrict (univ.pi fun _ ↦ Icc (0 : ℝ) 1) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  rfl

theorem spouseVectorLaw_le_volume (n : ℕ) :
    aH n ≤ (volume : Measure (Fin n → ℝ)) := by
  rw [spouseVectorLaw_eq_restrict_volume]
  exact Measure.restrict_le_self

def aG {n : ℕ} (μ : Matching n) (x : aJ n) : Fin n → ℝ :=
  fun j ↦ femaleSpouseScore x μ (μ j)

noncomputable def aB {n : ℕ} (y : Fin n → ℝ) : ℝ≥0∞ :=
  ∏ i : Fin n, ENNReal.ofReal (aS (Finset.univ.erase i) y 0 1)

theorem measurable_femaleSpouseStabilityDensity (n : ℕ) :
    Measurable (@aB n) := by
  unfold aB
  refine Finset.measurable_prod _ fun i _ ↦ Measurable.ennreal_ofReal ?_
  have h : Measurable (fun z : (Fin n → ℝ) × ℝ ↦
      aO (Finset.univ.erase i) z.1 z.2) := by
    unfold aO
    refine Finset.measurable_prod _ fun j _ ↦ measurable_const.sub ?_
    exact measurable_snd.mul ((measurable_pi_apply j).comp measurable_fst)
  convert (h.stronglyMeasurable.integral_prod_right' (ν := aD)).measurable using 1
  funext y
  rw [aD, aS, intervalIntegral.integral_of_le (by norm_num)]
  exact integral_Icc_eq_integral_Ioc.symm

private def spouseVectors {n : ℕ} (d : aQ n) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i ↦ (aK d i).1, fun i ↦ (aK d i).2)

noncomputable def spouseStabilityKernel {n : ℕ}
    (x y : Fin n → ℝ) : ℝ≥0∞ :=
  ∏ i : Fin n, ENNReal.ofReal (aO (Finset.univ.erase i) y (x i))

private theorem measurable_spouseStabilityKernel (n : ℕ) :
    Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ spouseStabilityKernel z.1 z.2) := by
  unfold spouseStabilityKernel aO
  refine Finset.measurable_prod _ fun i _ ↦ Measurable.ennreal_ofReal ?_
  refine Finset.measurable_prod _ fun j _ ↦ measurable_const.sub ?_
  exact ((measurable_pi_apply i).comp measurable_fst).mul
    ((measurable_pi_apply j).comp measurable_snd)

private theorem ae_spouseVectorLaw_mem_Icc (n : ℕ) :
    ∀ᵐ y ∂aH n, ∀ j, y j ∈ Icc (0 : ℝ) 1 :=
  ae_all_iff.2 fun j ↦
    let h := measurePreserving_eval (fun _ : Fin n ↦ aD) j
    h.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)

private def offDiagonalSigmaEquiv (n : ℕ) :
    {q : aF n // q.1 ≠ q.2} ≃ (i : Fin n) × {j : Fin n // i ≠ j} where
  toFun q := ⟨q.val.1, ⟨q.val.2, q.property⟩⟩
  invFun q := ⟨(q.1,q.2.val),q.2.property⟩
  left_inv q := by cases q; rfl
  right_inv q := by cases q; rfl

private theorem spouseStabilityKernel_eq {n : ℕ} {x y : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) (hy : ∀ j, y j ∈ Icc (0 : ℝ) 1) :
    spouseStabilityKernel x y = ∏ q : {q : aF n // q.1 ≠ q.2},
      ENNReal.ofReal (1 - x q.val.1 * y q.val.2) := by
  classical
  unfold spouseStabilityKernel aO
  trans ∏ i : Fin n, ∏ j : {j : Fin n // i ≠ j}, ENNReal.ofReal (1 - x i * y j.val)
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_prod_of_nonneg]
    · exact Finset.prod_subtype _ (by simp [ne_comm])
        (fun j ↦ ENNReal.ofReal (1 - x i * y j))
    · intro j _
      exact sub_nonneg.mpr
        ((mul_le_mul_of_nonneg_right (hx i).2 (hy j).1).trans (by simpa using (hy j).2))
  · rw [← Fintype.prod_sigma']
    exact Fintype.prod_equiv (offDiagonalSigmaEquiv n).symm _ _ fun _ ↦ rfl

theorem lintegral_scoreRowKernel_unitScoreLaw {n : ℕ} (J : Finset (Fin n))
    (y : Fin n → ℝ) (hy : ∀ j, y j ∈ Icc (0 : ℝ) 1) :
    (∫⁻ x, ENNReal.ofReal (aO J y x) ∂aD) =
      ENNReal.ofReal (aS J y 0 1) := by
  have hint : Integrable (aO J y) aD :=
    (continuous_scoreRowKernel J y).integrableOn_Icc
  have hnn : 0 ≤ᵐ[aD] aO J y := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc :
      MeasurableSet (Icc (0 : ℝ) 1))] with x hx
    unfold aO
    exact Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_right hx.2 (hy j).1).trans (by simpa using (hy j).2))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [aD, aS, intervalIntegral.integral_of_le (by norm_num)]
  exact integral_Icc_eq_integral_Ioc

private theorem lintegral_spouseStabilityKernel {n : ℕ} (y : Fin n → ℝ)
    (hy : ∀ j, y j ∈ Icc (0 : ℝ) 1) :
    (∫⁻ x, spouseStabilityKernel x y ∂aH n) = aB y := by
  let f (i : Fin n) (x : ℝ) := ENNReal.ofReal (aO (Finset.univ.erase i) y x)
  have hf (i : Fin n) : Measurable (f i) :=
    (continuous_scoreRowKernel _ _).measurable.ennreal_ofReal
  have hi := iIndepFun_pi (μ := fun _ : Fin n ↦ aD)
    (X := f) (fun i ↦ (hf i).aemeasurable)
  calc
    _ = ∏ i : Fin n, ∫⁻ x, f i (x i) ∂aH n :=
      lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hi
        (fun i ↦ (hf i).comp (measurable_pi_apply i))
    _ = _ := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact ((measurePreserving_eval (fun _ : Fin n ↦ aD) i).lintegral_comp
        (hf i)).trans (lintegral_scoreRowKernel_unitScoreLaw _ y hy)

theorem femaleSpouseStabilityDensity_le_one {n : ℕ} (y : Fin n → ℝ)
    (hy : ∀ j, y j ∈ Icc (0 : ℝ) 1) :
    aB y ≤ 1 := by
  rw [← lintegral_spouseStabilityKernel y hy]
  have hone : (∫⁻ _x, 1 ∂aH n) = 1 := by simp
  rw [← hone]
  apply lintegral_mono_ae
  filter_upwards [ae_spouseVectorLaw_mem_Icc n] with x hx
  rw [spouseStabilityKernel_eq hx hy]
  calc
    _ ≤ ∏ _q : {q : aF n // q.1 ≠ q.2}, (1 : ℝ≥0∞) := by
      refine Finset.prod_le_prod' fun q _ ↦ ?_
      rw [ENNReal.ofReal_le_one]
      exact sub_le_self _ (mul_nonneg (hx q.val.1).1 (hy q.val.2).1)
    _ = _ := Finset.prod_const_one

theorem continuousScoreLaw_stable_and_spouseVectors {n : ℕ} (μ : Matching n)
    {B : Set ((Fin n → ℝ) × (Fin n → ℝ))} (hB : MeasurableSet B) :
    aC n
        {x | aE x μ ∧
          ((fun i ↦ maleSpouseScore x μ i), aG μ x) ∈ B} =
      ∫⁻ z, B.indicator (fun z ↦ spouseStabilityKernel z.1 z.2) z
        ∂((aH n).prod (aH n)) := by
  have hv : MeasurePreserving (@spouseVectors n) (diagonalScoreLaw n)
      ((aH n).prod (aH n)) :=
    measurePreserving_diagonalScoreVectors n
  have hvec (x : aJ n) : spouseVectors (aR μ x).1 =
      ((fun i ↦ maleSpouseScore x μ i), aG μ x) := by
    apply Prod.ext <;> funext i
    · simp only [spouseVectors, diagonalPairAt_splitScorePairs, maleSpouseScore]
    · simp only [spouseVectors, diagonalPairAt_splitScorePairs, aG,
        femaleSpouseScore, Equiv.symm_apply_apply]
  have hcut : MeasurableSet (spouseVectors ⁻¹' B) := hB.preimage hv.measurable
  have he : {x | aE x μ ∧
      ((fun i ↦ maleSpouseScore x μ i), aG μ x) ∈ B} =
      {x | aE x μ ∧ (aR μ x).1 ∈ spouseVectors ⁻¹' B} := by
    ext x
    simp [hvec]
  rw [he, continuousScoreLaw_stable_and_diagonal_prod μ hcut,
    ← hv.lintegral_comp ((measurable_spouseStabilityKernel n).indicator hB)]
  apply lintegral_congr_ae
  filter_upwards [ae_diagonalPairAt_mem_Icc n] with d hd
  by_cases h : spouseVectors d ∈ B
  · rw [indicator_of_mem (show d ∈ spouseVectors ⁻¹' B from h), indicator_of_mem h]
    exact (spouseStabilityKernel_eq (fun i ↦ (hd i).1) (fun i ↦ (hd i).2)).symm
  · rw [indicator_of_notMem (show d ∉ spouseVectors ⁻¹' B from h), indicator_of_notMem h]

theorem continuousScoreLaw_stable_and_femaleSpouse {n : ℕ} (μ : Matching n)
    {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) :
    aC n {x | aE x μ ∧ aG μ x ∈ B} =
      ∫⁻ y in B, aB y ∂aH n := by
  rw [show {x | aE x μ ∧ aG μ x ∈ B} =
    {x | aE x μ ∧
      ((fun i ↦ maleSpouseScore x μ i), aG μ x) ∈ Prod.snd ⁻¹' B} from rfl,
    continuousScoreLaw_stable_and_spouseVectors μ (hB.preimage measurable_snd),
    lintegral_prod_symm' _ ((measurable_spouseStabilityKernel n).indicator
      (hB.preimage measurable_snd)), ← lintegral_indicator hB]
  apply lintegral_congr_ae
  filter_upwards [ae_spouseVectorLaw_mem_Icc n] with y hy
  by_cases h : y ∈ B
  · rw [indicator_of_mem h, ← lintegral_spouseStabilityKernel y hy]
    exact lintegral_congr fun x ↦ indicator_of_mem h _
  · rw [indicator_of_notMem h, ← lintegral_zero]
    exact lintegral_congr fun x ↦ indicator_of_notMem h _

theorem femaleSpouseTotal_eq_sum_byHusband {n : ℕ} (μ : Matching n) (x : aJ n) :
    femaleSpouseTotal x μ = ∑ j, aG μ x j :=
  (Equiv.sum_comp μ (femaleSpouseScore x μ)).symm

theorem sum_measure_scoreStable_eq_expected (n : ℕ) :
    (∑ μ : Matching n, aC n {x | aE x μ}) =
      ENNReal.ofReal (expectedNumStableMatchings n) := by
  have hf (μ : Matching n) :
      Measurable ({x | aE x μ}.indicator (1 : aJ n → ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_isScoreStable μ)
  calc
    _ = ∑ μ : Matching n, ∫⁻ x, {x | aE x μ}.indicator 1 x ∂aC n := by
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [lintegral_indicator_one (measurableSet_isScoreStable μ)]
    _ = ∫⁻ x, ∑ μ : Matching n, {x | aE x μ}.indicator 1 x ∂aC n :=
      (lintegral_finsetSum _ fun μ _ ↦ hf μ).symm
    _ = ∫⁻ x, ∑ μ : Matching n, (scoreMarkEvent n).indicator 1 (x, μ)
        ∂aC n := by
      refine lintegral_congr fun x ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
      by_cases h : aE x μ <;> simp [scoreMarkEvent, h]
    _ = _ := by
      have hm : Measurable (1 : aJ n × Matching n → ℝ≥0∞) :=
        measurable_const
      simpa using (continuous_mark_counting_identity n hm).symm

end LennonPittelFormalization

end

section

open Filter MeasureTheory Set StableMarriage

open scoped ENNReal BigOperators Topology

namespace LennonPittelFormalization

def aA {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∑ i, y i

end LennonPittelFormalization

end

section

open Filter MeasureTheory Set StableMarriage

open scoped BigOperators ENNReal Topology

namespace LennonPittelFormalization

def pittelScoreCube (n : ℕ) : Set (Fin n → ℝ) :=
  univ.pi fun _ ↦ Icc (0 : ℝ) 1

theorem measurableSet_pittelScoreCube (n : ℕ) : MeasurableSet (pittelScoreCube n) :=
  (measurableSet_pi countable_univ).2 (Or.inl fun _ _ ↦ measurableSet_Icc)

noncomputable def pittelDensity (n : ℕ) : (Fin n → ℝ) → ℝ≥0∞ :=
  (pittelScoreCube n).indicator aB

theorem measurable_pittelDensity (n : ℕ) : Measurable (pittelDensity n) :=
  (measurable_femaleSpouseStabilityDensity n).indicator (measurableSet_pittelScoreCube n)

theorem pittelDensity_eq_ofReal_prod {n : ℕ} {y : Fin n → ℝ}
    (hy : ∀ j, y j ∈ Icc (0 : ℝ) 1) :
    pittelDensity n y =
      ENNReal.ofReal (∏ i, aS (Finset.univ.erase i) y 0 1) := by
  rw [pittelDensity, indicator_of_mem (show y ∈ pittelScoreCube n from fun j _ ↦ hy j)]
  unfold aB
  symm
  apply ENNReal.ofReal_prod_of_nonneg
  intro i _
  unfold aS
  refine intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦ ?_
  unfold aO
  exact Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (calc
    x * y j ≤ 1 * y j := mul_le_mul_of_nonneg_right hx.2 (hy j).1
    _ ≤ 1 := by simpa only [one_mul] using (hy j).2)

theorem pittelDensity_le_inv_pow {n : ℕ} {y : Fin n → ℝ} (hs : 2 ≤ aA y) :
    pittelDensity n y ≤ ENNReal.ofReal (Real.exp 2 / aA y ^ n) := by
  by_cases hy : y ∈ pittelScoreCube n
  · have hcube (i : Fin n) : y i ∈ Icc (0 : ℝ) 1 := hy i (mem_univ i)
    rw [pittelDensity_eq_ofReal_prod hcube]
    apply ENNReal.ofReal_le_ofReal
    simpa only [aA, Fintype.card_fin] using
      scoreRowMass_prod_le_inv_pow y hcube hs
  · simp [pittelDensity, indicator_of_notMem hy]

theorem pittelDensity_eq_zero_of_size_lt {n : ℕ} {y : Fin n → ℝ}
    (hy : (n : ℝ) < aA y) : pittelDensity n y = 0 := by
  refine indicator_of_notMem (fun h ↦ hy.not_ge ?_) _
  calc
    aA y ≤ ∑ _ : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ (h i (mem_univ i)).2
    _ = (n : ℝ) := by simp

theorem sum_measure_scoreStable_and_femaleSpouse_eq_pittelDensity {n : ℕ}
    {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) :
    (∑ μ : Matching n, aC n
      {x | aE x μ ∧ aG μ x ∈ B}) =
      (n.factorial : ℝ≥0∞) * (∫⁻ y in B, pittelDensity n y) := by
  simp_rw [continuousScoreLaw_stable_and_femaleSpouse _ hB]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [spouseVectorLaw_eq_restrict_volume, Measure.restrict_restrict hB]
  change (n.factorial : ℝ≥0∞) *
    (∫⁻ y in B ∩ pittelScoreCube n, aB y) = _
  unfold pittelDensity
  rw [setLIntegral_indicator (measurableSet_pittelScoreCube n),
    inter_comm B (pittelScoreCube n)]

theorem lintegral_Ioc_inv_of_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ s in Ioc a b, ENNReal.ofReal s⁻¹) = ENNReal.ofReal (Real.log (b / a)) := by
  have hi : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume a b :=
    (continuousOn_id.inv₀ fun _ hs ↦
      (ha.trans_le ((uIcc_of_le hab ▸ hs).1)).ne').intervalIntegrable
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi),
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using
    inv_nonneg.mpr (ha.trans hs.1).le

end LennonPittelFormalization

end

section

open MeasureTheory Set

open scoped ENNReal BigOperators

namespace LennonPittelFormalization

noncomputable def aT {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i / (∑ j, x j)

theorem measurable_spouseAngle (n : ℕ) : Measurable (@aT n) :=
  measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i).div
    (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)

noncomputable def aI (n : ℕ) : Measure (Fin n → ℝ) :=
  (n.factorial : ℝ≥0∞) • Measure.map aT (volume.restrict (aN n 1))

theorem isProbabilityMeasure_spouseAngularLaw (n : ℕ) :
    IsProbabilityMeasure (aI n) := by
  refine ⟨?_⟩
  rw [aI, Measure.smul_apply, Measure.map_apply (measurable_spouseAngle n)
    MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
    volume_scoreSimplex n zero_le_one]
  have hf : (n.factorial : ℝ≥0∞) ≠ 0 := by positivity
  rw [one_pow, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast,
    smul_eq_mul, ENNReal.mul_inv_cancel hf (by simp)]

instance (n : ℕ) : IsProbabilityMeasure (aI n) :=
  isProbabilityMeasure_spouseAngularLaw n

noncomputable def aL (n : ℕ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun s ↦ ENNReal.ofReal (s ^ (n - 1) / ((n - 1).factorial : ℝ)))

instance (n : ℕ) : SigmaFinite (aL n) := by
  unfold aL
  infer_instance

private theorem measurable_spouseTotal (n : ℕ) :
    Measurable (fun x : Fin n → ℝ ↦ ∑ i, x i) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i

private theorem measurableSet_spouseOrthant (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)

theorem ae_spouseAngularLaw {n : ℕ} (hn : 0 < n) :
    ∀ᵐ w ∂(aI n), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := by
  have hs0 : volume (aN n 0) = 0 := by
    rw [volume_scoreSimplex n le_rfl, zero_pow hn.ne', zero_div, ENNReal.ofReal_zero]
  have hu := ae_restrict_mem (μ := (volume : Measure (Fin n → ℝ)))
    (measurableSet_scoreSimplex n 1)
  have hz : ∀ᵐ x ∂((volume : Measure (Fin n → ℝ)).restrict (aN n 1)),
      x ∉ aN n 0 := by
    rw [ae_iff]
    change (volume.restrict (aN n 1)) {x | ¬ x ∉ aN n 0} = 0
    simp only [not_not, ofPred_mem_eq]
    rw [Measure.restrict_apply (measurableSet_scoreSimplex n 0)]
    exact le_antisymm ((measure_mono inter_subset_left).trans_eq hs0) zero_le
  rw [aI]
  apply Measure.ae_smul_measure
  rw [ae_map_iff (measurable_spouseAngle n).aemeasurable
    (show MeasurableSet {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} from
      (measurableSet_spouseOrthant n).inter
        (measurableSet_eq_fun (measurable_spouseTotal n) measurable_const))]
  · filter_upwards [hu, hz] with x hx hx0
    have hsum : 0 < ∑ i, x i := lt_of_not_ge fun h ↦ hx0 ⟨hx.1, h⟩
    exact ⟨fun i ↦ div_nonneg (hx.1 i) hsum.le, by
      simp only [aT, ← Finset.sum_div, div_self hsum.ne']⟩

theorem volume_preimage_spouseScale (n : ℕ) {c : ℝ} (hc : 0 < c)
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    volume ((fun (x : Fin n → ℝ) i ↦ c⁻¹ * x i) ⁻¹' s) =
      ENNReal.ofReal (c ^ n) * volume s := by
  let M := Matrix.diagonal (fun _ : Fin n ↦ c⁻¹)
  have hdet : Matrix.det M = (c⁻¹) ^ n := by simp [M]
  have hm : Matrix.det M ≠ 0 := by rw [hdet]; positivity
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi hm
  have heq : ⇑(Matrix.toLin' M) = fun x i ↦ c⁻¹ * x i := by
    funext x i
    simp [M, Matrix.diagonal_toLin', LinearMap.smul_apply]
  rw [heq, hdet, ← inv_pow, inv_inv, abs_of_nonneg (by positivity)] at h
  rw [← smul_eq_mul, ← Measure.smul_apply, ← h, Measure.map_apply (by fun_prop) hs]

theorem spouseRadialLaw_Iic {n : ℕ} (hn : 0 < n) (u : ℝ) :
    aL n (Iic u) = ENNReal.ofReal ((max u 0) ^ n / (n.factorial : ℝ)) := by
  rw [aL, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have heq : Iic u ∩ Ioi (0 : ℝ) = Ioc 0 u := by ext; simp [and_comm]
  rw [heq]
  by_cases hu : 0 < u
  · rw [max_eq_left hu.le]
    let f : ℝ → ℝ := fun s ↦ s ^ (n - 1) / ((n - 1).factorial : ℝ)
    have hf : Continuous f := by fun_prop
    change (∫⁻ s in Ioc 0 u, ENNReal.ofReal (f s)) = _
    rw [← ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
    · rw [← intervalIntegral.integral_of_le hu.le]
      congr 1
      unfold f
      have hpred : n - 1 + 1 = n := Nat.sub_add_cancel hn
      rw [intervalIntegral.integral_div, integral_pow, hpred, zero_pow hn.ne', sub_zero]
      have hfac : n.factorial = n * (n - 1).factorial := by
        nth_rw 1 [← hpred]
        rw [Nat.factorial_succ, hpred]
      rw [hfac, Nat.cast_mul, div_div]
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast hpred
      rw [hcast]
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        exact div_nonneg (pow_nonneg hs.1.le _) (Nat.cast_nonneg _)
  · have hu' : u ≤ 0 := le_of_not_gt hu
    simp [Ioc_eq_empty_of_le hu', max_eq_right hu', zero_pow hn.ne']

private def angularSector (n : ℕ) (u : ℝ) (t : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  aN n u ∩ aT ⁻¹' t

private theorem measurableSet_angularSector {n : ℕ} (u : ℝ) {t : Set (Fin n → ℝ)}
    (ht : MeasurableSet t) : MeasurableSet (angularSector n u t) :=
  (measurableSet_scoreSimplex n u).inter (ht.preimage (measurable_spouseAngle n))

private theorem spouseAngle_scale {n : ℕ} (x : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) :
    aT (fun i ↦ c * x i) = aT x := by
  funext i
  simp only [aT, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc

private theorem volume_angularSector {n : ℕ} (u : ℝ) (hu : 0 < u)
    {t : Set (Fin n → ℝ)} (ht : MeasurableSet t) :
    volume (angularSector n u t) =
      ENNReal.ofReal (u ^ n) * volume (angularSector n 1 t) := by
  rw [← volume_preimage_spouseScale n hu (measurableSet_angularSector 1 ht)]
  congr 1
  ext x
  simp only [angularSector, mem_inter_iff, mem_preimage,
    spouseAngle_scale x (inv_ne_zero hu.ne')]
  have hmul : ∀ z : ℝ, u⁻¹ * z ≤ 1 ↔ z ≤ u := fun z ↦ by
    rw [inv_mul_eq_div, div_le_iff₀ hu, one_mul]
  simp only [aN, mem_ofPred_eq, ← Finset.mul_sum, hmul]
  have hsign : ∀ z : ℝ, 0 ≤ u⁻¹ * z ↔ 0 ≤ z := fun z ↦
    (mul_nonneg_iff_of_pos_left (inv_pos.mpr hu))
  simp only [hsign]

private theorem spouseAngularLaw_apply {n : ℕ} {t : Set (Fin n → ℝ)} (ht : MeasurableSet t) :
    aI n t = (n.factorial : ℝ≥0∞) * volume (angularSector n 1 t) := by
  rw [aI, Measure.smul_apply, Measure.map_apply (measurable_spouseAngle n) ht,
    Measure.restrict_apply (ht.preimage (measurable_spouseAngle n))]
  simp only [smul_eq_mul, angularSector, inter_comm]

private theorem volume_angularSector_eq_mul {n : ℕ} (hn : 0 < n) (u : ℝ)
    {t : Set (Fin n → ℝ)} (ht : MeasurableSet t) :
    volume (angularSector n u t) = aL n (Iic u) * aI n t := by
  rw [spouseRadialLaw_Iic hn, spouseAngularLaw_apply ht]
  by_cases hu : 0 < u
  · rw [max_eq_left hu.le, volume_angularSector u hu ht, ← mul_assoc]
    congr 1
    have hnR' : (0 : ℝ) < n.factorial := by positivity
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ hnR'.ne']
  · have hu' : u ≤ 0 := le_of_not_gt hu
    have hsub : angularSector n u t ⊆ aN n 0 :=
      fun _ hx ↦ ⟨hx.1.1, hx.1.2.trans hu'⟩
    have h0 : volume (aN n 0) = 0 := by
      rw [volume_scoreSimplex n le_rfl, zero_pow hn.ne', zero_div, ENNReal.ofReal_zero]
    simp only [max_eq_right hu', zero_pow hn.ne', zero_div, ENNReal.ofReal_zero, zero_mul]
    exact le_antisymm ((measure_mono hsub).trans_eq h0) zero_le

private def angularRay {n : ℕ} (t : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | ∀ i, 0 ≤ x i} ∩ aT ⁻¹' t

private theorem measure_angularRay_radius {n : ℕ} (hn : 0 < n)
    {t : Set (Fin n → ℝ)} (ht : MeasurableSet t) :
    Measure.map (fun x : Fin n → ℝ ↦ ∑ i, x i) (volume.restrict (angularRay t)) =
      aI n t • aL n := by
  let μ := Measure.map (fun x : Fin n → ℝ ↦ ∑ i, x i) (volume.restrict (angularRay t))
  let ν := aI n t • aL n
  have hμ (u : ℝ) : μ (Iic u) = volume (angularSector n u t) := by
    change (Measure.map (fun x : Fin n → ℝ ↦ ∑ i, x i)
      (volume.restrict (angularRay t))) (Iic u) = _
    rw [Measure.map_apply (measurable_spouseTotal n) measurableSet_Iic,
      Measure.restrict_apply (measurableSet_Iic.preimage (measurable_spouseTotal n))]
    congr 1
    ext x
    simp only [angularRay, angularSector, aN, mem_inter_iff, mem_preimage,
      mem_Iic, mem_ofPred_eq]
    tauto
  have hcdf (u : ℝ) : μ (Iic u) = ν (Iic u) := by
    change μ (Iic u) = (aI n t • aL n) (Iic u)
    rw [hμ, volume_angularSector_eq_mul hn u ht, Measure.smul_apply, smul_eq_mul, mul_comm]
  have hfin (u : ℝ) : μ (Iic u) ≠ ∞ := by
    rw [hμ]
    exact ne_top_of_le_ne_top (by rw [volume_scoreSimplex n (le_max_right u 0)]; simp)
      (measure_mono fun x hx ↦ ⟨hx.1.1, hx.1.2.trans (le_max_left u 0)⟩ :
        volume (angularSector n u t) ≤ volume (aN n (max u 0)))
  apply Measure.ext_of_Ioc' μ ν
  · intro a b _
    exact ne_top_of_le_ne_top (hfin b) (measure_mono fun _ hx ↦ hx.2)
  · intro a b hab
    have hν (u : ℝ) : ν (Iic u) ≠ ∞ := hcdf u ▸ hfin u
    rw [← show Iic b \ Iic a = Ioc a b by ext x; simp [and_comm],
      measure_sdiff (Iic_subset_Iic.mpr hab.le)
      measurableSet_Iic.nullMeasurableSet (hfin a),
      measure_sdiff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic.nullMeasurableSet (hν a),
      hcdf a, hcdf b]

private theorem measure_map_spouseRadialAngular {n : ℕ} (hn : 0 < n) :
    Measure.map (fun x : Fin n → ℝ ↦ (∑ i, x i, aT x))
      (volume.restrict {x : Fin n → ℝ | ∀ i, 0 ≤ x i}) =
      (aL n).prod (aI n) := by
  symm
  apply Measure.prod_eq
  intro s t hs ht
  have hmeas : Measurable (fun x : Fin n → ℝ ↦ (∑ i, x i, aT x)) :=
    (measurable_spouseTotal n).prodMk (measurable_spouseAngle n)
  rw [Measure.map_apply hmeas (hs.prod ht), Measure.restrict_apply ((hs.prod ht).preimage hmeas)]
  rw [← mul_comm, ← smul_eq_mul, ← Measure.smul_apply, ← measure_angularRay_radius hn ht,
    Measure.map_apply (measurable_spouseTotal n) hs,
    Measure.restrict_apply (hs.preimage (measurable_spouseTotal n))]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_prod, mem_ofPred_eq, angularRay]
  tauto

theorem lintegral_spouseRadialAngular {n : ℕ} (hn : 0 < n)
    {f : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂(volume.restrict {x | ∀ i, 0 ≤ x i})) =
      ∫⁻ s, ∫⁻ w, f (fun i ↦ s * w i) ∂(aI n) ∂(aL n) := by
  let decode : ℝ × (Fin n → ℝ) → (Fin n → ℝ) := fun p i ↦ p.1 * p.2 i
  have hdecode : Measurable decode := by unfold decode; fun_prop
  have hpair : Measurable (fun x : Fin n → ℝ ↦ (∑ i, x i, aT x)) :=
    (measurable_spouseTotal n).prodMk (measurable_spouseAngle n)
  rw [← lintegral_prod (fun p ↦ f (decode p)) (hf.comp hdecode).aemeasurable,
    ← measure_map_spouseRadialAngular hn]
  change _ = ∫⁻ z, (f ∘ decode) z ∂(Measure.map (fun x : Fin n → ℝ ↦
    (∑ i, x i, aT x)) (volume.restrict {x | ∀ i, 0 ≤ x i}))
  rw [lintegral_map (hf.comp hdecode) hpair]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Fin n → ℝ)))
    (measurableSet_spouseOrthant n)] with x hx
  congr 1
  funext i
  change x i = (∑ j, x j) * (x i / ∑ j, x j)
  by_cases h : (∑ j, x j) = 0
  · have hle : x i ≤ ∑ j, x j :=
      Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_univ i)
    rw [h, zero_mul]
    exact le_antisymm (h ▸ hle) (hx i)
  · field_simp

end LennonPittelFormalization

end

section

open MeasureTheory Set StableMarriage

open scoped BigOperators ENNReal

namespace LennonPittelFormalization

private theorem factorial_mul_radial_inv_power {n : ℕ} (hn : 0 < n)
    {l u C : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hC : 0 ≤ C) :
    (n.factorial : ℝ≥0∞) *
        (∫⁻ s in Icc l u, ENNReal.ofReal (C / s ^ n) ∂aL n) =
      ENNReal.ofReal ((n : ℝ) * C * Real.log (u / l)) := by
  have hd : Measurable (fun s : ℝ ↦
      ENNReal.ofReal (s ^ (n - 1) / ((n - 1).factorial : ℝ))) := by fun_prop
  have hg : Measurable (fun s : ℝ ↦ ENNReal.ofReal (C / s ^ n)) := by fun_prop
  rw [aL, setLIntegral_withDensity_eq_setLIntegral_mul _ hd hg measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (show Icc l u ⊆ Ioi 0 from fun _ hs ↦ hl.trans_le hs.1),
    ← restrict_Ioc_eq_restrict_Icc,
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n.factorial)]
  calc
    _ = ∫⁻ s in Ioc l u, ENNReal.ofReal ((n : ℝ) * C) * ENNReal.ofReal s⁻¹ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc l u))]
        with s hs
      have hs' : 0 < s := hl.trans hs.1
      have hnat := Nat.factorial_succ (n - 1)
      rw [show n - 1 + 1 = n by omega] at hnat
      have hnfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
        exact_mod_cast hnat
      change (n.factorial : ℝ≥0∞) *
          (ENNReal.ofReal (s ^ (n - 1) / ((n - 1).factorial : ℝ)) *
            ENNReal.ofReal (C / s ^ n)) =
        ENNReal.ofReal ((n : ℝ) * C) * ENNReal.ofReal s⁻¹
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hnfac]
      congr 1
      rw [← show n - 1 + 1 = n by omega, pow_succ s (n - 1)]
      field_simp
      simp [mul_comm]
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioc_inv_of_pos hl hlu,
        ← ENNReal.ofReal_mul (by positivity)]

theorem sum_measure_scoreStable_and_femaleSpouseAngle_le {n : ℕ} (hn : 2 ≤ n)
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    (∑ μ : Matching n, aC n
      {x | aE x μ ∧ 2 ≤ femaleSpouseTotal x μ ∧
        aT (aG μ x) ∈ A}) ≤
      ENNReal.ofReal (Real.exp 2 * (n : ℝ) * Real.log n) * aI n A := by
  let B : Set (Fin n → ℝ) := {y | 2 ≤ aA y ∧ aT y ∈ A}
  let Q : Set (Fin n → ℝ) := {y | ∀ i, 0 ≤ y i}
  let R : Set ℝ := Icc 2 (n : ℝ)
  let f := B.indicator (pittelDensity n)
  let g (s : ℝ) := ENNReal.ofReal (Real.exp 2 / s ^ n)
  have hn' : 0 < n := by omega
  have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hB : MeasurableSet B := (measurableSet_le measurable_const
    (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)).inter
      (hA.preimage (measurable_spouseAngle n))
  have hQ : MeasurableSet Q := by
    change MeasurableSet {y : Fin n → ℝ | ∀ i, 0 ≤ y i}
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le measurable_const (measurable_pi_apply i)
  have hf : Measurable f := (measurable_pittelDensity n).indicator hB
  have he (μ : Matching n) :
      {x | aE x μ ∧ 2 ≤ femaleSpouseTotal x μ ∧
        aT (aG μ x) ∈ A} =
      {x | aE x μ ∧ aG μ x ∈ B} := by
    ext x
    change (aE x μ ∧ 2 ≤ femaleSpouseTotal x μ ∧
        aT (aG μ x) ∈ A) ↔
      (aE x μ ∧ 2 ≤ aA (aG μ x) ∧
        aT (aG μ x) ∈ A)
    rw [femaleSpouseTotal_eq_sum_byHusband, aA]
  have horthant : (∫⁻ y, f y) = ∫⁻ y, f y ∂(volume.restrict Q) := by
    rw [← lintegral_indicator hQ]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ Q
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      have hcube : y ∉ pittelScoreCube n := fun hy' ↦ hy fun i ↦ (hy' i (mem_univ i)).1
      have hz : pittelDensity n y = 0 := indicator_of_notMem hcube _
      by_cases hy' : y ∈ B
      · simp only [f, indicator_of_mem hy', hz]
      · exact indicator_of_notMem hy' _
  have hinner (s : ℝ) : (∫⁻ w, f (fun i ↦ s * w i) ∂aI n) ≤
      R.indicator g s * aI n A := by
    by_cases hs : s ∈ R
    · rw [indicator_of_mem hs, ← setLIntegral_const, ← lintegral_indicator hA]
      apply lintegral_mono_ae
      filter_upwards [ae_spouseAngularLaw hn'] with w hw
      have hs0 : 0 < s := (by norm_num : (0 : ℝ) < 2).trans_le hs.1
      have hsum : aA (fun i ↦ s * w i) = s := by
        simp only [aA, ← Finset.mul_sum, hw.2, mul_one]
      have hangle : aT (fun i ↦ s * w i) = w := by
        funext i
        change s * w i / aA (fun j ↦ s * w j) = w i
        rw [hsum, mul_comm s, mul_div_cancel_right₀ _ hs0.ne']
      by_cases hwA : w ∈ A
      · have hmem : (fun i ↦ s * w i) ∈ B := by
          change 2 ≤ aA (fun i ↦ s * w i) ∧
            aT (fun i ↦ s * w i) ∈ A
          rw [hsum, hangle]
          exact ⟨hs.1, hwA⟩
        simp only [f, indicator_of_mem hmem, indicator_of_mem hwA]
        simpa only [g, hsum] using
          (pittelDensity_le_inv_pow (y := fun i ↦ s * w i) (hsum.symm ▸ hs.1))
      · have hmem : (fun i ↦ s * w i) ∉ B := fun h ↦ hwA (hangle ▸ h.2)
        simp only [f, indicator_of_notMem hmem, indicator_of_notMem hwA, le_refl]
    · rw [indicator_of_notMem hs, zero_mul, ← lintegral_zero]
      apply lintegral_mono_ae
      filter_upwards [ae_spouseAngularLaw hn'] with w hw
      have hsum : aA (fun i ↦ s * w i) = s := by
        simp only [aA, ← Finset.mul_sum, hw.2, mul_one]
      by_cases hmem : (fun i ↦ s * w i) ∈ B
      · have hs2 : 2 ≤ s := hsum ▸ hmem.1
        have hsn : (n : ℝ) < s := lt_of_not_ge fun h ↦ hs ⟨hs2, h⟩
        simp only [f, indicator_of_mem hmem,
          pittelDensity_eq_zero_of_size_lt (hsum.symm ▸ hsn), le_refl]
      · simp only [f, indicator_of_notMem hmem, le_refl]
  simp_rw [he]
  rw [sum_measure_scoreStable_and_femaleSpouse_eq_pittelDensity hB, ← lintegral_indicator hB,
    show B.indicator (pittelDensity n) = f from rfl, horthant,
    lintegral_spouseRadialAngular hn' hf]
  calc
    _ ≤ (n.factorial : ℝ≥0∞) *
        (∫⁻ s, R.indicator g s * aI n A ∂aL n) :=
      mul_le_mul_right (lintegral_mono hinner) _
    _ = ENNReal.ofReal ((n : ℝ) * Real.exp 2 * Real.log ((n : ℝ) / 2)) *
        aI n A := by
      rw [lintegral_mul_const' _ _ (measure_ne_top _ _), lintegral_indicator measurableSet_Icc,
        ← mul_assoc]
      rw [factorial_mul_radial_inv_power hn' (by norm_num) h2n (Real.exp_nonneg _)]
    _ ≤ _ := by
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      rw [mul_comm (n : ℝ) (Real.exp 2)]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith))
        (by positivity)

end LennonPittelFormalization

end

section

open Filter MeasureTheory Set StableMarriage

open scoped ENNReal BigOperators Topology

namespace LennonPittelFormalization

private theorem femaleSpouseStabilityDensity_le_smallCutoff {n : ℕ} {y : Fin n → ℝ}
    (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1) {L : ℝ}
    (hY : 0 < aA y) (hL : aA y ≤ L) :
    aB y ≤ ENNReal.ofReal
      (Real.exp L * Real.exp (-(n : ℝ) * Real.exp (-L)) / aA y ^ n) := by
  have hrow (i : Fin n) : 0 ≤ aS (Finset.univ.erase i) y 0 1 := by
    unfold aS
    refine intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ ?_
    unfold aO
    exact Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_right ht.2 (hy j).1).trans (by simpa using (hy j).2))
  rw [aB, ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hrow i)]
  apply ENNReal.ofReal_le_ofReal
  let Y := aA y
  have hq : 0 ≤ 1 - Real.exp (-Y) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hY.le))
  have hpow : (1 - Real.exp (-Y)) ^ n ≤ Real.exp (-(n : ℝ) * Real.exp (-L)) := calc
    _ ≤ (Real.exp (-(Real.exp (-Y)))) ^ n :=
      pow_le_pow_left₀ hq (Real.one_sub_le_exp_neg _) _
    _ = Real.exp (-(n : ℝ) * Real.exp (-Y)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Real.exp_le_exp.mpr (neg_le_neg hL)) (neg_nonpos.mpr (Nat.cast_nonneg _)))
  calc
    _ ≤ Real.exp Y * ((1 - Real.exp (-Y)) / Y) ^ n := by
      simpa only [Y, aA, Fintype.card_fin] using
        scoreRowMass_prod_le_finite_exp y hy hY
    _ = Real.exp Y * (1 - Real.exp (-Y)) ^ n / Y ^ n := by rw [div_pow, mul_div_assoc]
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul (Real.exp_le_exp.mpr hL) hpow (pow_nonneg hq _) (Real.exp_pos _).le)
      (pow_nonneg hY.le _)

private theorem factorial_mul_radial_mid_le {n : ℕ} (hn : 0 < n) {C L : ℝ}
    (hC : 0 ≤ C) :
    (n.factorial : ℝ≥0∞) *
        (∫⁻ s in Ioc (1 / 2 : ℝ) L, ENNReal.ofReal (C / s ^ n) ∂aL n) ≤
      ENNReal.ofReal (2 * (n : ℝ) * C * L) := by
  let A := Ioc (1 / 2 : ℝ) L
  let g (s : ℝ) := ENNReal.ofReal (C / s ^ n)
  let f (s : ℝ) := ENNReal.ofReal (s ^ (n - 1) / ((n - 1).factorial : ℝ))
  have hA : MeasurableSet A := measurableSet_Ioc
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hAZ : A ∩ Ioi (0 : ℝ) = A := inter_eq_left.mpr fun _ hs ↦
    (by norm_num : (0 : ℝ) < 1 / 2).trans hs.1
  have hrewrite :
      (∫⁻ s in A, g s ∂aL n) =
        ∫⁻ s in A, f s * g s := by
    rw [← lintegral_indicator hA, aL,
      lintegral_withDensity_eq_lintegral_mul _ hf (hg.indicator hA)]
    simp_rw [Pi.mul_apply, ← indicator_mul_right, lintegral_indicator hA,
      Measure.restrict_restrict hA, hAZ]
  have hfac : n.factorial = n * (n - 1).factorial := calc
    _ = (n - 1 + 1).factorial := by rw [Nat.sub_add_cancel hn]
    _ = _ := by rw [Nat.factorial_succ, Nat.sub_add_cancel hn]
  change (n.factorial : ℝ≥0∞) * (∫⁻ s in A, g s ∂aL n) ≤ _
  rw [hrewrite, ← lintegral_const_mul' _ _ (by simp)]
  calc
    _ ≤ ∫⁻ _ in A, ENNReal.ofReal (2 * (n : ℝ) * C) := by
      apply setLIntegral_mono' hA
      intro s hs
      have hs₀ : 0 < s := (by norm_num : (0 : ℝ) < 1 / 2).trans hs.1
      have hpow : s ^ n = s ^ (n - 1) * s := by rw [← pow_succ, Nat.sub_add_cancel hn]
      unfold f g
      rw [← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hs₀.le _) (Nat.cast_nonneg _)),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have he : (n.factorial : ℝ) * (s ^ (n - 1) / ((n - 1).factorial : ℝ) *
          (C / s ^ n)) = (n : ℝ) * C / s := by
        rw [hfac, Nat.cast_mul, hpow]
        field_simp
      rw [he, div_le_iff₀ hs₀]
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hC) (sub_nonneg.mpr hs.1.le)]
    _ = ENNReal.ofReal (2 * (n : ℝ) * C) * ENNReal.ofReal (L - 1 / 2) := by
      rw [setLIntegral_const]
      change _ * volume (Ioc (1 / 2 : ℝ) L) = _
      rw [Real.volume_Ioc]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private theorem measurable_spouseVectorTotal' (n : ℕ) :
    Measurable (@aA n) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i

private theorem ae_spouseVectorLaw_mem_unit (n : ℕ) :
    ∀ᵐ y ∂aH n, ∀ i, y i ∈ Icc (0 : ℝ) 1 := by
  rw [spouseVectorLaw_eq_restrict_volume]
  have hC : MeasurableSet (univ.pi fun _ : Fin n ↦ Icc (0 : ℝ) 1) :=
    (measurableSet_pi countable_univ).2 (Or.inl fun _ _ ↦ measurableSet_Icc)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Fin n → ℝ))) hC] with y hy
  exact fun i ↦ hy i (mem_univ i)

private theorem factorial_mul_femaleSpouse_near_le (n : ℕ) :
    (n.factorial : ℝ≥0∞) *
      (∫⁻ y in {y : Fin n → ℝ | aA y ≤ 1 / 2},
        aB y ∂aH n) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
  let A := {y : Fin n → ℝ | aA y ≤ 1 / 2}
  let S := aN n (1 / 2)
  have hA : MeasurableSet A :=
    measurableSet_le (measurable_spouseVectorTotal' n) measurable_const
  have hS : MeasurableSet S := measurableSet_scoreSimplex n _
  have hbound : (∫⁻ y in A, aB y ∂aH n) ≤ volume S := calc
    _ = ∫⁻ y, A.indicator aB y ∂aH n :=
      (lintegral_indicator hA _).symm
    _ ≤ ∫⁻ y, S.indicator (fun _ ↦ 1) y ∂aH n := by
      apply lintegral_mono_ae
      filter_upwards [ae_spouseVectorLaw_mem_unit n] with y hy
      by_cases h : y ∈ A
      · have hs : y ∈ S := ⟨fun i ↦ (hy i).1, h⟩
        rw [indicator_of_mem h, indicator_of_mem hs]
        exact femaleSpouseStabilityDensity_le_one y hy
      · rw [indicator_of_notMem h]
        exact zero_le
    _ ≤ ∫⁻ y, S.indicator (fun _ ↦ 1) y := lintegral_mono' (spouseVectorLaw_le_volume n) le_rfl
    _ = _ := lintegral_indicator_one hS
  refine (mul_le_mul_right hbound _).trans_eq ?_
  change (n.factorial : ℝ≥0∞) * volume (aN n (1 / 2)) = _
  rw [volume_scoreSimplex n (by norm_num), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  field_simp [show (n.factorial : ℝ) ≠ 0 by positivity]

private theorem factorial_mul_femaleSpouse_mid_le {n : ℕ} (hn : 0 < n)
    (L : ℝ) :
    (n.factorial : ℝ≥0∞) *
      (∫⁻ y in {y : Fin n → ℝ | aA y ∈ Ioc (1 / 2) L},
        aB y ∂aH n) ≤
      ENNReal.ofReal (2 * (n : ℝ) * (Real.exp L * Real.exp (-(n : ℝ) * Real.exp (-L))) * L) := by
  let A := Ioc (1 / 2 : ℝ) L
  let R : Set (Fin n → ℝ) := aA ⁻¹' A
  let C := Real.exp L * Real.exp (-(n : ℝ) * Real.exp (-L))
  let g (s : ℝ) := ENNReal.ofReal (C / s ^ n)
  let G (y : Fin n → ℝ) := A.indicator g (aA y)
  have hA : MeasurableSet A := measurableSet_Ioc
  have hR : MeasurableSet R := hA.preimage (measurable_spouseVectorTotal' n)
  have hg : Measurable g := by unfold g; fun_prop
  have hG : Measurable G := (hg.indicator hA).comp (measurable_spouseVectorTotal' n)
  have hsub : aH n ≤ (volume : Measure (Fin n → ℝ)).restrict
      {y | ∀ i, 0 ≤ y i} := by
    have hsubset : (univ.pi fun _ : Fin n ↦ Icc (0 : ℝ) 1) ⊆
        {y : Fin n → ℝ | ∀ i, 0 ≤ y i} := by
      intro y hy i
      exact (hy i (mem_univ i)).1
    rw [spouseVectorLaw_eq_restrict_volume]
    exact Measure.restrict_mono hsubset le_rfl
  have hbound :
      (∫⁻ y in R, aB y ∂aH n) ≤
        ∫⁻ s in A, g s ∂aL n := calc
    _ = ∫⁻ y, R.indicator aB y ∂aH n :=
      (lintegral_indicator hR _).symm
    _ ≤ ∫⁻ y, G y ∂aH n := by
      apply lintegral_mono_ae
      filter_upwards [ae_spouseVectorLaw_mem_unit n] with y hy
      by_cases h : aA y ∈ A
      · change R.indicator aB y ≤ A.indicator g (aA y)
        rw [indicator_of_mem (show y ∈ R from h), indicator_of_mem h]
        exact femaleSpouseStabilityDensity_le_smallCutoff hy
          ((by norm_num : (0 : ℝ) < 1 / 2).trans h.1) h.2
      · rw [indicator_of_notMem (show y ∉ R from h)]
        exact zero_le
    _ ≤ ∫⁻ y, G y ∂(volume.restrict {y | ∀ i, 0 ≤ y i}) := lintegral_mono' hsub le_rfl
    _ = _ := by
      rw [lintegral_spouseRadialAngular hn hG, ← lintegral_indicator hA]
      apply lintegral_congr
      intro s
      have h_inner : (∫⁻ w, G (fun i ↦ s * w i) ∂aI n) =
          ∫⁻ _w, A.indicator g s ∂aI n := by
        apply lintegral_congr_ae
        filter_upwards [ae_spouseAngularLaw hn] with w hw
        have hsum : aA (fun i ↦ s * w i) = s := by
          rw [aA, ← Finset.mul_sum, hw.2, mul_one]
        change A.indicator g (aA (fun i ↦ s * w i)) = A.indicator g s
        rw [hsum]
      rw [h_inner, lintegral_const, measure_univ, mul_one]
  exact (mul_le_mul_right hbound _).trans (factorial_mul_radial_mid_le hn (by positivity))

theorem sum_stable_smallSpouseTotal_le {n : ℕ} (hn : 0 < n) (L : ℝ) :
    (∑ μ : Matching n, aC n
      {x | aE x μ ∧ femaleSpouseTotal x μ < L}) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n) +
        ENNReal.ofReal (2 * (n : ℝ) * (Real.exp L * Real.exp (-(n : ℝ) * Real.exp (-L))) * L) := by
  let S := {y : Fin n → ℝ | aA y < L}
  let A := {y : Fin n → ℝ | aA y ≤ 1 / 2}
  let B := {y : Fin n → ℝ | aA y ∈ Ioc (1 / 2) L}
  have hS : MeasurableSet S := measurableSet_lt (measurable_spouseVectorTotal' n) measurable_const
  have hsub : S ⊆ A ∪ B := by
    intro y hy
    rcases le_or_gt (aA y) (1 / 2) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, (show aA y < L from hy).le⟩
  have he (μ : Matching n) :
      {x | aE x μ ∧ femaleSpouseTotal x μ < L} =
        {x | aE x μ ∧ aG μ x ∈ S} := by
    ext x
    change (aE x μ ∧ femaleSpouseTotal x μ < L) ↔
      aE x μ ∧ aA (aG μ x) < L
    rw [femaleSpouseTotal_eq_sum_byHusband, aA]
  simp_rw [he, continuousScoreLaw_stable_and_femaleSpouse _ hS]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  calc
    _ ≤ (n.factorial : ℝ≥0∞) *
        ((∫⁻ y in A, aB y ∂aH n) +
          (∫⁻ y in B, aB y ∂aH n)) :=
      mul_le_mul_right ((lintegral_mono_set hsub).trans
        (lintegral_union_le aB A B)) _
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (factorial_mul_femaleSpouse_near_le n)
        (factorial_mul_femaleSpouse_mid_le hn L)

theorem eventually_sum_stable_smallSpouseTotalLog_le (p : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (∑ μ : Matching n, aC n
        {x | aE x μ ∧ femaleSpouseTotal x μ < (9 / 10 : ℝ) * Real.log n}) ≤
        ENNReal.ofReal ((n : ℝ) ^ (-p)) := by
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hnear : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p * Real.exp (-(n : ℝ) / 2))
      atTop (𝓝 0) := by
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (1 / 2) (by norm_num)).comp
      hcast).congr fun n ↦ ?_
    simp only [Function.comp_apply]
    congr 2
    ring
  have hmidReal : Tendsto (fun x : ℝ ↦ x ^ (p + 3) * Real.exp (-(x ^ (1 / 10 : ℝ))))
      atTop (𝓝 0) := by
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10 * (p + 3)) 1
      (by norm_num)).comp (tendsto_rpow_atTop (by norm_num : 0 < (1 / 10 : ℝ)))).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply, neg_one_mul, ← Real.rpow_mul hx]
    rw [show (1 / 10 : ℝ) * (10 * (p + 3)) = p + 3 by ring]
  have hmid := hmidReal.comp hcast
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hnear.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    hmid.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)] with n hn hnearN hmidN
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  let L := (9 / 10 : ℝ) * Real.log n
  have hlog := Real.log_nonneg hn1
  have hL : 0 ≤ L := mul_nonneg (by norm_num) hlog
  have hLlog : L ≤ Real.log n := mul_le_of_le_one_left hlog (by norm_num)
  have hexp : Real.exp L ≤ n := (Real.exp_le_exp.mpr hLlog).trans_eq (Real.exp_log hnR)
  have hLn : L ≤ n := hLlog.trans (by linarith [Real.log_le_sub_one_of_pos hnR])
  have hsmall : (1 / 2 : ℝ) ^ n ≤ Real.exp (-(n : ℝ) / 2) := calc
    _ ≤ Real.exp (-(1 / 2 : ℝ)) ^ n := pow_le_pow_left₀ (by norm_num)
      (by simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
        Real.one_sub_le_exp_neg (1 / 2 : ℝ)) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hcut : (n : ℝ) * Real.exp (-L) = (n : ℝ) ^ (1 / 10 : ℝ) := by
    have he : Real.exp (-L) = (n : ℝ) ^ (-(9 / 10) : ℝ) := by
      rw [Real.rpow_def_of_pos hnR]
      congr 1
      dsimp only [L]
      ring
    calc
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(9 / 10) : ℝ) := by rw [Real.rpow_one, he]
      _ = _ := by rw [← Real.rpow_add hnR]; norm_num
  let E := Real.exp (-(n : ℝ) * Real.exp (-L))
  have hE : E = Real.exp (-((n : ℝ) ^ (1 / 10 : ℝ))) := by
    rw [show E = Real.exp (-((n : ℝ) * Real.exp (-L))) by simp only [E, neg_mul], hcut]
  have hmiddle : 2 * (n : ℝ) * (Real.exp L * E) * L ≤ 2 * (n : ℝ) ^ 3 * E := calc
    _ = 2 * (n : ℝ) * Real.exp L * L * E := by ring
    _ ≤ 2 * (n : ℝ) * n * n * E := by gcongr
    _ = _ := by ring
  have hnearFinal : (n : ℝ) ^ p * ((1 / 2 : ℝ) ^ n) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hnR.le _)).trans hnearN.le
  have hmidFinal : (n : ℝ) ^ p * (2 * (n : ℝ) * (Real.exp L * E) * L) ≤ 1 / 2 := calc
    _ ≤ (n : ℝ) ^ p * (2 * (n : ℝ) ^ 3 * E) :=
      mul_le_mul_of_nonneg_left hmiddle (Real.rpow_nonneg hnR.le _)
    _ = 2 * ((n : ℝ) ^ p * (n : ℝ) ^ 3 * E) := by ring
    _ = 2 * ((n : ℝ) ^ (p + 3) * Real.exp (-((n : ℝ) ^ (1 / 10 : ℝ)))) := by
      rw [hE, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_add hnR]
      norm_num
    _ ≤ _ := by linarith [show (n : ℝ) ^ (p + 3) *
        Real.exp (-((n : ℝ) ^ (1 / 10 : ℝ))) < 1 / 4 from hmidN]
  refine (sum_stable_smallSpouseTotal_le hn₀ L).trans ?_
  change ENNReal.ofReal ((1 / 2 : ℝ) ^ n) +
    ENNReal.ofReal (2 * (n : ℝ) * (Real.exp L * E) * L) ≤ _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg hnR.le, ← one_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hnR _)).2
  rw [mul_comm, mul_add]
  exact (add_le_add hnearFinal hmidFinal).trans_eq (by norm_num)

end LennonPittelFormalization

end

section

open Filter MeasureTheory Set StableMarriage

open scoped ENNReal BigOperators Topology

namespace LennonPittelFormalization

noncomputable def meanUpperConstant : ℝ := Real.exp 2 + 1

theorem meanUpperConstant_nonneg : 0 ≤ meanUpperConstant := by
  unfold meanUpperConstant
  positivity

theorem eventually_expectedNumStableMatchings_le_meanUpper :
    ∀ᶠ n : ℕ in atTop, expectedNumStableMatchings n ≤
      meanUpperConstant * ((n : ℝ) * Real.log n) := by
  filter_upwards [eventually_sum_stable_smallSpouseTotalLog_le 0,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 3,
    eventually_ge_atTop (2 : ℕ)] with n hsmall hlog hn
  change 3 ≤ Real.log (n : ℝ) at hlog
  have hnR : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hscale : 1 ≤ (n : ℝ) * Real.log n :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  let A (μ : Matching n) : Set (aJ n) :=
    {x | aE x μ ∧ femaleSpouseTotal x μ < (9 / 10 : ℝ) * Real.log n}
  let B (μ : Matching n) : Set (aJ n) :=
    {x | aE x μ ∧ 2 ≤ femaleSpouseTotal x μ}
  have hcover (μ : Matching n) : {x | aE x μ} ⊆ A μ ∪ B μ := by
    intro x hx
    rcases le_or_gt 2 (femaleSpouseTotal x μ) with h | h
    · exact Or.inr ⟨hx, h⟩
    · exact Or.inl ⟨hx, by linarith⟩
  have hbulk : (∑ μ : Matching n, aC n (B μ)) ≤
      ENNReal.ofReal (Real.exp 2 * n * Real.log n) := by
    simpa [B] using sum_measure_scoreStable_and_femaleSpouseAngle_le hn
      (A := Set.univ) MeasurableSet.univ
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg meanUpperConstant_nonneg
    (zero_le_one.trans hscale))).mp
  rw [← sum_measure_scoreStable_eq_expected]
  calc
    _ ≤ ∑ μ : Matching n, (aC n (A μ) + aC n (B μ)) :=
      Finset.sum_le_sum fun μ _ ↦ (measure_mono (hcover μ)).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (Real.exp 2 * n * Real.log n) := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (by simpa [A] using hsmall) hbulk
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by norm_num) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by unfold meanUpperConstant; linarith only [hscale])

end LennonPittelFormalization

end

theorem OMA.solution : OMA.R_LennonPittel_lennon_pittel_conjecture_R3.H1 :=
  ⟨LennonPittelFormalization.meanUpperConstant, LennonPittelFormalization.eventually_expectedNumStableMatchings_le_meanUpper⟩
