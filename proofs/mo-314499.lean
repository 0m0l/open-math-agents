import OMAStatements.S_mo_314499

open MeasureTheory ProbabilityTheory
open scoped NNReal
open OMA.S_mo_314499

namespace OMA.S_mo_314499

lemma timeConstantPredictable {Ω ι : Type*} {m : MeasurableSpace Ω}
    [LinearOrder ι] [OrderBot ι] (F : Filtration ι m) (v : Ω → ℝ)
    (hv : @Measurable Ω ℝ (F ⊥) _ v) : IsStronglyPredictable F (fun _ => v) := by
  apply Measurable.stronglyMeasurable
  intro A hA
  have h := hv hA
  have he : (Function.uncurry (fun _ : ι => v)) ⁻¹' A =
      ({⊥} : Set ι) ×ˢ (v ⁻¹' A) ∪ Set.Ioi (⊥ : ι) ×ˢ (v ⁻¹' A) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_Ioi]
    constructor
    · intro hp
      rcases eq_or_lt_of_le (bot_le : ⊥ ≤ p.1) with heq | hlt
      · exact Or.inl ⟨heq.symm, hp⟩
      · exact Or.inr ⟨hlt, hp⟩
    · rintro (⟨_, hp⟩ | ⟨_, hp⟩) <;> exact hp
  rw [he]
  exact (measurableSet_predictable_singleton_bot_prod h).union
    (measurableSet_predictable_Ioi_prod h)

lemma zeroDriverSol {Ω : Type*} {m : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (T t : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (x : ℝ) (v : Ω → ℝ)
    (hv : @Measurable Ω ℝ (F 0) _ v) (ha : v =ᵐ[P] fun _ => 1) :
    IsBSDESolution P F T W (fun _ => 0) t x (fun _ => v) := by
  refine ⟨fun ω => continuousOn_const, timeConstantPredictable _ _ hv, ?_, ?_⟩
  · apply (memLp_const (1 : ℝ)).ae_eq
    filter_upwards [ha] with ω hω
    simp [hω]
  · intro s hs
    simpa using ha

lemma zeroTimeLaw (I : Finset ℝ≥0) (hI : ∀ r ∈ I, r ≤ 0) :
    BrownianReal.projectiveFamily I = Measure.dirac (0 : I → ℝ) := by
  have hcoord (i : I) : ∀ᵐ p ∂BrownianReal.projectiveFamily I, p i = 0 := by
    have h := (BrownianReal.measurePreserving_eval_projectiveFamily i).hasLaw
    have hi : (i : ℝ≥0) = 0 := le_antisymm (hI i i.property) bot_le
    rw [hi, gaussianReal_zero_var] at h
    exact h.ae_eq_of_dirac
  have ha : (id : (I → ℝ) → (I → ℝ)) =ᵐ[BrownianReal.projectiveFamily I] fun _ => 0 := by
    filter_upwards [ae_all_iff.2 hcoord] with p hp
    exact funext hp
  have hm : (BrownianReal.projectiveFamily I).map id =
      (BrownianReal.projectiveFamily I).map (fun _ => (0 : I → ℝ)) := Measure.map_congr ha
  simpa using hm

lemma null_in_standard {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) [P.IsComplete]
    (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (hW : ∀ r ≤ T, StronglyMeasurable (W r))
    (r : ℝ≥0) {A : Set Ω} (hA : P A = 0) :
    MeasurableSet[standardFiltration P T W hW r] A := by
  unfold standardFiltration
  exact (Filtration.le_rightCont _ r) _ (le_sup_right (a := (Filtration.natural
    (fun r : ℝ≥0 => W (min r T)) (fun r => hW _ (min_le_right r T))) r) _
    (MeasurableSpace.measurableSet_generateFrom hA))

lemma null_modified_family {Ω : Type*} {m : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (hW : ∀ r ≤ T, StronglyMeasurable (W r))
    (b : Ω) (hb : P {b} = 0) :
    ∃ Y : ℝ≥0 → ℝ → ℝ≥0 → Ω → ℝ,
      (∀ t ≤ T, ∀ x, IsBSDESolution P (standardFiltration P T W hW) T W
        (fun _ => 0) t x (Y t x)) ∧
      Y 0 0 0 b ≠ ∫ ω, Y (0 + 0) (0 + W 0 b) 0 ω ∂P := by
  let v : Ω → ℝ := ({b}ᶜ : Set Ω).indicator (fun _ => 1)
  have hv : @Measurable Ω ℝ (standardFiltration P T W hW 0) _ v :=
    measurable_const.indicator (null_in_standard P T W hW 0 hb).compl
  have ha : v =ᵐ[P] fun _ => 1 := by
    have he : ∀ᵐ ω ∂P, ω ∉ ({b} : Set Ω) := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hb
    filter_upwards [he] with ω hω
    simp [v, hω]
  refine ⟨fun _ _ _ => v, fun t _ x => zeroDriverSol P _ T t W x v hv ha, ?_⟩
  change v b ≠ ∫ ω, v ω ∂P
  rw [integral_congr_ae ha]
  simp [v]

end OMA.S_mo_314499

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314499.main) := by
  classical
  intro h
  let Ω := ULift Bool
  letI : MeasurableSpace Ω := ⊤
  let a : Ω := ⟨false⟩
  let b : Ω := ⟨true⟩
  let P : Measure Ω := Measure.dirac a
  haveI : IsProbabilityMeasure P := Measure.dirac.isProbabilityMeasure
  haveI : P.IsComplete := ⟨fun _ _ => trivial⟩
  let W : ℝ≥0 → Ω → ℝ := fun _ _ => 0
  have hW : ∀ r ≤ 0, StronglyMeasurable (W r) := fun _ _ => stronglyMeasurable_const
  let F := standardFiltration P 0 W hW
  have hB : IsBrownianOn P 0 W := by
    refine ⟨Filter.Eventually.of_forall fun ω => continuousOn_const, ?_⟩
    intro I hI
    rw [zeroTimeLaw I hI]
    change HasLaw (fun _ : Ω => (0 : I → ℝ)) _ P
    exact ⟨measurable_const.aemeasurable, by simp⟩
  have hnull (A : Set Ω) (ha : a ∉ A) : P A = 0 := by
    rw [show P = Measure.dirac a from rfl, Measure.dirac_apply' _ (by trivial)]
    simp [ha]
  have hF : F 0 = (⊤ : MeasurableSpace Ω) := by
    apply le_antisymm le_top
    intro A _
    by_cases ha : a ∈ A
    · exact (null_in_standard P 0 W hW 0 (hnull Aᶜ (by simpa))).of_compl
    · exact null_in_standard P 0 W hW 0 (hnull A ha)
  have hab : a ∉ ({b} : Set Ω) := by
    intro he
    exact nomatch (congrArg ULift.down (Set.mem_singleton_iff.mp he) : false = true)
  obtain ⟨Y, hY, hbad⟩ := null_modified_family P 0 W hW b (hnull {b} hab)
  exact hbad (h P 0 W hW F (fun _ => 0) hB rfl hF
    ⟨0, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩ ⟨0, by simp⟩
    Y hY 0 b 0 0 le_rfl le_rfl (by simp))