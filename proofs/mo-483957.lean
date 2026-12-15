import OMAStatements.S_mo_483957

/- The crux is the following coordinate estimate.
For every d : ℕ, T : ℝ, hT : 0 ≤ T, and M : ℝ with 0 < M,
and paths X Y : Path d T with variation X.val ≤ M and variation Y.val ≤ M,
for every n : ℕ and word w : Fin (n + 1) → Fin d,
|signatureCoordinate hT X (n + 1) w - signatureCoordinate hT Y (n + 1) w|
≤ 2^(n + 1) * (n + 1) * (2 * d * M)^n / n! *
    variation (fun t => X.val t - Y.val t).
Each term of the telescoping product has one difference measure.
Dropping comparisons with its time variable leaves n ordered coordinates. -/

open OMA.S_mo_483957
open Set MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

private def ordered (n : ℕ) : Set (Fin n → ℝ) := {t | StrictMono t}

private theorem measurable_ordered (n : ℕ) : MeasurableSet (ordered n) := by
  have h : ordered n = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i < j, {t | t i < t j} := by
    ext t
    simp [ordered, StrictMono]
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

private theorem pi_mono_measure {ι : Type*} [Fintype ι]
    {μ ν : ι → Measure ℝ} (h : ∀ i, μ i ≤ ν i) : Measure.pi μ ≤ Measure.pi ν := by
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.pi_def, Measure.pi_def, toMeasure_apply _ _ hs,
    toMeasure_apply _ _ hs]
  apply OuterMeasure.le_pi.mpr _ s
  intro t _
  apply (OuterMeasure.pi_pi_le _ _).trans
  exact Finset.prod_le_prod' fun i _ => h i (t i)

private theorem perm_unique {n : ℕ} {t : Fin n → ℝ} {σ τ : Equiv.Perm (Fin n)}
    (hσ : StrictMono (t ∘ σ)) (hτ : StrictMono (t ∘ τ)) : σ = τ := by
  have hm : StrictMono (fun i => σ.symm (τ i)) := by
    intro i j hij
    apply hσ.lt_iff_lt.mp
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hτ hij
  let iso := hm.orderIsoOfSurjective _ (σ.symm.surjective.comp τ.surjective)
  have he : iso = OrderIso.refl _ := Subsingleton.elim _ _
  apply Equiv.ext
  intro i
  have hi : σ.symm (τ i) = i := congrArg (fun e : Fin n ≃o Fin n => e i) he
  exact (σ.symm_apply_eq.mp hi).symm

-- Each permutation gives a chamber of the same mass. Strict ordering makes them disjoint.
private theorem ordered_mass (n : ℕ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (Measure.pi (fun _ : Fin n => μ)).real (ordered n) ≤
      (μ.real univ)^n / n.factorial := by
  let πμ := Measure.pi (fun _ : Fin n => μ)
  let reindex (σ : Equiv.Perm (Fin n)) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm
  let A (σ : Equiv.Perm (Fin n)) := reindex σ ⁻¹' ordered n
  have hA (σ : Equiv.Perm (Fin n)) : MeasurableSet (A σ) :=
    (reindex σ).measurable (measurable_ordered n)
  have hpair : Pairwise (Function.onFun Disjoint A) := by
    intro σ τ hne
    refine Set.disjoint_left.mpr fun t ht hu => hne ?_
    have hs (ρ : Equiv.Perm (Fin n)) (h : t ∈ A ρ) : StrictMono (t ∘ ρ) := by
      change StrictMono (reindex ρ t) at h
      have he : reindex ρ t = t ∘ ρ := by
        funext j
        simp [reindex, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      rwa [he] at h
    exact perm_unique (hs σ ht) (hs τ hu)
  have hmass (σ : Equiv.Perm (Fin n)) : πμ (A σ) = πμ (ordered n) := by
    exact (measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ.symm).measure_preimage
      (measurable_ordered n).nullMeasurableSet
  have hsum : (∑' σ, πμ (A σ)) ≤ πμ univ := by
    rw [← measure_iUnion hpair hA]
    exact measure_mono (subset_univ _)
  simp only [hmass, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, πμ, Measure.pi_univ, Finset.prod_const] at hsum
  have hh := ENNReal.toReal_mono (by finiteness) hsum
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow] at hh
  exact (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos n)).2 (by simpa [mul_comm, Measure.real] using hh)

private theorem marked_mass {n : ℕ} (i : Fin (n + 1)) (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (Measure.pi (fun j : Fin (n + 1) => if j = i then ν else μ)).real (ordered (n + 1)) ≤
      ν.real univ * (μ.real univ)^n / n.factorial := by
  let m (j : Fin (n + 1)) := if j = i then ν else μ
  letI (j : Fin (n + 1)) : IsFiniteMeasure (m j) := by
    dsimp [m]
    split <;> infer_instance
  change (Measure.pi m).real _ ≤ _
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hp := measurePreserving_piFinSuccAbove m i
  have hsub : ordered (n + 1) ⊆ e ⁻¹' (univ ×ˢ ordered n) := by
    intro t ht
    change True ∧ StrictMono (t ∘ i.succAbove)
    exact ⟨trivial, (show StrictMono t from ht).comp i.strictMono_succAbove⟩
  have hmass : Measure.pi m (e ⁻¹' (univ ×ˢ ordered n)) =
      ν univ * (Measure.pi (fun _ : Fin n => μ)) (ordered n) := by
    rw [hp.measure_preimage (MeasurableSet.prod MeasurableSet.univ (measurable_ordered n)).nullMeasurableSet,
      Measure.prod_prod]
    have hf : (fun j => m (i.succAbove j)) = fun _ => μ := by
      funext j
      exact if_neg (Fin.succAbove_ne i j)
    rw [hf]
    simp [m]
  have h := ENNReal.toReal_mono (by finiteness) (measure_mono (μ := Measure.pi m) hsub)
  rw [hmass, ENNReal.toReal_mul] at h
  calc
    _ ≤ ν.real univ * (Measure.pi (fun _ : Fin n => μ)).real (ordered n) := h
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (ordered_mass n μ) ENNReal.toReal_nonneg

private def jordanPart (s : SignedMeasure ℝ) (b : Bool) : Measure ℝ :=
  if b then s.toJordanDecomposition.negPart else s.toJordanDecomposition.posPart

private instance finiteJordanPart (s : SignedMeasure ℝ) (b : Bool) :
    IsFiniteMeasure (jordanPart s b) := by
  cases b <;> simp only [jordanPart, Bool.false_eq_true, ↓reduceIte] <;> infer_instance

private def sign (b : Bool) : ℝ := if b then -1 else 1

private def signedPi {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → SignedMeasure ℝ) :
    SignedMeasure (ι → ℝ) :=
  ∑ b : ι → Bool, (∏ i, sign (b i)) •
    (Measure.pi fun i => jordanPart (s i) (b i)).toSignedMeasure

private theorem signedPi_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → SignedMeasure ℝ)
    {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    signedPi s A = ∑ b : ι → Bool, (∏ i, sign (b i)) *
      (Measure.pi fun i => jordanPart (s i) (b i)).real A := by
  let eval : SignedMeasure (ι → ℝ) →+ ℝ :=
    { toFun := fun v => v A, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change eval (signedPi s) = _
  rw [signedPi, map_sum]
  exact Finset.sum_congr rfl fun b _ => by
    change (∏ i, sign (b i)) * ((Measure.pi fun i => jordanPart (s i) (b i)).toSignedMeasure A) = _
    rw [Measure.toSignedMeasure_apply_measurable hA]

private theorem signedPi_box {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → SignedMeasure ℝ)
    (A : ι → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) :
    signedPi s (Set.pi univ A) = ∏ i, s i (A i) := by
  classical
  rw [signedPi_apply s (MeasurableSet.pi countable_univ (fun i _ => hA i))]
  simp_rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => sign b * (jordanPart (s i) b (A i)).toReal)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, (s i).apply_eq_posPart_real_sub_negPart_real (hA i)]
  simp [jordanPart, sign, Measure.real]
  ring

-- The product is additive in a coordinate by its action on measurable rectangles.
private theorem signedPi_update_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → SignedMeasure ℝ) (i : ι) (a b : SignedMeasure ℝ) :
    signedPi (Function.update s i (a + b)) =
      signedPi (Function.update s i a) + signedPi (Function.update s i b) := by
  have hbox (A : ι → Set ℝ) (hA : ∀ j, MeasurableSet (A j)) :
      signedPi (Function.update s i (a + b)) (Set.pi univ A) =
        (signedPi (Function.update s i a) + signedPi (Function.update s i b)) (Set.pi univ A) := by
    rw [add_apply, signedPi_box _ _ hA, signedPi_box _ _ hA, signedPi_box _ _ hA]
    symm
    exact Finset.prod_add_prod_eq (Finset.mem_univ i)
      (by simp) (fun j _ hj => by simp [Function.update_of_ne hj])
      (fun j _ hj => by simp [Function.update_of_ne hj])
  refine VectorMeasure.ext_of_generateFrom _ ?_ generateFrom_pi.symm isPiSystem_pi ?_
  · rintro _ ⟨A, hA, rfl⟩
    exact hbox A fun j => hA j (mem_univ j)
  · simpa only [pi_univ] using hbox (fun _ => univ) (fun _ => MeasurableSet.univ)

private def mixed {n : ℕ} (s t : Fin n → SignedMeasure ℝ) (k : ℕ) :
    Fin n → SignedMeasure ℝ := fun j => if j.val < k then s j else t j

private theorem signedPi_diff {n : ℕ} (s t : Fin n → SignedMeasure ℝ) (A : Set (Fin n → ℝ)) :
    signedPi s A - signedPi t A =
      ∑ i : Fin n, signedPi (Function.update (mixed s t i.val) i (s i - t i)) A := by
  have hstep (i : Fin n) :
      mixed s t (i.val + 1) = Function.update (mixed s t i.val) i (s i) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [mixed]
    · rw [Function.update_of_ne h]
      have hval : j.val ≠ i.val := fun e => h (Fin.ext e)
      have he : j.val < i.val + 1 ↔ j.val < i.val := by omega
      simp [mixed, he]
  have hunchanged (i : Fin n) :
      Function.update (mixed s t i.val) i (t i) = mixed s t i.val := by
    apply Function.update_eq_self_iff.mpr
    simp [mixed]
  have hstep' (i : Fin n) :
      signedPi (mixed s t (i.val + 1)) A - signedPi (mixed s t i.val) A =
        signedPi (Function.update (mixed s t i.val) i (s i - t i)) A := by
    have he := signedPi_update_add (mixed s t i.val) i (s i - t i) (t i)
    rw [sub_add_cancel, ← hstep i, hunchanged i] at he
    rw [he, add_apply, add_sub_cancel_right]
  simp_rw [← hstep']
  calc
    _ = signedPi (mixed s t n) A - signedPi (mixed s t 0) A := by
      have hs : mixed s t n = s := by
        funext j
        simp [mixed, j.isLt]
      have ht : mixed s t 0 = t := by
        funext j
        simp [mixed]
      rw [hs, ht]
    _ = _ := by
      rw [Finset.sum_fin_eq_sum_range]
      rw [← Finset.sum_range_sub (fun k => signedPi (mixed s t k) A) n]
      exact Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]

private def window (n : ℕ) : Set ℝ := Ioc (-(n : ℝ)) n

private theorem window_mono : Monotone window := by
  intro a b hab
  have h : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact Ioc_subset_Ioc_left (neg_le_neg h) |>.trans (Ioc_subset_Ioc_right h)

private theorem window_union : ⋃ n : ℕ, window n = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  apply mem_iUnion.mpr
  refine ⟨n, ?_⟩
  have h := abs_lt.mp hn
  exact ⟨h.1, h.2.le⟩

private theorem signed_ext_Ioc {μ ν : SignedMeasure ℝ}
    (h : ∀ a b : ℝ, a ≤ b → μ (Ioc a b) = ν (Ioc a b)) : μ = ν := by
  let C : Set (Set ℝ) := {s | ∃ a b : ℝ, a ≤ b ∧ s = Ioc a b}
  have hgen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom C :=
    BorelSpace.measurable_eq.trans
      (by
        convert borel_eq_generateFrom_Ioc_le ℝ using 2
        grind only)
  refine VectorMeasure.ext_of_generateFrom C ?_ hgen IsSetSemiring.Ioc.isPiSystem ?_
  · rintro s ⟨a, b, hab, rfl⟩
    exact h a b hab
  · have hμ := VectorMeasure.tendsto_vectorMeasure_iUnion_atTop_nat (v := μ) window_mono
      (fun _ => measurableSet_Ioc)
    have hν := VectorMeasure.tendsto_vectorMeasure_iUnion_atTop_nat (v := ν) window_mono
      (fun _ => measurableSet_Ioc)
    rw [window_union] at hμ hν
    have hw : (fun n => μ (window n)) = fun n => ν (window n) := by
      funext n
      apply h
      exact neg_le_self (Nat.cast_nonneg n)
    rw [hw] at hμ
    exact tendsto_nhds_unique hμ hν

private theorem rightLim_continuous {f : ℝ → ℝ} (hc : Continuous f) :
    f.rightLim = f := funext fun _ => hc.continuousAt.continuousWithinAt.rightLim_eq

private theorem vectorMeasure_Ioc_continuous {f : ℝ → ℝ} (hf : BoundedVariationOn f univ)
    (hc : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    hf.vectorMeasure (Ioc a b) = f b - f a := by
  rw [hf.vectorMeasure_Ioc hab, rightLim_continuous hc]

-- Variation along intervals gives a positive measure dominating the signed increments.
private theorem scalar_variation_bound {f : ℝ → ℝ} (hf : BoundedVariationOn f univ)
    (hc : Continuous f) :
    (SignedMeasure.totalVariation hf.vectorMeasure) univ ≤ eVariationOn f univ := by
  let F := hf.stieltjesFunctionRightLim 0
  have hIoc (a b : ℝ) (hab : a ≤ b) : F.measure (Ioc a b) = eVariationOn f (Icc a b) := by
    rw [StieltjesFunction.measure_Ioc]
    change ENNReal.ofReal (variationOnFromTo f.rightLim univ 0 b -
        variationOnFromTo f.rightLim univ 0 a) = _
    rw [rightLim_continuous hc, ← variationOnFromTo.add hf.locallyBoundedVariationOn
      (mem_univ 0) (mem_univ a) (mem_univ b)]
    simp only [add_sub_cancel_left, variationOnFromTo, hab, ↓reduceIte, univ_inter]
    exact ENNReal.ofReal_toReal (hf.mono (subset_univ (Icc a b)))
  have hmass : F.measure univ ≤ eVariationOn f univ := by
    calc
      F.measure univ = F.measure (⋃ n, window n) := congrArg F.measure window_union.symm
      _ = ⨆ n, F.measure (window n) := window_mono.measure_iUnion
      _ ≤ eVariationOn f univ := iSup_le fun n => ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [window, hIoc _ _ (by linarith)]
    exact eVariationOn.mono f (subset_univ _)
  letI : IsFiniteMeasure F.measure := ⟨hmass.trans_lt hf.lt_top⟩
  have hdom : ∀ s ∈ {s : Set ℝ | ∃ a b : ℝ, a ≤ b ∧ s = Ioc a b},
      ‖AddContent.onIoc f s‖ₑ ≤ F.measure s := by
    rintro _ ⟨a, b, hab, rfl⟩
    rw [AddContent.onIoc_apply hab, hIoc a b hab, ← edist_eq_enorm_sub]
    exact eVariationOn.edist_le f ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩
  obtain ⟨m, hm, hmle⟩ :=
    VectorMeasure.exists_extension_of_isSetSemiring_of_le_measure_of_generateFrom
      IsSetSemiring.Ioc hdom (BorelSpace.measurable_eq.trans
      (by
        convert borel_eq_generateFrom_Ioc_le ℝ using 2
        grind only))
  have he : (hf.vectorMeasure : SignedMeasure ℝ) = m := by
    apply signed_ext_Ioc
    intro a b hab
    exact (vectorMeasure_Ioc_continuous hf hc hab).trans
      ((hm _ ⟨a, b, hab, rfl⟩).trans (AddContent.onIoc_apply hab)).symm
  rw [he, SignedMeasure.totalVariation_eq_variation]
  exact (VectorMeasure.variation_le_of_forall_enorm_le (μ := m) fun s _ => hmle s) univ |>.trans hmass

private def coordinateFunction {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (F : Icc (0 : ℝ) T → Point d) (i : Fin d) : ℝ → ℝ :=
  fun t => EuclideanSpace.proj (𝕜 := ℝ) i (F (projIcc 0 T hT t))

private theorem coordinateVariation {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (F : Icc (0 : ℝ) T → Point d) (i : Fin d) :
    eVariationOn (coordinateFunction hT F i) univ ≤ eVariationOn F univ := by
  have hp : LipschitzWith 1 (EuclideanSpace.proj (𝕜 := ℝ) i) := by
    intro x y
    rw [ENNReal.coe_one, one_mul, edist_eq_enorm_sub, edist_eq_enorm_sub, ← map_sub]
    exact PiLp.enorm_apply_le (x - y) i
  have he := hp.lipschitzOnWith.comp_eVariationOn_le
    (g := F ∘ projIcc 0 T hT) (mapsTo_univ _ (univ : Set ℝ))
  rw [ENNReal.coe_one, one_mul] at he
  exact he.trans (eVariationOn.comp_le_of_monotoneOn F (projIcc 0 T hT)
    ((monotone_projIcc hT).monotoneOn univ) (mapsTo_univ _ _))

private theorem coordinateContinuous {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {F : Icc (0 : ℝ) T → Point d} (hF : Continuous F) (i : Fin d) :
    Continuous (coordinateFunction hT F i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hF.comp continuous_projIcc)

private theorem coordinateBoundedVariation {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {F : Icc (0 : ℝ) T → Point d} (hF : BoundedVariationOn F univ) (i : Fin d) :
    BoundedVariationOn (coordinateFunction hT F i) univ :=
  ne_top_of_le_ne_top hF (coordinateVariation hT F i)

private theorem coordinateMeasure_eq {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (X : Path d T) (i : Fin d) :
    coordinateMeasure hT X i = (coordinateBoundedVariation hT X.property i).vectorMeasure := rfl

private theorem subBoundedVariation {d : ℕ} {T : ℝ} (X Y : Path d T) :
    BoundedVariationOn (fun t => X.val t - Y.val t) univ := by
  have h : eVariationOn (fun t => X.val t - Y.val t) univ ≤
      eVariationOn X.val univ + eVariationOn Y.val univ := by
    apply iSup_le
    rintro ⟨n, u, hu, hus⟩
    calc
      _ ≤ ∑ j ∈ Finset.range n,
          (edist (X.val (u (j + 1))) (X.val (u j)) +
           edist (Y.val (u (j + 1))) (Y.val (u j))) := by
        apply Finset.sum_le_sum
        intro j _
        simp only [sub_eq_add_neg]
        simpa using edist_add_add_le (X.val (u (j + 1))) (-Y.val (u (j + 1)))
          (X.val (u j)) (-Y.val (u j))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨X.property, Y.property⟩) h

private theorem coordinateMass {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (X : Path d T) (i : Fin d) :
    (coordinateMeasure hT X i).totalVariation.real univ ≤ variation X.val := by
  rw [coordinateMeasure_eq]
  apply ENNReal.toReal_mono X.property
  exact (scalar_variation_bound _ (coordinateContinuous hT X.val.continuous i)).trans
    (coordinateVariation hT X.val i)

private theorem differenceMass {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (X Y : Path d T) (i : Fin d) :
    (coordinateMeasure hT X i - coordinateMeasure hT Y i).totalVariation.real univ ≤
      variation (fun t => X.val t - Y.val t) := by
  let F : Icc (0 : ℝ) T → Point d := fun t => X.val t - Y.val t
  have hF : BoundedVariationOn F univ := subBoundedVariation X Y
  have hc : Continuous F := X.val.continuous.sub Y.val.continuous
  have he : coordinateMeasure hT X i - coordinateMeasure hT Y i =
      (coordinateBoundedVariation hT hF i).vectorMeasure := by
    apply signed_ext_Ioc
    intro a b hab
    rw [sub_apply, coordinateMeasure_eq, coordinateMeasure_eq,
      vectorMeasure_Ioc_continuous _ (coordinateContinuous hT X.val.continuous i) hab,
      vectorMeasure_Ioc_continuous _ (coordinateContinuous hT Y.val.continuous i) hab,
      vectorMeasure_Ioc_continuous _ (coordinateContinuous hT hc i) hab]
    simp only [coordinateFunction, F, map_sub]
    ring
  rw [he]
  apply ENNReal.toReal_mono hF
  exact (scalar_variation_bound _ (coordinateContinuous hT hc i)).trans
    (coordinateVariation hT F i)




private def simplex (n : ℕ) (T : ℝ) : Set (Fin n → ℝ) :=
  {t | StrictMono t ∧ ∀ i, t i ∈ Ioc 0 T}

private theorem simplex_measurable (n : ℕ) (T : ℝ) :
    MeasurableSet (simplex n T) := by
  have h : simplex n T = ordered n ∩ Set.pi univ (fun _ => Ioc 0 T) := by
    ext t
    simp [simplex, ordered, Set.mem_pi]
  rw [h]
  exact (measurable_ordered n).inter
    (MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ioc)

private theorem jordanPart_le_total (s : SignedMeasure ℝ) (b : Bool) :
    jordanPart s b ≤ s.totalVariation := by
  cases b
  · exact le_add_of_nonneg_right bot_le
  · exact le_add_of_nonneg_left bot_le

private theorem abs_signedPi_marked {n : ℕ} (i : Fin (n + 1)) (s : Fin (n + 1) → SignedMeasure ℝ)
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ j, j ≠ i → (s j).totalVariation ≤ μ)
    (hν : (s i).totalVariation ≤ ν) (T : ℝ) :
    |signedPi s (simplex (n + 1) T)| ≤
      2 ^ (n + 1) * (ν.real univ * (μ.real univ) ^ n / n.factorial) := by
  classical
  rw [signedPi_apply _ (simplex_measurable _ _)]
  calc
    _ ≤ ∑ b : Fin (n + 1) → Bool, |(∏ j, sign (b j)) *
        (Measure.pi fun j => jordanPart (s j) (b j)).real (simplex (n + 1) T)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : Fin (n + 1) → Bool, ν.real univ * (μ.real univ) ^ n / n.factorial := by
      apply Finset.sum_le_sum
      intro b _
      have hs : ∀ j, |sign (b j)| = 1 := by
        intro j
        cases b j <;> simp [sign]
      rw [abs_mul, Finset.abs_prod, abs_of_nonneg (measureReal_nonneg : 0 ≤ (Measure.pi fun j => jordanPart (s j) (b j)).real _)]
      simp only [hs, Finset.prod_const_one, one_mul]
      let m (j : Fin (n + 1)) := if j = i then ν else μ
      haveI (j : Fin (n + 1)) : IsFiniteMeasure (m j) := by
        dsimp [m]
        split <;> infer_instance
      have hle : Measure.pi (fun j => jordanPart (s j) (b j)) ≤ Measure.pi m := by
        apply pi_mono_measure
        intro j
        apply (jordanPart_le_total (s j) (b j)).trans
        by_cases hj : j = i
        · subst j
          simpa [m] using hν
        · simpa [m, hj] using hμ j hj
      apply le_trans ?_ (marked_mass i μ ν)
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      exact (hle _).trans (measure_mono fun _ ht => ht.1)
    _ = _ := by simp [Fintype.card_fun]

private theorem coordinateEstimate {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {M : ℝ} (hM : 0 < M)
    (X Y : Path d T) (hX : variation X.val ≤ M) (hY : variation Y.val ≤ M)
    (n : ℕ) (w : Fin (n + 1) → Fin d) :
    |signatureCoordinate hT X (n + 1) w - signatureCoordinate hT Y (n + 1) w| ≤
      2 ^ (n + 1) * (n + 1) * (2 * d * M) ^ n / n.factorial *
        variation (fun t => X.val t - Y.val t) := by
  classical
  let x := coordinateMeasure hT X
  let y := coordinateMeasure hT Y
  let ms (j : Fin d) := (x j).totalVariation + (y j).totalVariation
  let μ := Measure.sum ms
  let D := variation (fun t => X.val t - Y.val t)
  haveI (j : Fin d) : IsFiniteMeasure (ms j) := by dsimp [ms]; infer_instance
  haveI : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun j _ => measure_lt_top _ _
  have hx (j : Fin d) : (x j).totalVariation ≤ μ :=
    (le_add_of_nonneg_right bot_le).trans (Measure.le_sum ms j)
  have hy (j : Fin d) : (y j).totalVariation ≤ μ :=
    (le_add_of_nonneg_left bot_le).trans (Measure.le_sum ms j)
  have hmass : μ.real univ ≤ 2 * d * M := by
    change (Measure.sum ms univ).toReal ≤ _
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype,
      ENNReal.toReal_sum (fun j _ => measure_ne_top (ms j) univ)]
    calc
      _ = ∑ j : Fin d, ((x j).totalVariation.real univ + (y j).totalVariation.real univ) := by
        apply Finset.sum_congr rfl
        intro j _
        exact measureReal_add_apply
      _ ≤ ∑ _j : Fin d, (M + M) := Finset.sum_le_sum fun j _ =>
        add_le_add ((coordinateMass hT X j).trans hX) ((coordinateMass hT Y j).trans hY)
      _ = _ := by simp; ring
  have hn : |signedPi (x ∘ w) (simplex (n + 1) T) - signedPi (y ∘ w) (simplex (n + 1) T)| ≤
      2 ^ (n + 1) * (n + 1) * (2 * d * M) ^ n / n.factorial * D := by
    rw [signedPi_diff]
    let s (i : Fin (n + 1)) :=
      Function.update (mixed (x ∘ w) (y ∘ w) i.val) i (x (w i) - y (w i))
    change |∑ i, signedPi (s i) (simplex (n + 1) T)| ≤ _
    calc
      _ ≤ ∑ i : Fin (n + 1), |signedPi (s i) (simplex (n + 1) T)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (n + 1), 2 ^ (n + 1) * (D * (2 * d * M) ^ n / n.factorial) := by
        apply Finset.sum_le_sum
        intro i _
        let ν := (x (w i) - y (w i)).totalVariation
        have hi : (s i i).totalVariation ≤ ν := by simp [s, ν]
        have hj (j : Fin (n + 1)) (hne : j ≠ i) : (s i j).totalVariation ≤ μ := by
          simp only [s, Function.update_of_ne hne, mixed, Function.comp_apply]
          split
          · exact hx (w j)
          · exact hy (w j)
        have hb := abs_signedPi_marked i (s i) μ ν hj hi T
        have hv : ν.real univ ≤ D := differenceMass hT X Y (w i)
        have hμ0 : 0 ≤ μ.real univ := measureReal_nonneg
        have hν0 : 0 ≤ ν.real univ := measureReal_nonneg
        have hD : 0 ≤ D := hν0.trans hv
        exact hb.trans (by gcongr)
      _ = _ := by simp; ring
  rw [signedPi_apply _ (simplex_measurable _ _),
    signedPi_apply _ (simplex_measurable _ _)] at hn
  exact hn

private def levelBound (d : ℕ) (M : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (2 * d) * (8 * (d : ℝ)^2 * M)^n / n.factorial

private theorem levelBound_nonneg (d : ℕ) {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    0 ≤ levelBound d M n := by
  cases n <;> simp only [levelBound] <;> positivity

private theorem levelBound_summable (d : ℕ) (M : ℝ) : Summable (levelBound d M) := by
  apply (summable_nat_add_iff 1).mp
  simpa only [levelBound, mul_div_assoc] using
    (Real.summable_pow_div_factorial (8 * (d : ℝ)^2 * M)).mul_left (2 * (d : ℝ))

private theorem levelEstimate {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {M : ℝ} (hM : 0 < M)
    (X Y : Path d T) (hX : variation X.val ≤ M) (hY : variation Y.val ≤ M) (n : ℕ) :
    ‖signature hT X n - signature hT Y n‖ ≤
      levelBound d M n * variation (fun t => X.val t - Y.val t) := by
  cases n with
  | zero =>
    have h : signature hT X 0 = signature hT Y 0 := rfl
    simp [h, levelBound]
  | succ n =>
    let z := signature hT X (n + 1) - signature hT Y (n + 1)
    let D := variation (fun t => X.val t - Y.val t)
    have hD : 0 ≤ D := ENNReal.toReal_nonneg
    have hn : (n : ℝ) + 1 ≤ 2 ^ n := by
      exact_mod_cast (by simpa using Nat.choose_succ_le_two_pow n 1 : n + 1 ≤ 2 ^ n)
    change ‖z‖ ≤ levelBound d M (n + 1) * D
    calc
      ‖z‖ ≤ ∑ w, ‖z w‖ := by
        rw [PiLp.norm_eq_of_L2, Real.sqrt_le_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
      _ ≤ ∑ _w : Fin (n + 1) → Fin d,
          2 ^ (n + 1) * (2 ^ n) * (2 * d * M) ^ n / n.factorial * D := by
        apply Finset.sum_le_sum
        intro w _
        have hw : ‖z w‖ = |signatureCoordinate hT X (n + 1) w -
            signatureCoordinate hT Y (n + 1) w| := rfl
        rw [hw]
        exact (coordinateEstimate hT hM X Y hX hY n w).trans (by gcongr)
      _ = _ := by
        simp [Fintype.card_fun, levelBound, pow_succ _ n, mul_pow]
        ring_nf
        rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← pow_mul, Nat.mul_comm 3 n]

private theorem zero_eVariation (d : ℕ) (T : ℝ) :
    eVariationOn ((0 : C(Icc (0 : ℝ) T, Point d)) : Icc (0 : ℝ) T → Point d) univ = 0 :=
  (eVariationOn.eq_zero_iff _).mpr (by simp)

private def zeroPath (d : ℕ) (T : ℝ) : Path d T :=
  ⟨0, by change _ ≠ ⊤; rw [zero_eVariation]; exact ENNReal.zero_ne_top⟩

private theorem zeroPath_variation (d : ℕ) (T : ℝ) : variation (zeroPath d T).val = 0 := by
  exact congrArg ENNReal.toReal (zero_eVariation d T)

private theorem zeroPath_coordinateMeasure {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (i : Fin d) :
    coordinateMeasure hT (zeroPath d T) i = 0 := by
  apply signed_ext_Ioc
  intro a b hab
  rw [coordinateMeasure_eq,
    vectorMeasure_Ioc_continuous _ (coordinateContinuous hT (zeroPath d T).val.continuous i) hab]
  simp [coordinateFunction, zeroPath]

private theorem zeroPath_succ {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    signature hT (zeroPath d T) (n + 1) = 0 := by
  apply PiLp.ext
  intro w
  change signatureCoordinate hT (zeroPath d T) (n + 1) w = 0
  have he : signedPi (fun i => coordinateMeasure hT (zeroPath d T) (w i))
      (simplex (n + 1) T) = signatureCoordinate hT (zeroPath d T) (n + 1) w :=
    signedPi_apply _ (simplex_measurable _ _)
  rw [← he]
  rw [signedPi_apply _ (simplex_measurable _ _)]
  apply Finset.sum_eq_zero
  intro b _
  have hj (i : Fin (n + 1)) : jordanPart (coordinateMeasure hT (zeroPath d T) (w i)) (b i) = 0 := by
    rw [zeroPath_coordinateMeasure]
    cases b i <;> simp [jordanPart, SignedMeasure.toJordanDecomposition_zero,
      JordanDecomposition.zero_posPart, JordanDecomposition.zero_negPart]
  have hm : Measure.pi (fun i => jordanPart (coordinateMeasure hT (zeroPath d T) (w i)) (b i)) = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [Measure.pi_univ]
    exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 1))) (by simp [hj])
  simp [hm]

private theorem signature_mem {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {M : ℝ} (hM : 0 < M)
    (X : Path d T) (hX : variation X.val ≤ M) : Memℓp (signature hT X) 2 := by
  let Z := zeroPath d T
  have hZ : Memℓp (signature hT Z) 0 := by
    apply memℓp_zero
    refine (Set.finite_singleton (0 : ℕ)).subset ?_
    intro n hn
    cases n with
    | zero => simp
    | succ n => exact (hn (zeroPath_succ hT n)).elim
  let D := variation (fun t => X.val t - Z.val t)
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hs : Summable (fun n => levelBound d M n * D) := (levelBound_summable d M).mul_right D
  have hb : Memℓp (fun n => levelBound d M n * D) 1 := by
    apply memℓp_gen
    simpa [Real.norm_eq_abs, abs_of_nonneg, mul_nonneg, levelBound_nonneg d hM.le, hD] using hs
  have hXZ : Memℓp (signature hT X - signature hT Z) 1 := by
    apply hb.mono
    exact levelEstimate hT hM X Z hX ((zeroPath_variation d T).trans_le hM.le)
  simpa only [sub_add_cancel] using
    (hXZ.of_exponent_ge (show (1 : ℝ≥0∞) ≤ 2 by norm_num)).add
      (hZ.of_exponent_ge (zero_le : (0 : ℝ≥0∞) ≤ 2))

theorem OMA.solution : type_of% @OMA.S_mo_483957.main := by
  intro d T hT M hM
  let C := ∑' n, levelBound d M n
  have hC : 0 ≤ C := tsum_nonneg (levelBound_nonneg d hM.le)
  refine ⟨C, ?_⟩
  intro X Y hX hY
  refine ⟨signature_mem hT hM X hX, signature_mem hT hM Y hY, ?_⟩
  let D := variation (fun t => X.val t - Y.val t)
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  apply lp.norm_le_of_forall_sum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (mul_nonneg hC hD)
  intro s
  let f (n : ℕ) := signature hT X n - signature hT Y n
  change (∑ n ∈ s, ‖f n‖ ^ (2 : ℝ≥0∞).toReal) ≤ (C * D) ^ (2 : ℝ≥0∞).toReal
  simp only [ENNReal.toReal_ofNat, show (2 : ℝ) = (↑(2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  have hsum : (∑ n ∈ s, ‖f n‖) ≤ C * D := by
    calc
      _ ≤ ∑ n ∈ s, levelBound d M n * D := Finset.sum_le_sum fun n _ => levelEstimate hT hM X Y hX hY n
      _ ≤ ∑' n, levelBound d M n * D :=
        ((levelBound_summable d M).mul_right D).sum_le_tsum _ fun n _ =>
          mul_nonneg (levelBound_nonneg d hM.le n) hD
      _ = _ := tsum_mul_right
  exact (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _).trans (by gcongr)
