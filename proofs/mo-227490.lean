import OMAStatements.S_mo_227490

open OMA.S_mo_227490 Set Filter TopologicalSpace MeasureTheory Cardinal InnerProductSpace
open scoped Classical Topology Cardinal ENNReal InnerProductSpace

noncomputable section

private abbrev X := ℕ → Bool
private abbrev E := lp (fun _ : ℕ => ℂ) 2
private abbrev H := lp (fun _ : X => E) 2

private lemma cantor_card : #X = 𝔠 := by
  simp [X, Cardinal.two_power_aleph0]

private lemma exists_nonborel : ∃ s : Set X, ¬ @MeasurableSet X (borel X) s := by
  by_contra! hall
  have hinj : Function.Injective (fun s : Set X => (⟨s,hall s⟩ : {s : Set X // @MeasurableSet X (borel X) s})) :=
    fun _ _ h => congrArg Subtype.val h
  have hle := Cardinal.mk_le_of_injective hinj
  have h := MeasurableSpace.cardinal_measurableSet_le_continuum
    ((countable_countableBasis X).le_aleph0.trans Cardinal.aleph0_le_continuum)
  rw [← (isBasis_countableBasis X).borel_eq_generateFrom] at h
  have hm := hle.trans h
  rw [Cardinal.mk_set, ← cantor_card] at hm
  exact (Cardinal.cantor _).not_ge hm

private def unitVec (n : ℕ) : E := lp.single 2 n (1 : ℂ)
private lemma unitVec_norm (n : ℕ) : ‖unitVec n‖ = 1 := by
  simp [unitVec,lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

private def testVec (a : X) : H := by classical exact lp.single 2 a (unitVec 0)

private lemma nonsep : ¬ SeparableSpace H := by
  classical
  intro h
  let sets (a : X) := Metric.ball (testVec a) (1/3)
  have hdis : Pairwise (fun a b => Disjoint (sets a) (sets b)) := by
    intro a b hab
    apply Metric.ball_disjoint_ball
    have hv := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (testVec a - testVec b) a
    have hd : 1 ≤ dist (testVec a) (testVec b) := by
      simpa [testVec,dist_eq_norm,Pi.single_eq_of_ne hab,lp.single_apply_self,unitVec_norm] using hv
    linarith
  have hc := hdis.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun _ => Metric.nonempty_ball.mpr (by norm_num))
  exact (Cardinal.aleph0_lt_continuum.not_ge
    (cantor_card ▸ Cardinal.mk_le_aleph0_iff.mpr hc))

private def v (a s : X) : E := by
  classical exact if s = a then 0 else unitVec (PiNat.firstDiff s a)

private lemma norm_v (a s : X) : ‖v a s‖ = if s = a then 0 else 1 := by
  classical
  by_cases h : s = a <;> simp [v,h,unitVec_norm]

-- A scalar sequence going to zero extends continuously across the missing
-- diagonal when indexed by the first differing bit.
private lemma read_first (a : X) (g : ℕ → ℂ) (hg : Tendsto g atTop (𝓝 0)) :
    Continuous (fun s : X => if s = a then 0 else g (PiNat.firstDiff s a)) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro s
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_cases hs : s = a
  · subst s
    obtain ⟨N,hN⟩ := (Metric.tendsto_atTop.mp hg) ε hε
    filter_upwards [(PiNat.isOpen_cylinder (fun _ => Bool) a N).mem_nhds (PiNat.self_mem_cylinder _ _)] with b hb
    by_cases h : b = a
    · simp [h,hε]
    · simpa [h] using hN (PiNat.firstDiff b a) ((PiNat.mem_cylinder_iff_le_firstDiff h N).mp hb)
  · let m := PiNat.firstDiff s a
    filter_upwards [(PiNat.isOpen_cylinder (fun _ => Bool) s (m+1)).mem_nhds (PiNat.self_mem_cylinder _ _)] with b hb
    have hdiff : b m ≠ a m := (hb m (by omega)) ▸ PiNat.apply_firstDiff_ne hs
    have hba : b ≠ a := fun he => hdiff (congrFun he m)
    have hmlo : m ≤ PiNat.firstDiff b a := (PiNat.mem_cylinder_iff_le_firstDiff hba m).mp
      (fun i hi => (hb i (by omega)).trans (PiNat.apply_eq_of_lt_firstDiff hi))
    have hmhi : PiNat.firstDiff b a ≤ m := le_of_not_gt fun h => hdiff (PiNat.apply_eq_of_lt_firstDiff h)
    simp [hba,hs, le_antisymm hmhi hmlo,m,hε]

private lemma weak_v (a : X) (y : E) : Continuous (fun s => inner ℂ y (v a s)) := by
  classical
  let g := fun n => inner ℂ (y n) (1 : ℂ)
  have ht := (lp.hasSum_single (p := 2) (by norm_num) y).summable.tendsto_cofinite_zero.norm
  have hnorm : Tendsto (fun n => ‖y n‖) atTop (𝓝 0) := by
    simpa [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),Nat.cofinite_eq_atTop] using ht
  have hg : Tendsto g atTop (𝓝 0) := by
    apply squeeze_zero_norm' (Eventually.of_forall fun n => ?_) hnorm
    simp [g]
  convert read_first a g hg using 1
  funext s
  by_cases h : s = a <;> simp [v,unitVec,h,g,lp.inner_single_right]

private def block (a s : X) : E →L[ℂ] E := rankOne ℂ (v a s) (unitVec 0)
private lemma block_le (a s : X) : ‖block a s‖ ≤ 1 := by
  classical
  simp [block,norm_rankOne,unitVec_norm,norm_v]
  split <;> norm_num

private def T (s : X) : H →WOT[ℂ] H :=
  .ofCLM (lp.mapCLM 2 (fun a => block a s) zero_le_one (fun a => block_le a s))

private lemma weak_cont : Continuous T := by
  apply ContinuousLinearMapWOT.continuous_iff.mpr
  intro x y
  change Continuous (fun s : X => ∑' a : X, inner ℂ (y a) (block a s (x a)))
  apply continuous_tsum (u := fun a => ‖y a‖ * ‖x a‖)
  · intro a
    simp only [block,rankOne_apply,inner_smul_right]
    exact
      (continuous_const.mul (weak_v a (y a)) : Continuous (fun s => inner ℂ (unitVec 0) (x a) * inner ℂ (y a) (v a s)))
  · apply lp.summable_mul _ y x
    rw [Real.holderConjugate_iff]; norm_num
  · intro a s
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (by simpa using (block a s).le_of_opNorm_le (block_le a s) (x a)) (norm_nonneg _))

private lemma T_test (a s : X) : T s (testVec a) = (lp.single 2 a (v a s) : H) := by
  classical
  apply Subtype.ext
  funext b
  change block b s (testVec a b) = (lp.single 2 a (v a s) : H) b
  by_cases h : b = a
  · subst b
    simp [testVec,block,rankOne_apply,inner_self_eq_norm_sq_to_K,unitVec_norm]
  · simp [testVec, Pi.single_eq_of_ne h]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227490.main) := by
  classical
  intro hall
  have he := hall ℂ H nonsep
  obtain ⟨A,hA⟩ := exists_nonborel
  let O : Set (H →WOT[ℂ] H) := ⋃ a ∈ A, {M | ‖M (testVec a)‖ < 1/2}
  have ho : @IsOpen _ (strong ℂ H) O := by
    let : TopologicalSpace (H →WOT[ℂ] H) := strong ℂ H
    apply isOpen_iUnion
    intro a
    apply isOpen_iUnion
    intro _
    have ev : Continuous (fun M : H →WOT[ℂ] H => M (testVec a)) :=
      (continuous_apply (testVec a)).comp continuous_induced_dom
    exact isOpen_lt ev.norm continuous_const
  have hop : @MeasurableSet _ (@borel _ (strong ℂ H)) O := MeasurableSpace.GenerateMeasurable.basic O ho
  have hB : @MeasurableSet _ (borel (H →WOT[ℂ] H)) O := he ▸ hop
  have hpre : T ⁻¹' O = A := by
    ext s
    simp only [O,mem_preimage,mem_iUnion,mem_ofPred_eq,T_test,lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_v]
    constructor
    · rintro ⟨a,ha,h⟩
      split_ifs at h with heq
      · simpa [heq] using ha
      · norm_num at h
    · intro hs
      exact ⟨s,hs,by norm_num⟩
  apply hA
  rw [← hpre]
  exact weak_cont.borel_measurable hB
