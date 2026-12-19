import OMAStatements.S_mo_496501
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.ZeroOne

/-!
Encode an independent geometric process by storing its symbol and the delay
to a strictly larger symbol. Inspecting the two specified coordinates checks
the resulting local rule, so the space is closed. A periodic configuration
cannot contain a nonblank symbol of maximal level. The encoded law is
ergodic by the zero-one law for the independent source, and the test for a
zero source symbol gives a fair binary observation with entropy rate log 2.
-/

noncomputable section

namespace OMA.P_mo_496501

open OMA.S_mo_496501
open Set Filter Function MeasureTheory ProbabilityTheory SymbolicDynamics
open scoped ENNReal

private def rule (x : ℕ → Alphabet) (i : ℕ) : Prop :=
  x i = (0, 0) ∨ (x i).1 < (x (i + (x i).2 + 1)).1

private def space : ShiftSpace where
  carrier := {x | ∀ i, rule x i}
  isClosed := by
    have eq : {x : ℕ → Alphabet | ∀ i, rule x i} = ⋂ i, {x | rule x i} := by
      ext x
      simp
    rw [eq]
    apply isClosed_iInter
    intro i
    rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    let j := i + (x i).2 + 1
    have openAt (k : ℕ) : IsOpen {y : ℕ → Alphabet | y k = x k} := by
      change IsOpen ((fun y : ℕ → Alphabet ↦ y k) ⁻¹' {x k})
      exact (isOpen_discrete _).preimage (continuous_apply k)
    refine Filter.mem_of_superset
      ((openAt i).inter (openAt j) |>.mem_nhds (show x i = x i ∧ x j = x j from ⟨rfl, rfl⟩))
      ?_
    intro y hy
    have h₁ : y i = x i := hy.1
    have h₂ : y j = x j := hy.2
    change ¬ rule x i at hx
    change ¬ rule y i
    simpa only [rule, h₁, show y (i + (x i).2 + 1) = x (i + (x i).2 + 1) from h₂] using hx
  mapsTo g x hx i := by
    simpa only [rule, FullShift.shift_apply, Nat.add_assoc] using hx (g + i)

private theorem step_iterate (X : ShiftSpace) (x : X.carrier) (n i : ℕ) :
    ((step X)^[n] x).val i = x.val (i + n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((step X)^[n] x).val (1 + i) = _
    rw [ih, show 1 + i + n = i + (n + 1) by omega]

private def blank : space.carrier := ⟨fun _ ↦ (0, 0), fun _ ↦ Or.inl rfl⟩

private theorem every_level (m : ℕ) : ∃ x : space.carrier, (x.val 0).1 = m := by
  refine ⟨⟨fun i ↦ (m + i, 0), ?_⟩, by simp⟩
  intro i
  right
  change m + i < m + (i + 0 + 1)
  omega

private theorem unique_periodic (n : ℕ) (hn : 0 < n) :
    {x : space.carrier | IsPeriodicPt (step space) n x} = {blank} := by
  ext x
  change IsPeriodicPt (step space) n x ↔ x = blank
  constructor
  · intro hx
    have per (j : ℕ) : x.val (j + n) = x.val j :=
      (step_iterate space x n j).symm.trans (congrArg (fun y : space.carrier ↦ y.val j) hx)
    have reduce (j : ℕ) : x.val (j % n) = x.val j := by
      induction j using Nat.strong_induction_on with
      | h j ih =>
        by_cases hj : j < n
        · rw [Nat.mod_eq_of_lt hj]
        · have hj' : n ≤ j := by omega
          rw [Nat.mod_eq_sub_mod hj', ih (j - n) (by omega)]
          simpa only [Nat.sub_add_cancel hj'] using (per (j - n)).symm
    apply Subtype.ext
    funext j
    by_contra hj
    change x.val j ≠ (0, 0) at hj
    let vals := ((Finset.range n).filter (fun i ↦ x.val i ≠ (0, 0))).image
      (fun i ↦ (x.val i).1)
    have add_level (i : ℕ) (hi : x.val i ≠ (0, 0)) : (x.val i).1 ∈ vals := by
      refine Finset.mem_image.mpr ⟨i % n, ?_, congrArg Prod.fst (reduce i)⟩
      simp only [Finset.mem_filter, Finset.mem_range, reduce]
      exact ⟨Nat.mod_lt _ hn, hi⟩
    have nonempty : vals.Nonempty := ⟨_, add_level j hj⟩
    obtain ⟨i, hi, hiM⟩ := Finset.mem_image.mp (Finset.max'_mem vals nonempty)
    have hne := (Finset.mem_filter.mp hi).2
    have hgt := (x.property i).resolve_left hne
    let k := i + (x.val i).2 + 1
    have hk : x.val k ≠ (0, 0) := by
      intro hz
      change (x.val i).1 < (x.val k).1 at hgt
      rw [hz] at hgt
      omega
    exact (not_lt_of_ge (Finset.le_max' vals _ (add_level k hk))) (hiM ▸ hgt)
  · rintro rfl
    apply Subtype.ext
    funext i
    rw [step_iterate]
    rfl

private theorem zero_periodic_entropy : periodicEntropy space = 0 := by
  unfold periodicEntropy
  rw [limsup_congr (v := fun _ ↦ (0 : ℝ≥0∞)) ?_, limsup_const]
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp [periodicCount, unique_periodic n hn]

private def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private def marginal : Measure ℕ := geometricMeasure half
private instance : IsProbabilityMeasure marginal := by unfold marginal; infer_instance

private def source : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ ↦ marginal)
private instance : IsProbabilityMeasure source := by unfold source; infer_instance

private def sourceShift (x : ℕ → ℕ) (i : ℕ) : ℕ := x (i + 1)

private theorem source_shift_iterate (n : ℕ) (x : ℕ → ℕ) (i : ℕ) :
    (sourceShift^[n]) x i = x (i + n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      change (sourceShift^[n]) x (i + 1) = x (i + n.succ)
      rw [ih, show i + 1 + n = i + n.succ by omega]

private theorem source_ergodic : Ergodic sourceShift source := by
  have hpres : MeasurePreserving sourceShift source source := by
    refine ⟨measurable_pi_lambda _ (fun i => measurable_pi_apply (i + 1)), ?_⟩
    exact Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℕ => marginal) (f := fun i : ℕ => i + 1) Nat.succ_injective
  refine ⟨hpres, ⟨?_⟩⟩
  intro t ht htInv
  let coord : ℕ → MeasurableSpace (ℕ → ℕ) :=
    fun i => (inferInstance : MeasurableSpace ℕ).comap (fun x => x i)
  have hcoord_le (i : ℕ) : coord i ≤ (inferInstance : MeasurableSpace (ℕ → ℕ)) :=
    (measurable_pi_apply i : Measurable (fun x : ℕ → ℕ => x i)).comap_le
  have hindep : iIndep coord source := by
    have hindepFun : iIndepFun (fun i (x : ℕ → ℕ) => x i) source :=
      iIndepFun_infinitePi (P := fun _ : ℕ => marginal)
        (X := fun _ : ℕ => (id : ℕ → ℕ)) (fun _ => measurable_id)
    exact hindepFun.iIndep
  have htail : MeasurableSet[limsup coord atTop] t := by
    rw [limsup_eq_iInf_iSup_of_nat']
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    have hpre : (sourceShift^[n]) ⁻¹' t = t :=
      Function.IsFixedPt.preimage_iterate htInv n
    have hit : (sourceShift^[n]) = (fun (x : ℕ → ℕ) i => x (i + n)) := by
      funext x i
      exact source_shift_iterate n x i
    rw [← hpre, hit]
    change MeasurableSet[⨆ i : ℕ, (inferInstance : MeasurableSpace ℕ).comap
      (fun x : ℕ → ℕ => x (i + n))] ((fun (x : ℕ → ℕ) i => x (i + n)) ⁻¹' t)
    rw [← MeasurableSpace.comap_process_pi (fun i (x : ℕ → ℕ) => x (i + n))]
    exact (comap_measurable (fun (x : ℕ → ℕ) i => x (i + n))) ht
  have hzero := measure_zero_or_one_of_measurableSet_limsup_atTop hcoord_le hindep htail
  have hzero' : source t = 0 ∨ source tᶜ = 0 := by
    simpa [ht] using hzero
  apply eventuallyConst_set'.2
  simpa using hzero'

private def Good (x : ℕ → ℕ) : Prop := ∀ i m : ℕ, ∃ d : ℕ, m < x (i + d + 1)

private theorem ae_good : ∀ᵐ x ∂source, Good x := by
  classical
  have hHalfZero : half ≠ 0 := by
    intro h
    have hval := congrArg (fun p : unitInterval ↦ (p : ℝ)) h
    change (1 : ℝ) / 2 = 0 at hval
    norm_num at hval
  have hHalfOne : half ≠ 1 := by
    intro h
    have hval := congrArg (fun p : unitInterval ↦ (p : ℝ)) h
    change (1 : ℝ) / 2 = 1 at hval
    norm_num at hval
  let event (m n : ℕ) : Set (ℕ → ℕ) :=
    (fun x : ℕ → ℕ ↦ x n) ⁻¹' ({m + 1} : Set ℕ)
  have hMeas (m n : ℕ) : MeasurableSet (event m n) :=
    (measurable_pi_apply n) (measurableSet_singleton _)
  have hCoords : iIndepFun (fun (n : ℕ) (x : ℕ → ℕ) ↦ x n) source := by
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ marginal)
      (X := fun _ (n : ℕ) ↦ n) (fun _ ↦ measurable_id)
  have hLimsup (m : ℕ) : ∀ᵐ x ∂source, x ∈ limsup (event m) atTop := by
    have hIndep : iIndepSet (event m) source := by
      rw [iIndepSet_iff_meas_biInter (hMeas m)]
      intro indices
      exact hCoords.iIndep.meas_biInter (S := indices) (fun n _ ↦
        ⟨{m + 1}, measurableSet_singleton _, rfl⟩)
    have hLaw (n : ℕ) : source (event m n) = marginal {m + 1} := by
      change source ((fun x : ℕ → ℕ ↦ x n) ⁻¹' {m + 1}) = marginal {m + 1}
      rw [← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton _)]
      exact congrArg (fun μ : Measure ℕ ↦ μ {m + 1})
        (Measure.infinitePi_map_eval (fun _ : ℕ ↦ marginal) n)
    have hPositive : marginal {m + 1} ≠ 0 := by
      change geometricMeasure half {m + 1} ≠ 0
      rw [geometricMeasure_singleton hHalfZero]
      exact (ENNReal.ofReal_pos.mpr (geometricMeasure_pos hHalfZero hHalfOne _)).ne'
    have hInfinite : (∑' n, source (event m n)) = ∞ := by
      simp only [hLaw]
      exact ENNReal.tsum_const_eq_top_of_ne_zero hPositive
    have hLimsupMeasurable : MeasurableSet (limsup (event m) atTop) := by
      rw [limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iUnion fun j ↦
        MeasurableSet.iUnion fun _ : i ≤ j ↦ hMeas m j
    exact (mem_ae_iff_prob_eq_one hLimsupMeasurable).2
      (measure_limsup_eq_one (hMeas m) hIndep hInfinite)
  filter_upwards [ae_all_iff.2 hLimsup] with x hx
  intro i m
  have hFrequently := mem_limsup_iff_frequently_mem.1 (hx m)
  obtain ⟨j, hij, hj⟩ := frequently_atTop.1 hFrequently (i + 1)
  change x j = m + 1 at hj
  refine ⟨j - (i + 1), ?_⟩
  have hIndex : i + (j - (i + 1)) + 1 = j := by omega
  rw [hIndex, hj]
  exact Nat.lt_succ_self _

private theorem measurable_larger (i d : ℕ) :
    MeasurableSet {x : ℕ → ℕ | x i < x (i + d + 1)} :=
  measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply (i + d + 1))

private theorem measurable_good : MeasurableSet {x | Good x} := by
  have eq : {x | Good x} = ⋂ i : ℕ, ⋂ m : ℕ, ⋃ d : ℕ, {x | m < x (i + d + 1)} := by
    ext x
    simp [Good]
  rw [eq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun m ↦
    MeasurableSet.iUnion fun d ↦ measurableSet_lt measurable_const (measurable_pi_apply _)

private theorem good_shift (x : ℕ → ℕ) : Good (sourceShift x) ↔ Good x := by
  constructor
  · intro h i m
    obtain ⟨d, hd⟩ := h i m
    exact ⟨d + 1, by simpa only [sourceShift, Nat.add_assoc] using hd⟩
  · intro h i m
    obtain ⟨d, hd⟩ := h (i + 1) m
    exact ⟨d, by simpa only [sourceShift, Nat.add_assoc, Nat.add_comm d 1] using hd⟩

private def Witness (i : ℕ) (x : ℕ → ℕ) (d : ℕ) : Prop :=
  x i < x (i + d + 1) ∨ (¬ Good x ∧ d = 0)

private theorem exists_witness (i : ℕ) (x : ℕ → ℕ) : ∃ d, Witness i x d := by
  by_cases h : Good x
  · obtain ⟨d, hd⟩ := h i (x i)
    exact ⟨d, Or.inl hd⟩
  · exact ⟨0, Or.inr ⟨h, rfl⟩⟩

private noncomputable def wait (x : ℕ → ℕ) (i : ℕ) : ℕ :=
  @Nat.find (Witness i x) (Classical.decPred _) (exists_witness i x)

private theorem measurable_wait (i : ℕ) : Measurable (fun x ↦ wait x i) := by
  classical
  unfold wait
  apply measurable_find
  intro d
  by_cases h : d = 0
  · simpa only [Witness, h, and_true, Set.union_def, Set.compl_ofPred, Set.mem_ofPred_eq] using
      (measurable_larger i d).union measurable_good.compl
  · simpa only [Witness, h, and_false, or_false] using measurable_larger i d

private noncomputable def code (x : ℕ → ℕ) (i : ℕ) : Alphabet := by
  classical
  exact if Good x then (x i + 1, wait x i) else (0, 0)

private noncomputable def encode (x : ℕ → ℕ) : space.carrier :=
  ⟨code x, by
    classical
    intro i
    by_cases h : Good x
    · have hw : Witness i x (wait x i) := Nat.find_spec (exists_witness i x)
      have hw' := hw.resolve_right (fun e ↦ e.1 h)
      right
      simpa only [code, if_pos h, Nat.add_lt_add_iff_right] using hw'
    · exact Or.inl (by simp [code, h])⟩

private theorem measurable_encode : Measurable encode := by
  classical
  apply Measurable.subtype_mk
  apply measurable_pi_iff.mpr
  intro i
  unfold code
  exact ((measurable_pi_apply i).add_const 1 |>.prodMk (measurable_wait i)).ite
    measurable_good measurable_const

private theorem semiconj_encode : Semiconj encode sourceShift (step space) := by
  intro x
  apply Subtype.ext
  funext i
  change code (sourceShift x) i = code x (1 + i)
  have hw : wait (sourceShift x) i = wait x (1 + i) := by
    classical
    unfold wait
    apply Nat.find_congr'
    intro d
    simp only [Witness, good_shift, sourceShift, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  classical
  simp only [code, good_shift, hw, sourceShift, Nat.add_comm 1 i]

private def ν : Measure space.carrier := source.map encode

private def bit (a : ℕ) : Fin 2 := if a = 0 then 0 else 1

private def observe (x : space.carrier) : Fin 2 :=
  if (x.val 0).1 = 1 then 0 else 1

private theorem measurable_observe : Measurable observe :=
  (Measurable.of_discrete :
    Measurable (fun a : Alphabet ↦ (if a.1 = 1 then 0 else 1 : Fin 2))).comp
      ((measurable_pi_apply 0).comp measurable_subtype_coe)

private theorem measured_bit (b : Fin 2) :
    marginal (bit ⁻¹' {b}) = (1 / 2 : ℝ≥0∞) := by
  have h0 : half ≠ 0 := by
    intro h
    have he := congrArg (fun p : unitInterval ↦ (p : ℝ)) h
    norm_num [half] at he
  have hz : marginal {0} = (1 / 2 : ℝ≥0∞) := by
    unfold marginal
    rw [geometricMeasure_singleton h0]
    norm_num [half, ENNReal.ofReal_div_of_pos]
  fin_cases b
  · convert hz using 2
    ext a
    by_cases ha : a = 0 <;> simp [bit, ha]
  · have eq : bit ⁻¹' ({1} : Set (Fin 2)) = ({0} : Set ℕ)ᶜ := by
      ext a
      by_cases ha : a = 0 <;> simp [bit, ha]
    change marginal (bit ⁻¹' ({1} : Set (Fin 2))) = _
    rw [eq, measure_compl (measurableSet_singleton _) (measure_ne_top _ _), hz]
    norm_num

private theorem block_mass {n : ℕ} (word : Fin n → Fin 2) :
    blockMass (step space) ν (k := 1) observe word = (1 / 2 : ℝ) ^ n := by
  let target : Set space.carrier :=
    {x | ∀ i : Fin n, observe ((step space)^[i.val] x) = word i}
  let event : Set (Fin n → ℕ) :=
    Set.univ.pi fun i ↦ bit ⁻¹' {word i}
  let restrict (x : ℕ → ℕ) (i : Fin n) : ℕ := x i
  have measurable_step : Measurable (step space) := by
    apply Measurable.subtype_mk
    exact (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (1 + i)).comp
      measurable_subtype_coe
  have htarget : MeasurableSet target := by
    have eq : target = ⋂ i : Fin n, {x | observe ((step space)^[i.val] x) = word i} := by
      ext x
      simp [target]
    rw [eq]
    exact MeasurableSet.iInter fun i ↦
      (measurable_observe.comp (measurable_step.iterate i.val)) (measurableSet_singleton _)
  have hevent : MeasurableSet event :=
    MeasurableSet.univ_pi fun i ↦ Measurable.of_discrete (measurableSet_singleton (word i))
  have hrestrict : Measurable restrict := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have ha : encode ⁻¹' target =ᵐ[source] restrict ⁻¹' event := by
    filter_upwards [ae_good] with x hx
    have horbit (i : Fin n) : observe ((step space)^[i.val] (encode x)) = bit (x i) := by
      unfold observe
      rw [step_iterate]
      simp [encode, code, hx, bit]
    apply propext
    change encode x ∈ target ↔ restrict x ∈ event
    simp only [target, event, restrict, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi,
      Set.mem_univ, true_implies, Set.mem_singleton_iff, horbit]
  change ((source.map encode) target).toReal = _
  rw [Measure.map_apply measurable_encode htarget, measure_congr ha,
    ← Measure.map_apply hrestrict hevent]
  have hmap : source.map restrict = Measure.infinitePi (fun _ : Fin n ↦ marginal) :=
    Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective
  rw [hmap, show event = Set.univ.pi (fun i ↦ bit ⁻¹' {word i}) by rfl,
    Measure.infinitePi_pi_univ _ (fun i ↦ Measurable.of_discrete (measurableSet_singleton (word i)))]
  simp [measured_bit, Finset.prod_const, ENNReal.toReal_pow]

private theorem positive_entropy :
    0 < measureEntropy (step space) ν := by
  have hobs : observationEntropy (step space) ν (k := 1) observe =
      ENNReal.ofReal (Real.log 2) := by
    unfold observationEntropy
    rw [limsup_congr (v := fun _ ↦ ENNReal.ofReal (Real.log 2)) ?_, limsup_const]
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    congr 1
    simp only [block_mass, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow, nsmul_eq_mul, Real.log_pow]
    rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_one, zero_sub, div_pow, one_pow]
    have h₂ : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  refine lt_of_lt_of_le ?_ (le_iSup_of_le 1 (le_iSup_of_le observe
    (le_iSup_of_le measurable_observe le_rfl)))
  rw [hobs, ENNReal.ofReal_pos]
  exact Real.log_pos (by norm_num)

theorem mainProof : Claim := by
  have hν : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map measurable_encode.aemeasurable
  have hmap : MeasurePreserving encode source ν := ⟨measurable_encode, rfl⟩
  have hstep : Measurable (step space) := by
    apply Measurable.subtype_mk
    exact (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (1 + i)).comp
      measurable_subtype_coe
  refine ⟨space, ν, hν, hmap.ergodic_of_ergodic_semiconj source_ergodic hstep semiconj_encode,
    every_level, fun n hn ↦ ?_, ?_⟩
  · simp [periodicCount, unique_periodic n hn]
  · rw [zero_periodic_entropy]
    exact positive_entropy

end OMA.P_mo_496501

theorem OMA.solution : type_of% @OMA.S_mo_496501.main :=
  OMA.P_mo_496501.mainProof
