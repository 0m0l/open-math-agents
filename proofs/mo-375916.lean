import OMAStatements.S_mo_375916

namespace OMA.P_mo_375916

open OMA.S_mo_375916
open MeasureTheory Set Filter
open scoped BigOperators

noncomputable section

variable {α ι κ : Type} [MeasurableSpace α] [Fintype ι] [Fintype κ]
variable {μ : Measure α} [IsProbabilityMeasure μ]

lemma unit_bound {f : ι → α → ℝ} (hf : IsPartitionOfUnity f) (i : ι) (x : α) :
    f i x ≤ 1 := by
  classical
  rw [← hf.2.2 x]
  exact Finset.single_le_sum (fun j _ ↦ hf.2.1 j x) (Finset.mem_univ i)

lemma integrable_comp_unit {f : α → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun x ↦ g (f x)) μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    (f := fun t : ℝ ↦ ‖g t‖) (K := Icc (0 : ℝ) 1) hg.norm.continuousOn
  exact Integrable.of_bound (hg.measurable.comp hf).aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ hC ⟨f x, ⟨h0 x, h1 x⟩, rfl⟩)

lemma weight_integrable {f : ι → α → ℝ} (hf : IsPartitionOfUnity f) (i : ι) :
    Integrable (f i) μ :=
  integrable_comp_unit (hf.1 i) (hf.2.1 i) (unit_bound hf i) continuous_id

lemma weightedLog_integrable {f : ι → α → ℝ} (hf : IsPartitionOfUnity f) (i : ι) :
    Integrable (fun x ↦ f i x * Real.log (f i x)) μ :=
  integrable_comp_unit (hf.1 i) (hf.2.1 i) (unit_bound hf i) Real.continuous_mul_log

lemma mass_sum {f : ι → α → ℝ} (hf : IsPartitionOfUnity f) :
    ∑ i, mass μ (f i) = 1 := by
  unfold mass
  rw [← integral_finsetSum _ (fun i _ ↦ weight_integrable hf i)]
  simp [hf.2.2]

lemma term_eq {f : ι → α → ℝ} (hf : IsPartitionOfUnity f) (i : ι) :
    mass μ (f i) * (∫ x, (f i x / mass μ (f i)) *
      Real.log (f i x / mass μ (f i)) ∂μ) =
      (∫ x, f i x * Real.log (f i x) ∂μ) - mass μ (f i) * Real.log (mass μ (f i)) := by
  let p := mass μ (f i)
  change p * (∫ x, (f i x / p) * Real.log (f i x / p) ∂μ) =
    (∫ x, f i x * Real.log (f i x) ∂μ) - p * Real.log p
  by_cases hp : p = 0
  · have hf0 : f i =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (hf.2.1 i) (weight_integrable hf i)).mp hp
    have hlog : (∫ x, f i x * Real.log (f i x) ∂μ) = 0 := by
      rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ))
        (hf0.mono fun x hx ↦ by simp [show f i x = 0 from hx])]
      simp
    simp [hp, hlog]
  · rw [← integral_const_mul, ← show (∫ x, f i x * Real.log p ∂μ) = p * Real.log p
        from integral_mul_const _ _,
      ← integral_sub (weightedLog_integrable hf i) ((weight_integrable hf i).mul_const _)]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : f i x = 0
    · simp [hx]
    · rw [Real.log_div hx hp, ← mul_assoc, mul_div_cancel₀ _ hp]
      ring

lemma entropy_eq {f : ι → α → ℝ} (hf : IsPartitionOfUnity f) :
    entropy μ f = ∑ i, ((∫ x, f i x * Real.log (f i x) ∂μ) -
      mass μ (f i) * Real.log (mass μ (f i))) := by
  unfold entropy
  exact Finset.sum_congr rfl fun i _ ↦ term_eq hf i

lemma gibbs_term {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) :
    p - r ≤ p * Real.log p - p * Real.log r := by
  rcases hp.eq_or_lt with hp | hp
  · simp [← hp, hr.le]
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hr hp)) hp.le
  simp only [Real.log_div hr.ne' hp.ne', mul_sub, mul_div_cancel₀ _ hp.ne', mul_one] at h
  linarith

lemma entropy_le_cross {f : ι → α → ℝ} (hf : IsPartitionOfUnity f)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (hrs : ∑ i, r i ≤ 1) :
    entropy μ f ≤ ∫ x, ∑ i, (f i x * Real.log (f i x) - f i x * Real.log (r i)) ∂μ := by
  have hb : (∑ i, (mass μ (f i) - r i)) ≤
      ∑ i, (mass μ (f i) * Real.log (mass μ (f i)) - mass μ (f i) * Real.log (r i)) :=
    Finset.sum_le_sum fun i _ ↦ gibbs_term (integral_nonneg (hf.2.1 i)) (hr i)
  rw [Finset.sum_sub_distrib, mass_sum (μ := μ) hf] at hb
  have hlog : (∑ i, mass μ (f i) * Real.log (r i)) ≤
      ∑ i, mass μ (f i) * Real.log (mass μ (f i)) := by
    rw [Finset.sum_sub_distrib] at hb
    linarith
  have hsum := integral_finsetSum (μ := μ)
    (f := fun i x ↦ f i x * Real.log (f i x) - f i x * Real.log (r i)) Finset.univ
    (fun i _ ↦ (weightedLog_integrable hf i).sub ((weight_integrable hf i).mul_const _))
  have hdiff (i : ι) : (∫ x, (f i x * Real.log (f i x) - f i x * Real.log (r i)) ∂μ) =
      (∫ x, f i x * Real.log (f i x) ∂μ) - mass μ (f i) * Real.log (r i) := by
    rw [integral_sub (weightedLog_integrable hf i) ((weight_integrable hf i).mul_const _),
      integral_mul_const, mass]
  rw [entropy_eq hf, hsum]
  simp_rw [hdiff]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  exact sub_le_sub_left hlog _

omit [MeasurableSpace α] in
lemma observation_as_sum (P : α → κ) (g : κ → ℝ) :
    (fun x ↦ g (P x)) = fun x ↦ ∑ i, (P ⁻¹' {i}).indicator (fun _ ↦ g i) x := by
  classical
  funext x
  simp [Set.indicator_apply, eq_comm]

lemma observation_integrable {P : α → κ} (hP : IsObservation P) (g : κ → ℝ) :
    Integrable (fun x ↦ g (P x)) μ := by
  rw [observation_as_sum P g]
  exact integrable_finsetSum _ fun i _ ↦ (integrable_const (g i)).indicator (hP i)

lemma observation_integral {P : α → κ} (hP : IsObservation P) (g : κ → ℝ) :
    (∫ x, g (P x) ∂μ) = ∑ i, μ.real (P ⁻¹' {i}) * g i := by
  rw [observation_as_sum P g, integral_finsetSum _ (fun i _ ↦
    (integrable_const (g i)).indicator (hP i))]
  simp_rw [integral_indicator_const _ (hP _), smul_eq_mul]

lemma observation_mass_sum {P : α → κ} (hP : IsObservation P) :
    ∑ i : κ, μ.real (P ⁻¹' {i}) = 1 := by
  simpa using (observation_integral (μ := μ) hP (fun _ ↦ 1)).symm

lemma ae_observation_mass_pos {P : α → κ} :
    ∀ᵐ x ∂μ, 0 < μ.real (P ⁻¹' {P x}) := by
  classical
  have h (i : κ) : ∀ᵐ x ∂μ, P x = i → 0 < μ.real (P ⁻¹' {i}) := by
    by_cases hi : 0 < μ.real (P ⁻¹' {i})
    · exact Eventually.of_forall (fun _ _ ↦ hi)
    · have hz : μ (P ⁻¹' {i}) = 0 :=
        (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
          (le_antisymm (le_of_not_gt hi) measureReal_nonneg)
      have hne : ∀ᵐ x ∂μ, P x ≠ i := by
        rw [ae_iff]
        simp only [not_not]
        change μ (P ⁻¹' {i}) = 0
        exact hz
      exact hne.mono fun _ hx he ↦ (hx he).elim
  filter_upwards [eventually_all.mpr h] with x hx
  exact hx (P x) rfl

/-- An upper envelope constant on observation fibers bounds the information
in the noisy labels by the information in the observation and a logarithmic error. -/
lemma entropy_le_of_envelope {f : ι → α → ℝ} (hf : IsPartitionOfUnity f)
    {P : α → κ} (hP : IsObservation P) (R : κ → ι → ℝ) (C : ℝ) (hC : 0 < C)
    (hR : ∀ y i, 0 < R y i) (hRs : ∀ y, ∑ i, R y i ≤ C)
    (hdom : ∀ i x, f i x ≤ R (P x) i) :
    entropy μ f ≤ observationEntropy μ P + Real.log C := by
  let d : κ → ℝ := fun y ↦ μ.real (P ⁻¹' {y})
  let r : ι → ℝ := fun i ↦ (∑ y, d y * R y i) / C
  have hd (y : κ) : 0 ≤ d y := measureReal_nonneg
  have hds : ∑ y, d y = 1 := observation_mass_sum hP
  have hdy : ∃ y, 0 < d y := by
    have hpos : 0 < ∑ y, d y := by rw [hds]; norm_num
    simpa using (Finset.sum_pos_iff_of_nonneg (fun y _ ↦ hd y)).mp hpos
  have hsingle (y : κ) (i : ι) : d y * R y i ≤ r i * C := by
    classical
    dsimp [r]
    rw [div_mul_cancel₀ _ hC.ne']
    exact Finset.single_le_sum (fun z _ ↦ mul_nonneg (hd z) (hR z i).le) (Finset.mem_univ y)
  have hr (i : ι) : 0 < r i := by
    obtain ⟨y, hy⟩ := hdy
    have hpos := (mul_pos hy (hR y i)).trans_le (hsingle y i)
    exact pos_of_mul_pos_left hpos hC.le
  have hrs : ∑ i, r i ≤ 1 := by
    dsimp [r]
    rw [← Finset.sum_div, Finset.sum_comm, (div_le_iff₀ hC), one_mul]
    simp_rw [← Finset.mul_sum]
    calc
      ∑ y, d y * (∑ i, R y i) ≤ ∑ y, d y * C :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hRs y) (hd y)
      _ = C := by rw [← Finset.sum_mul, hds, one_mul]
  refine (entropy_le_cross hf r hr hrs).trans ?_
  have hcross : Integrable (fun x ↦ ∑ i,
      (f i x * Real.log (f i x) - f i x * Real.log (r i))) μ :=
    integrable_finsetSum _ fun i _ ↦
      (weightedLog_integrable hf i).sub ((weight_integrable hf i).mul_const _)
  have hcomp : Integrable (fun x ↦ -Real.log (d (P x)) + Real.log C) μ :=
    observation_integrable hP (fun y ↦ -Real.log (d y) + Real.log C)
  calc
    _ ≤ ∫ x, (-Real.log (d (P x)) + Real.log C) ∂μ := by
      apply integral_mono_ae hcross hcomp
      filter_upwards [ae_observation_mass_pos (μ := μ) (P := P)] with x hx
      change 0 < d (P x) at hx
      calc
        _ ≤ ∑ i, f i x * (-Real.log (d (P x)) + Real.log C) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : f i x = 0
          · simp [hi]
          have hfi : 0 < f i x := lt_of_le_of_ne (hf.2.1 i x) (Ne.symm hi)
          have hprod : d (P x) * f i x ≤ r i * C :=
            (mul_le_mul_of_nonneg_left (hdom i x) hx.le).trans (hsingle (P x) i)
          have hlog := Real.log_le_log (mul_pos hx hfi) hprod
          rw [Real.log_mul hx.ne' hi, Real.log_mul (hr i).ne' hC.ne'] at hlog
          rw [← mul_sub]
          exact mul_le_mul_of_nonneg_left (by linarith) (hfi.le)
        _ = _ := by rw [← Finset.sum_mul, hf.2.2, one_mul]
    _ = _ := by
      rw [observation_integral hP (fun y ↦ -Real.log (d y) + Real.log C)]
      change (∑ y, d y * (-Real.log (d y) + Real.log C)) = _
      simp only [mul_add, Finset.sum_add_distrib, mul_neg, ← Finset.sum_mul, hds, one_mul]
      rfl

lemma block_partition {T : α → α} (hT : Measurable T) {f : ι → α → ℝ}
    (hf : IsPartitionOfUnity f) (k : ℕ) : IsPartitionOfUnity (block T f k) := by
  classical
  refine ⟨fun a ↦ ?_, fun a x ↦ ?_, fun x ↦ ?_⟩
  · exact Finset.measurable_prod _ fun t _ ↦ (hf.1 (a t)).comp (hT.iterate t.val)
  · exact Finset.prod_nonneg fun t _ ↦ hf.2.1 (a t) _
  · unfold block
    rw [← Fintype.prod_sum (fun (t : Fin k) (i : ι) ↦ f i ((T^[t.val]) x))]
    simp only [hf.2.2, Finset.prod_const_one]

omit [Fintype κ] in
lemma word_observation {T : α → α} (hT : Measurable T) {P : α → κ}
    (hP : IsObservation P) (k : ℕ) : IsObservation (word T P k) := by
  intro a
  have heq : (word T P k) ⁻¹' {a} =
      ⋂ t : Fin k, (T^[t.val]) ⁻¹' (P ⁻¹' {a t}) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iInter]
    exact funext_iff
  rw [heq]
  exact MeasurableSet.iInter fun t ↦ hT.iterate t.val (hP (a t))

def hard [DecidableEq κ] (P : α → κ) (i : κ) (x : α) : ℝ :=
  if P x = i then 1 else 0

lemma hard_partition [DecidableEq κ] {P : α → κ} (hP : IsObservation P) :
    IsPartitionOfUnity (hard P) := by
  refine ⟨fun i ↦ ?_, fun i x ↦ ?_, ?_⟩
  · exact Measurable.ite (hP i) measurable_const measurable_const
  · unfold hard
    split <;> norm_num
  · intro x
    simp [hard, eq_comm]

omit [MeasurableSpace α] [Fintype κ] in
lemma block_hard [DecidableEq κ] [∀ k : ℕ, DecidableEq (Fin k → κ)]
    (P : α → κ) (T : α → α) (k : ℕ) :
    block T (hard P) k = hard (word T P k) := by
  funext a x
  by_cases h : word T P k x = a
  · have hcoord : ∀ t, word T P k x t = a t := fun t ↦ congrFun h t
    change ∀ t : Fin k, P ((T^[t.val]) x) = a t at hcoord
    simp [block, hard, h, hcoord]
  · have hex : ∃ t, word T P k x t ≠ a t := by
      classical
      by_contra! hh
      exact h (funext hh)
    obtain ⟨t, ht⟩ := hex
    have hz : hard P (a t) ((T^[t.val]) x) = 0 := if_neg ht
    simp only [block, hard, if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ t) hz

lemma entropy_hard [DecidableEq κ] {P : α → κ} (hP : IsObservation P) :
    entropy μ (hard P) = observationEntropy μ P := by
  rw [entropy_eq (hard_partition hP)]
  apply Finset.sum_congr rfl
  intro i _
  have hz : (fun x ↦ hard P i x * Real.log (hard P i x)) = fun _ ↦ 0 := by
    funext x
    by_cases hx : P x = i <;> simp [hard, hx]
  have hm : mass μ (hard P i) = μ.real (P ⁻¹' {i}) := by
    have hfun : hard P i = (P ⁻¹' {i}).indicator 1 := by
      funext x
      by_cases hx : P x = i <;> simp [hard, Set.indicator_apply, hx]
    rw [hfun]
    exact integral_indicator_one (hP i)
  rw [hz, hm]
  simp

/-- Round each noisy weight upwards on a fine grid and encode the vector of
rounded weights by one finite observation. -/
lemma quantize {n : ℕ} {f : Fin n → α → ℝ} (hf : IsPartitionOfUnity f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (P : α → Fin m) (R : Fin m → Fin n → ℝ) (C : ℝ),
      IsObservation P ∧ 0 < C ∧ Real.log C ≤ ε ∧
      (∀ y i, 0 < R y i) ∧ (∀ y, ∑ i, R y i ≤ C) ∧
      (∀ i x, f i x ≤ R (P x) i) := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_gt ((n : ℝ) / ε)
  have hMp : 0 < (M : ℝ) := (div_nonneg (Nat.cast_nonneg n) hε.le).trans_lt hM
  let C : ℝ := 1 + (n : ℝ) / M
  have hCp : 0 < C := by dsimp [C]; positivity
  have hCl : Real.log C ≤ ε := by
    refine (Real.log_le_sub_one_of_pos hCp).trans ?_
    have h := (div_lt_iff₀ hε).mp hM
    have h' : (n : ℝ) / M < ε := (div_lt_iff₀ hMp).mpr (by simpa [mul_comm] using h)
    dsimp [C]
    linarith
  let value (j : Fin (M + 1)) : ℝ := ((j.val : ℝ) + 1) / M
  let digit (i : Fin n) (x : α) : Fin (M + 1) :=
    ⟨⌊(M : ℝ) * f i x⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le
      ((mul_le_mul_of_nonneg_left (unit_bound hf i x) hMp.le).trans_eq (mul_one _)))⟩
  have hvalue (i : Fin n) (x : α) :
      f i x ≤ value (digit i x) ∧ value (digit i x) ≤ f i x + 1 / M := by
    dsimp [value, digit]
    constructor
    · exact (le_div_iff₀ hMp).mpr
        (by simpa [mul_comm] using (Nat.lt_floor_add_one ((M : ℝ) * f i x)).le)
    · rw [add_div, add_le_add_iff_right]
      apply (div_le_iff₀ hMp).mpr
      simpa [mul_comm] using Nat.floor_le (mul_nonneg hMp.le (hf.2.1 i x))
  have hvsum (x : α) : ∑ i, value (digit i x) ≤ C := by
    calc
      ∑ i, value (digit i x) ≤ ∑ i, (f i x + 1 / (M : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ (hvalue i x).2
      _ = C := by simp [Finset.sum_add_distrib, hf.2.2, C, div_eq_mul_inv]
  let A := {d : Fin n → Fin (M + 1) // ∑ i, value (d i) ≤ C}
  let : Fintype A := Fintype.ofFinite A
  let e := Fintype.equivFin A
  let P (x : α) := e ⟨fun i ↦ digit i x, hvsum x⟩
  let R (y : Fin (Fintype.card A)) (i : Fin n) := value (e.symm y |>.val i)
  refine ⟨Fintype.card A, P, R, C, ?_, hCp, hCl, ?_, ?_, ?_⟩
  · intro y
    have hset : P ⁻¹' {y} = ⋂ i : Fin n,
        (fun x ↦ ⌊(M : ℝ) * f i x⌋₊) ⁻¹' {(e.symm y |>.val i).val} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iInter]
      constructor
      · intro hx i
        have hxy := congrArg e.symm hx
        rw [show P x = e ⟨fun i ↦ digit i x, hvsum x⟩ from rfl, e.symm_apply_apply] at hxy
        exact congrArg (fun a : A ↦ (a.val i).val) hxy
      · intro hx
        have hxy : (⟨fun i ↦ digit i x, hvsum x⟩ : A) = e.symm y :=
          Subtype.ext (funext fun i ↦ Fin.ext (hx i))
        exact (congrArg e hxy).trans (e.apply_symm_apply y)
    rw [hset]
    exact MeasurableSet.iInter fun i ↦
      (Nat.measurable_floor.comp ((hf.1 i).const_mul (M : ℝ))) (measurableSet_singleton _)
  · intro y i
    dsimp [R, value]
    positivity
  · exact fun y ↦ (e.symm y).property
  · intro i x
    simpa only [R, P, e.symm_apply_apply] using (hvalue i x).1

lemma block_approximation {n : ℕ} {T : α → α} (hT : Measurable T)
    {f : Fin n → α → ℝ} (hf : IsPartitionOfUnity f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (P : α → Fin m), IsObservation P ∧ ∀ k : ℕ,
      entropy μ (block T f k) ≤ observationEntropy μ (word T P k) + k * ε := by
  classical
  obtain ⟨m, P, R, C, hP, hC, hlog, hR, hRs, hdom⟩ := quantize hf hε
  refine ⟨m, P, hP, fun k ↦ ?_⟩
  let B (y : Fin k → Fin m) (a : Fin k → Fin n) := ∏ t : Fin k, R (y t) (a t)
  have hB (y : Fin k → Fin m) (a : Fin k → Fin n) : 0 < B y a :=
    Finset.prod_pos fun t _ ↦ hR (y t) (a t)
  have hBs (y : Fin k → Fin m) : ∑ a, B y a ≤ C ^ k := by
    dsimp only [B]
    rw [← Fintype.prod_sum]
    calc
      _ ≤ ∏ _t : Fin k, C :=
        Finset.prod_le_prod (fun t _ ↦ Finset.sum_nonneg fun i _ ↦ (hR (y t) i).le)
          (fun t _ ↦ hRs (y t))
      _ = _ := by simp
  have hBdom (a : Fin k → Fin n) (x : α) : block T f k a x ≤ B (word T P k x) a :=
    Finset.prod_le_prod (fun t _ ↦ hf.2.1 (a t) _) (fun t _ ↦ hdom (a t) _)
  refine (entropy_le_of_envelope (block_partition hT hf k) (word_observation hT hP k)
    B (C ^ k) (pow_pos hC _) hB hBs hBdom).trans ?_
  rw [Real.log_pow]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)) _

lemma noisy_le_ordinary {T : α → α} (hT : Measurable T) :
    noisyKS μ T ≤ ordinaryKS μ T := by
  apply iSup_le
  intro n
  apply iSup_le
  intro f
  apply iSup_le
  intro hf
  by_contra! h
  obtain ⟨s, hks, hs⟩ := EReal.lt_iff_exists_real_btwn.mp h
  obtain ⟨r, hkr, hrs⟩ := EReal.lt_iff_exists_real_btwn.mp hks
  have hε : 0 < s - r := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hrs)
  obtain ⟨m, P, hP, hbound⟩ := block_approximation (μ := μ) hT hf hε
  have hOrd : ordinaryRate μ T P ≤ ordinaryKS μ T :=
    le_iSup_of_le m (le_iSup_of_le P (le_iSup (fun _ : IsObservation P ↦ ordinaryRate μ T P) hP))
  have hevent := eventually_lt_of_limsup_lt (hOrd.trans_lt hkr)
  have hlim : noisyRate μ T f ≤ (s : EReal) := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hevent] with k hk
    change ((observationEntropy μ (word T P (k + 1)) / (k + 1) : ℝ) : EReal) < _ at hk
    change ((entropy μ (block T f (k + 1)) / (k + 1) : ℝ) : EReal) ≤ _
    have hk1 : 0 < (k : ℝ) + 1 := by positivity
    have hOrdBlock := (div_lt_iff₀ hk1).mp (EReal.coe_lt_coe_iff.mp hk)
    have hb := hbound (k + 1)
    rw [Nat.cast_add, Nat.cast_one] at hb
    apply EReal.coe_le_coe_iff.mpr
    apply (div_le_iff₀ hk1).mpr
    linarith
  exact (not_lt_of_ge hlim) hs

lemma ordinary_le_noisy {T : α → α} (hT : Measurable T) :
    ordinaryKS μ T ≤ noisyKS μ T := by
  classical
  apply iSup_le
  intro n
  apply iSup_le
  intro P
  apply iSup_le
  intro hP
  have hEq : ordinaryRate μ T P = noisyRate μ T (hard P) := by
    unfold ordinaryRate noisyRate
    simp only [block_hard, entropy_hard (word_observation hT hP _)]
  rw [hEq]
  exact le_iSup_of_le n (le_iSup_of_le (hard P)
    (le_iSup (fun _ : IsPartitionOfUnity (hard P) ↦ noisyRate μ T (hard P)) (hard_partition hP)))

end

end OMA.P_mo_375916

theorem OMA.solution : type_of% @OMA.S_mo_375916.main := by
  intro α _ μ _ T hT
  exact le_antisymm (OMA.P_mo_375916.noisy_le_ordinary hT.measurable)
    (OMA.P_mo_375916.ordinary_le_noisy hT.measurable)
