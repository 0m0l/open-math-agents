import OMAStatements.S_mo_180459

open OMA.S_mo_180459
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace OMA.P_mo_180459

noncomputable instance (p : unitInterval) : IsProbabilityMeasure (coin p) := by
  unfold coin; infer_instance

noncomputable instance (n : ℕ) (p : unitInterval) : IsProbabilityMeasure (columnLaw n p) := by
  unfold columnLaw; infer_instance

noncomputable instance (n : ℕ) : IsProbabilityMeasure (reference n) := by
  unfold reference; infer_instance

lemma coin_single (p : unitInterval) (b : Bool) :
    coin p {b} = ENNReal.ofReal (if b then (p : ℝ) else 1-(p : ℝ)) := by
  cases b
  · rw [coin, bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) (by simp)]
    apply ENNReal.coe_inj.mpr
    ext
    simp [unitInterval.toNNReal, unitInterval.symm, Real.coe_toNNReal' , max_eq_left (sub_nonneg.mpr p.property.2)] <;> rfl
  · rw [coin, bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp)]
    apply ENNReal.coe_inj.mpr
    ext
    simp [unitInterval.toNNReal, Real.coe_toNNReal', max_eq_left p.property.1] <;> rfl

lemma col_single (n : ℕ) (p : unitInterval) (a : Col n) :
    columnLaw n p {a} = ∏ i, ENNReal.ofReal (if a i then (p : ℝ) else 1-(p : ℝ)) := by
  simp [columnLaw, Measure.pi_singleton, coin_single]

lemma refmap (n k : ℕ) :
    (reference n).map (fun x => x k) = columnLaw n half := by
  unfold reference
  exact Measure.infinitePi_map_eval _ k

lemma marginal (n : ℕ) (θ : Param) :
    (law n θ).map (fun x => x (coord θ)) = columnLaw n (bias θ) := by
  classical
  apply Measure.ext_of_singleton
  intro a
  have hm : Measurable (fun x : Sample n => x (coord θ)) := measurable_pi_apply _
  have hf : Measurable (fun a : Col n => ENNReal.ofReal (factor (bias θ) a)) :=
    measurable_of_finite _
  rw [Measure.map_apply hm (measurableSet_singleton a), law,
    withDensity_apply _ (hm (measurableSet_singleton a))]
  change (∫⁻ x in (fun x : Sample n => x (coord θ)) ⁻¹' {a},
    ENNReal.ofReal (factor (bias θ) (x (coord θ))) ∂reference n) = _
  rw [← setLIntegral_map (measurableSet_singleton a) hf hm, refmap, lintegral_singleton,
    col_single, col_single, factor, ENNReal.ofReal_prod_of_nonneg]
  · rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    have hp := (bias θ).property
    have hb : (if a i then (half : ℝ) else 1-(half : ℝ)) = 1/2 := by
      cases a i <;> norm_num [half]
    rw [hb, ← ENNReal.ofReal_mul]
    · congr 1
      cases a i <;> simp <;> ring
    · split <;> linarith [hp.1, hp.2]
  · intro i hi
    have hp := (bias θ).property
    split <;> linarith [hp.1, hp.2]

lemma probability (n : ℕ) (θ : Param) : IsProbabilityMeasure (law n θ) := by
  constructor
  have h := congrArg (fun μ : Measure (Col n) => μ univ) (marginal n θ)
  rw [Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ, preimage_univ] at h
  simpa only [measure_univ (μ := columnLaw n (bias θ))] using h

noncomputable def bit (b : Bool) : ℝ := if b then 1 else 0

lemma bitLp (p : unitInterval) : MemLp bit 2 (coin p) :=
  MemLp.of_bound (measurable_of_finite bit).aestronglyMeasurable 1
    (Eventually.of_forall (by intro b; cases b <;> simp [bit]))

lemma bitMean (p : unitInterval) : (∫ b, bit b ∂coin p) = p := by
  rw [coin, integral_bernoulliMeasure]
  simp [bit]

lemma bitVar (p : unitInterval) : variance bit (coin p) = (p:ℝ)*(1-p) := by
  rw [variance_eq_integral (measurable_of_finite bit).aemeasurable, bitMean, coin,
    integral_bernoulliMeasure]
  simp [bit, smul_eq_mul]
  ring

lemma sumMean (n : ℕ) (p : unitInterval) :
    (∫ a : Col n, ∑ i, bit (a i) ∂columnLaw n p) = n*(p:ℝ) := by
  unfold columnLaw
  rw [integral_finsetSum]
  · have h (i : Fin n) : (∫ a : Col n, bit (a i) ∂Measure.pi (fun _ => coin p)) = p := by
      rw [← integral_map (measurable_pi_apply i).aemeasurable
        (measurable_of_finite bit).aestronglyMeasurable,
        (measurePreserving_eval _ i).map_eq, bitMean]
    simp [h]
  · intro i hi
    exact ((bitLp p).comp_measurePreserving (measurePreserving_eval _ i)).integrable (by norm_num)

lemma risk (n : ℕ) (hn : 0 < n) (p : Mid) :
    (∫ x, (estimate x-p.val)^2 ∂law n (.inl p)) = p.val*(1-p.val)/n := by
  let q := bias (.inl p)
  have hq : (q:ℝ) = p.val := rfl
  have hm : Measurable (fun x : Sample n => x 0) := measurable_pi_apply _
  have hf : Measurable (fun a : Col n => ((∑ i, bit (a i))/(n:ℝ)-p.val)^2) :=
    measurable_of_finite _
  change (∫ x, ((∑ i, bit (x 0 i))/(n:ℝ)-p.val)^2 ∂law n (.inl p)) = _
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable]
  change (∫ a : Col n, ((∑ i, bit (a i))/(n:ℝ)-p.val)^2
    ∂(law n (.inl p)).map (fun x => x (coord (.inl p)))) = _
  rw [marginal]
  change (∫ a : Col n, ((∑ i, bit (a i))/(n:ℝ)-p.val)^2 ∂columnLaw n q) = _
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hv : variance (fun a : Col n => ∑ i, bit (a i)) (columnLaw n q) =
      n*(p.val*(1-p.val)) := by
    unfold columnLaw
    have hs : (fun a : Col n => ∑ i, bit (a i)) =
        ∑ i : Fin n, (fun a : Col n => bit (a i)) := by
      funext a
      simp [Finset.sum_apply]
    rw [hs, variance_sum_pi (X := fun _ => bit) (fun _ => bitLp q)]
    simp [bitVar, hq]
  rw [variance_eq_integral (measurable_of_finite _).aemeasurable, sumMean, hq] at hv
  calc
    _ = (1/(n:ℝ)^2) * (∫ a : Col n, ((∑ i, bit (a i)) - n*p.val)^2 ∂columnLaw n q) := by
      rw [← integral_const_mul]
      congr 1
      ext a
      field_simp
      <;> ring
    _ = _ := by rw [hv]; field_simp <;> ring

lemma heads (n : ℕ) : ∀ᵐ x ∂reference n, ∃ j : ℕ, x (j+1) = fun _ => true := by
  let A : Set (Col n) := {fun _ => true}
  let s : ℕ → Set (Sample n) := fun j => (fun x => x (j+1)) ⁻¹' A
  have hs : ∀ j, MeasurableSet (s j) := fun j => (measurable_pi_apply _) (measurableSet_singleton _)
  have hi : iIndepFun (fun j (x : Sample n) => x (j+1)) (reference n) := by
    unfold reference
    exact (iIndepFun_infinitePi (X := fun _ a => a) (fun _ => measurable_id)).precomp
      (fun a b h => Nat.add_right_cancel h)
  have hind : iIndepSet s (reference n) := by
    rw [iIndepSet_iff_meas_biInter hs]
    intro t
    exact hi.measure_inter_preimage_eq_mul t (sets := fun _ => A)
      (fun _ _ => measurableSet_singleton _)
  have hmass (j : ℕ) : reference n (s j) = columnLaw n half A := by
    rw [← refmap n (j+1), Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)]
  have hpos : columnLaw n half A ≠ 0 := by
    change columnLaw n half {fun _ => true} ≠ 0
    rw [col_single]
    simp [half, ENNReal.ofReal_eq_zero]
  have hsum : (∑' j, reference n (s j)) = ⊤ := by
    simp_rw [hmass]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hpos
  have h := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hs)).2
    (measure_limsup_eq_one hs hind hsum)
  filter_upwards [h] with x hx
  exact (mem_limsup_iff_frequently_mem.mp hx).exists

lemma maximum (n : ℕ) (hn : 0 < n) (p : Mid) (x : Sample n)
    (hx : ∃ j : ℕ, x (j+1) = fun _ => true) :
    (∃ θ : Param, ∀ η, likelihood η x ≤ likelihood θ x) ∧
    ∀ θ : Param, (∀ η, likelihood η x ≤ likelihood θ x) → 1 ≤ |number θ-p.val| := by
  obtain ⟨j, hj⟩ := hx
  have hj' : likelihood (Sum.inr j) x = (3/2:ℝ)^n := by
    simp [likelihood, factor, coord, bias, hj]
    ring
  have upper (k : ℕ) : likelihood (Sum.inr k) x ≤ (3/2:ℝ)^n := by
    unfold likelihood factor
    calc
      _ ≤ ∏ i : Fin n, (3/2:ℝ) := by
        apply Finset.prod_le_prod <;> intro i hi <;>
          cases h : x (k+1) i <;> norm_num [bias, coord, h]
      _ = _ := by simp [div_pow]
  have strict (r : Mid) : likelihood (Sum.inl r) x < (3/2:ℝ)^n := by
    have hr := r.property
    unfold likelihood factor
    calc
      _ < ∏ i : Fin n, (3/2:ℝ) := by
        apply Finset.prod_lt_prod_of_nonempty
        · intro i hi; cases h : x 0 i <;> simp [bias, coord, h] <;> linarith [hr.1, hr.2]
        · intro i hi; cases h : x 0 i <;> simp [bias, coord, h] <;> linarith [hr.1, hr.2]
        · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      _ = _ := by simp [div_pow]
  constructor
  · refine ⟨.inr j, ?_⟩
    intro η; rw [hj']; cases η with
    | inl r => exact (strict r).le
    | inr k => exact upper k
  · intro θ hθ
    cases θ with
    | inl r =>
      have h := hθ (.inr j)
      rw [hj'] at h
      exact False.elim ((strict r).not_ge h)
    | inr k =>
      have hp := p.property
      have hk : 0 ≤ (k:ℝ) := by positivity
      simp [number]
      rw [abs_of_nonneg (by linarith [hp.2])]
      linarith [hp.2]

end OMA.P_mo_180459

open OMA.P_mo_180459

theorem OMA.solution : type_of% @OMA.S_mo_180459.main := by
  constructor
  · intro n θ
    exact ⟨probability n θ, marginal n θ⟩
  · intro n hn p
    refine ⟨risk n hn p, ?_⟩
    have h := (withDensity_absolutelyContinuous (reference n)
      (fun x => ENNReal.ofReal (likelihood (.inl p) x))).ae_le (heads n)
    filter_upwards [h] with x hx
    exact maximum n hn p x hx
