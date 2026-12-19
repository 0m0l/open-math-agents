import OMAStatements.S_mo_449250

/-! Ceiling-reduction idea credited to Alex Ravsky, https://mathoverflow.net/a/470076 -/

namespace OMA.S_mo_449250
open MeasureTheory Finset

lemma pick_spec {x a b c : ℝ} (h : pick x a b = some c) : c ≤ x ∧ (c = a ∨ c = b) := by
  unfold pick at h
  split_ifs at h with h1 h2 h3 <;> simp only [Option.some.injEq] at h <;> subst h
  · exact ⟨max_le h1 h2, by rcases le_total a b with h | h <;> simp [h]⟩
  · exact ⟨h1, Or.inl rfl⟩
  · exact ⟨h3, Or.inr rfl⟩

lemma pick_ge {x a b : ℝ} (c : ℝ) (hc : c = a ∨ c = b) (hcx : c ≤ x) :
    ∃ d, pick x a b = some d ∧ c ≤ d := by
  unfold pick
  split_ifs with h1 h2 h3
  · exact ⟨_, rfl, by rcases hc with rfl | rfl <;> simp⟩
  · refine ⟨_, rfl, ?_⟩; rcases hc with rfl | rfl
    · exact le_rfl
    · exact absurd hcx h2
  · refine ⟨_, rfl, ?_⟩; rcases hc with rfl | rfl
    · exact absurd hcx h1
    · exact le_rfl
  · rcases hc with rfl | rfl
    · exact absurd hcx h1
    · exact absurd hcx h3

lemma play_bound : ∀ (n : ℕ) (x : ℝ) (v : Fin n → ℝ × ℝ), 0 ≤ x →
    (∀ i, 0 ≤ (v i).1 ∧ 0 ≤ (v i).2) → 0 ≤ play n x v ∧ play n x v ≤ 2^n * x
  | 0, x, v, hx, _ => by simp [play, hx]
  | n+1, x, v, hx, hv => by
    simp only [play]
    split
    · exact ⟨le_rfl, by positivity⟩
    · rename_i c hc
      obtain ⟨h1, h2⟩ := pick_spec hc
      have c0 : 0 ≤ c := by rcases h2 with rfl | rfl <;> simp [hv 0]
      obtain ⟨a1, a2⟩ := play_bound n (x+c) (fun i => v i.succ) (by linarith) (fun i => hv _)
      refine ⟨a1, a2.trans ?_⟩
      rw [pow_succ]; nlinarith [pow_pos (two_pos (α := ℝ)) n]

lemma denom_round (N : ℕ) (j : Level N) : roundLevel N (denom N j : ℝ) = j := by
  apply Fin.ext
  simp only [roundLevel, denom]
  have := j.2
  rw [show ((j.val + 1 : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) from rfl, Nat.ceil_natCast]
  omega

/-- rounded value of a real -/
noncomputable def rd (N : ℕ) (a : ℝ) : ℝ := (denom N (roundLevel N a) : ℝ)

lemma rd_ge_one (N : ℕ) (a : ℝ) : 1 ≤ rd N a := by
  simp [rd, denom]

lemma rd_spec (N : ℕ) (a : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2^N) (ha : a ≤ k) :
    a ≤ rd N a ∧ rd N a ≤ k := by
  have hc : ⌈a⌉₊ ≤ k := Nat.ceil_le.mpr ha
  have h2 : 0 < 2^N := by positivity
  have : denom N (roundLevel N a) = max 1 ⌈a⌉₊ := by
    simp only [denom, roundLevel]; omega
  simp only [rd, this]
  constructor
  · push_cast
    exact (Nat.le_ceil a).trans (le_max_right _ _)
  · exact_mod_cast max_le hk1 hc

lemma rd_nat (N : ℕ) (a : ℝ) : ∃ k : ℕ, rd N a = k ∧ 1 ≤ k ∧ k ≤ 2^N := by
  refine ⟨denom N (roundLevel N a), rfl, by simp [denom], ?_⟩
  have := (roundLevel N a).2
  simp only [denom]; omega


lemma dom (N : ℕ) : ∀ (n : ℕ) (x y : ℝ) (v w : Fin n → ℝ × ℝ) (k : ℕ), n ≤ N → y = k → 1 ≤ k →
    k ≤ 2^(N-n) → x ≤ y → (∀ i, w i = (rd N (v i).1, rd N (v i).2)) → play n x v ≤ play n y w
  | 0, x, y, v, w, k, _, _, _, _, hxy, _ => by simpa [play] using hxy
  | n+1, x, y, v, w, k, hn, hy, hk1, hk2, hxy, hw => by
    have hwnn : ∀ i, 0 ≤ (w i).1 ∧ 0 ≤ (w i).2 := fun i => by
      rw [hw i]; exact ⟨by linarith [rd_ge_one N (v i).1], by linarith [rd_ge_one N (v i).2]⟩
    have hy0 : (0:ℝ) ≤ y := by rw [hy]; positivity
    conv_lhs => simp only [play]
    split
    · exact (play_bound (n+1) y w hy0 hwnn).1
    · rename_i c hc
      obtain ⟨hcx, hcab⟩ := pick_spec hc
      have hkN : k ≤ 2^N := hk2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      obtain ⟨r1, r2⟩ := rd_spec N c k hk1 hkN (by rw [← hy]; linarith)
      have hmem : rd N c = (w 0).1 ∨ rd N c = (w 0).2 := by
        rw [hw 0]; rcases hcab with rfl | rfl <;> simp
      obtain ⟨d, hd, hcd⟩ := pick_ge (x := y) (rd N c) hmem (by rw [hy]; exact r2)
      obtain ⟨hdy, hdab⟩ := pick_spec hd
      obtain ⟨m, hm, hm1, -⟩ : ∃ m : ℕ, d = m ∧ 1 ≤ m ∧ m ≤ 2^N := by
        rw [hw 0] at hdab
        rcases hdab with h | h <;> rw [h] <;> exact rd_nat N _
      have hmk : m ≤ k := by exact_mod_cast (hm ▸ hy ▸ hdy : (m:ℝ) ≤ k)
      simp only [play, hd]
      apply dom N n (x + c) (y + d) _ _ (k + m) (by omega) (by rw [hy, hm]; push_cast; ring)
        (by omega) _ (by linarith) (fun i => hw _)
      have : 2^(N-(n+1)) * 2 = 2^(N-n) := by
        rw [← pow_succ]; congr 1; omega
      omega

noncomputable def Rnd (n : ℕ) (v : Fin (2*n) → ℝ) : Fin (2*n) → Level n := fun i => roundLevel n (v i)

lemma score_le (two : Bool) (n : ℕ) (v : Fin (2*n) → ℝ) :
    score two n v ≤ discreteScore two n (Rnd n v) := by
  unfold discreteScore score
  apply dom n n 1 1 _ _ 1 le_rfl (by simp) le_rfl (by simp) le_rfl
  intro i
  cases two <;> rfl

lemma score_denom (two : Bool) (n : ℕ) (w : Fin (2*n) → Level n) :
    discreteScore two n (Rnd n (fun i => (denom n (w i) : ℝ))) = discreteScore two n w := by
  unfold Rnd
  simp only [denom_round]

lemma ds_bound (two : Bool) (n : ℕ) (w : Fin (2*n) → Level n) :
    0 ≤ discreteScore two n w ∧ discreteScore two n w ≤ 2^n := by
  have := play_bound n 1 (layers two n (fun i => (denom n (w i) : ℝ))) zero_le_one
    (fun i => by cases two <;> simp only [layers] <;> exact ⟨by positivity, by positivity⟩)
  simpa [discreteScore, score] using this

lemma meas_round (n : ℕ) : Measurable (roundLevel n) := by
  have : roundLevel n = (fun k : ℕ => (⟨min (k-1) (2^n-1), by
      have h : 0 < 2^n := Nat.two_pow_pos n
      exact (min_le_right _ _).trans_lt (by omega)⟩ : Level n)) ∘ (Nat.ceil : ℝ → ℕ) := rfl
  rw [this]
  exact measurable_from_nat.comp Nat.measurable_ceil

lemma meas_Rnd (n : ℕ) : Measurable (Rnd n) :=
  measurable_pi_lambda _ (fun i => (meas_round n).comp (measurable_pi_apply i))

lemma key_integral (two : Bool) (n : ℕ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∫ v, discreteScore two n (Rnd n v) ∂(Measure.pi (fun _ : Fin (2*n) => P)) =
      objective two n (fun i => (P.map (roundLevel n)).real {i}) := by
  have hmap : (Measure.pi (fun _ : Fin (2*n) => P)).map (Rnd n) =
      Measure.pi (fun _ : Fin (2*n) => P.map (roundLevel n)) := by
    have := Measure.pi_map_pi (μ := fun _ : Fin (2*n) => P) (f := fun _ => roundLevel n)
      (fun _ => (meas_round n).aemeasurable)
    exact this
  rw [← integral_map (meas_Rnd n).aemeasurable (by fun_prop), hmap,
    integral_fintype Integrable.of_finite]
  unfold objective iidYield
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [smul_eq_mul, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  rfl

noncomputable def qP (n : ℕ) (P : Measure ℝ) : Level n → ℝ := fun i => (P.map (roundLevel n)).real {i}

lemma ES_le (two : Bool) (n : ℕ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    expectedScore two n P ≤ objective two n (qP n P) := by
  unfold qP
  rw [← key_integral]
  unfold expectedScore
  have hg : Integrable (fun v => discreteScore two n (Rnd n v))
      (Measure.pi (fun _ : Fin (2*n) => P)) :=
    (Integrable.of_finite (μ := (Measure.pi (fun _ : Fin (2*n) => P)).map (Rnd n))
      (f := discreteScore two n)).comp_measurable (meas_Rnd n)
  by_cases hf : Integrable (score two n) (Measure.pi (fun _ : Fin (2*n) => P))
  · exact integral_mono hf hg (fun v => score_le two n v)
  · rw [integral_undef hf]
    exact integral_nonneg (fun v => (ds_bound two n _).1)

lemma qP_simplex (n : ℕ) (P : Measure ℝ) [IsProbabilityMeasure P] : simplex (qP n P) := by
  have : IsProbabilityMeasure (P.map (roundLevel n)) :=
    Measure.isProbabilityMeasure_map (meas_round n).aemeasurable
  refine ⟨fun i => measureReal_nonneg, ?_⟩
  unfold qP
  rw [sum_measureReal_singleton]
  simp

lemma roadLaw_prob (n : ℕ) (p : Level n → ℝ) (hp : simplex p) : IsProbabilityMeasure (roadLaw n p) := by
  constructor
  simp only [roadLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.1 i), hp.2, ENNReal.ofReal_one]

lemma qP_road (n : ℕ) (p : Level n → ℝ) (hp : simplex p) : qP n (roadLaw n p) = p := by
  funext i
  simp only [qP, measureReal_def]
  rw [Measure.map_apply (meas_round n) (measurableSet_singleton i)]
  simp only [roadLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Measure.dirac_apply' _ ((meas_round n) (measurableSet_singleton i))]
    simp [denom_round, hp.1 i]
  · intro j _ hj
    rw [Measure.dirac_apply' _ ((meas_round n) (measurableSet_singleton i))]
    simp [denom_round, hj]
  · simp

lemma ES_road (two : Bool) (n : ℕ) (p : Level n → ℝ) (hp : simplex p) :
    expectedScore two n (roadLaw n p) = objective two n p := by
  have := roadLaw_prob n p hp
  conv_rhs => rw [← qP_road n p hp]
  unfold qP
  rw [← key_integral]
  unfold expectedScore
  apply integral_congr_ae
  set S : Set ℝ := Set.range (fun j : Level n => (denom n j : ℝ)) with hS
  have hSm : MeasurableSet Sᶜ := (Set.finite_range _).measurableSet.compl
  have h1 : ∀ᵐ x ∂(roadLaw n p), x ∈ S := by
    rw [ae_iff]
    change roadLaw n p Sᶜ = 0
    simp only [roadLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [Measure.dirac_apply' _ hSm]
    simp [S]
  have h2 : ∀ᵐ v ∂(Measure.pi (fun _ : Fin (2*n) => roadLaw n p)), ∀ i, v i ∈ S :=
    ae_all_iff.2 (fun i => Measure.tendsto_eval_ae_ae.eventually h1)
  filter_upwards [h2] with v hv
  choose w hw using hv
  have : v = fun i => (denom n (w i) : ℝ) := funext (fun i => (hw i).symm)
  subst this
  rw [score_denom]
  rfl

lemma sum_prod_pow (n : ℕ) (r : Level n → ℝ) :
    ∑ v : Fin (2*n) → Level n, ∏ i, r (v i) = (∑ j, r j)^(2*n) := by
  rw [← Fintype.prod_sum (f := fun (_ : Fin (2*n)) j => r j)]
  simp

lemma grid_approx (two : Bool) (n K : ℕ) (hK : 0 < K) (q : Level n → ℝ) (hq : simplex q) :
    ∃ d : countGrid (Level n) K, objective two n q ≤
      objective two n (gridLaw K (fun i => (d.val i).val)) + (2*(n:ℝ))*(2:ℝ)^n*(2:ℝ)^n/K := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  set f : Level n → ℕ := fun i => ⌊(K:ℝ) * q i⌋₊ with hf
  set F : ℕ := ∑ i, f i with hF
  have hfle : ∀ i, (f i : ℝ) ≤ K * q i := fun i => Nat.floor_le (by have := hq.1 i; positivity)
  have hflt : ∀ i, (K:ℝ) * q i < f i + 1 := fun i => Nat.lt_floor_add_one _
  have hsumKq : ∑ i, (K:ℝ) * q i = K := by rw [← Finset.mul_sum, hq.2, mul_one]
  have hFK : F ≤ K := by
    have : (F:ℝ) ≤ K := by
      rw [hF]; push_cast; rw [← hsumKq]; exact Finset.sum_le_sum (fun i _ => hfle i)
    exact_mod_cast this
  have hKF : (K:ℝ) - F ≤ 2^n := by
    have : (K:ℝ) < F + 2^n := by
      rw [← hsumKq, hF]; push_cast
      calc ∑ i, (K:ℝ) * q i < ∑ i, ((f i : ℝ) + 1) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hflt i)
        _ = _ := by rw [Finset.sum_add_distrib]; simp
    linarith
  let i0 : Level n := ⟨0, Nat.two_pow_pos n⟩
  let d : Level n → ℕ := fun i => f i + if i = i0 then K - F else 0
  have hdsum : ∑ i, d i = K := by
    simp only [d, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    omega
  have hdle : ∀ i, d i < K + 1 := fun i => by
    have := Finset.single_le_sum (f := d) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  refine ⟨⟨fun i => ⟨d i, hdle i⟩, hdsum⟩, ?_⟩
  simp only
  set r : Level n → ℝ := fun i => (f i : ℝ) / K with hr
  have hr0 : ∀ i, 0 ≤ r i := fun i => by positivity
  have hrq : ∀ i, r i ≤ q i := fun i => by
    rw [hr, div_le_iff₀ hK']; linarith [hfle i]
  have hrg : ∀ i, r i ≤ gridLaw K (fun i => d i) i := fun i => by
    simp only [hr, gridLaw, d]
    gcongr
    simp
  have hsr : ∑ j, r j = (F:ℝ) / K := by
    rw [hr, ← Finset.sum_div, hF]; push_cast; rfl
  have hprod_q : ∀ v : Fin (2*n) → Level n, ∏ i, r (v i) ≤ ∏ i, q (v i) :=
    fun v => Finset.prod_le_prod (fun i _ => hr0 _) (fun i _ => hrq _)
  have hprod_g : ∀ v : Fin (2*n) → Level n, ∏ i, r (v i) ≤ ∏ i, gridLaw K (fun i => d i) (v i) :=
    fun v => Finset.prod_le_prod (fun i _ => hr0 _) (fun i _ => hrg _)
  have step1 : objective two n q ≤ ∑ v : Fin (2*n) → Level n,
      ((∏ i, r (v i)) * discreteScore two n v + (∏ i, q (v i) - ∏ i, r (v i)) * 2^n) := by
    unfold objective iidYield
    refine Finset.sum_le_sum (fun v _ => ?_)
    have := ds_bound two n v
    have := hprod_q v
    nlinarith
  have step2 : ∑ v : Fin (2*n) → Level n, (∏ i, r (v i)) * discreteScore two n v ≤
      objective two n (gridLaw K (fun i => d i)) := by
    unfold objective iidYield
    refine Finset.sum_le_sum (fun v _ => ?_)
    exact mul_le_mul_of_nonneg_right (hprod_g v) (ds_bound two n v).1
  have step3 : ∑ v : Fin (2*n) → Level n, (∏ i, q (v i) - ∏ i, r (v i)) * (2:ℝ)^n =
      (1 - ((F:ℝ)/K)^(2*n)) * 2^n := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_prod_pow, sum_prod_pow, hq.2, hsr, one_pow]
  have hb : 1 - ((F:ℝ)/K)^(2*n) ≤ (2*n) * ((K - F)/K) := by
    have h0 : (0:ℝ) ≤ F / K := by positivity
    have := one_add_mul_sub_le_pow (a := (F:ℝ)/K) (by linarith) (2*n)
    have e : ((K:ℝ) - F)/K = 1 - F/K := by field_simp
    rw [e]; push_cast at this; linarith
  rw [Finset.sum_add_distrib, step3] at step1
  have h4 : (2*(n:ℝ)) * ((K - F)/K) * 2^n ≤ (2*(n:ℝ))*(2:ℝ)^n*(2:ℝ)^n/K := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have : (0:ℝ) ≤ 2*n := by positivity
    have : (0:ℝ) ≤ (K:ℝ)⁻¹ := by positivity
    have : (0:ℝ) < 2^n := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hKF (mul_nonneg (mul_nonneg ‹(0:ℝ) ≤ 2*n› this.le) ‹(0:ℝ) ≤ (K:ℝ)⁻¹›)]
  have h5 : (1 - ((F:ℝ)/K)^(2*n)) * 2^n ≤ (2*(n:ℝ)) * ((K - F)/K) * 2^n :=
    mul_le_mul_of_nonneg_right hb (by positivity)
  linarith

end OMA.S_mo_449250

namespace OMA.S_mo_449250
open MeasureTheory

lemma exists_max (two : Bool) (n : ℕ) :
    ∃ p, simplex p ∧ ∀ q, simplex q → objective two n q ≤ objective two n p := by
  have hc : Continuous (objective two n) := by
    unfold objective iidYield; fun_prop
  have hne : (stdSimplex ℝ (Level n)).Nonempty :=
    ⟨_, single_mem_stdSimplex ℝ (⟨0, Nat.two_pow_pos n⟩ : Level n)⟩
  obtain ⟨p, hp, hmax⟩ := (isCompact_stdSimplex (𝕜 := ℝ) (ι := Level n)).exists_isMaxOn hne
    hc.continuousOn
  exact ⟨p, hp, fun q hq => hmax hq⟩

end OMA.S_mo_449250

open OMA.S_mo_449250 in
theorem OMA.solution : type_of% @OMA.S_mo_449250.main := by
  intro two n
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p, hp, hmax⟩ := exists_max two n
    refine ⟨p, hp, roadLaw_prob n p hp, ES_road two n p hp, fun P hP => ?_⟩
    rw [ES_road two n p hp]
    exact (ES_le two n P).trans (hmax _ (qP_simplex n P))
  · intro p hp
    constructor
    · intro hmax P hP
      rw [ES_road two n p hp]
      exact (ES_le two n P).trans (hmax _ (qP_simplex n P))
    · intro h q hq
      have := roadLaw_prob n q hq
      have := h _ this
      rwa [ES_road two n p hp, ES_road two n q hq] at this
  · intro K hK
    have : Finite (countGrid (Level n) K) := by
      unfold countGrid; infer_instance
    have : Nonempty (countGrid (Level n) K) := by
      obtain ⟨d, -⟩ := grid_approx two n K hK _ (qP_simplex n (MeasureTheory.Measure.dirac (0:ℝ)))
      exact ⟨d⟩
    obtain ⟨c, hc⟩ := Finite.exists_max
      (fun d : countGrid (Level n) K => objective two n (gridLaw K (fun i => (d.val i).val)))
    refine ⟨c, hc, fun P hP => ?_⟩
    obtain ⟨d, hd⟩ := grid_approx two n K hK _ (qP_simplex n P)
    have := hc d
    have := ES_le two n P
    linarith
