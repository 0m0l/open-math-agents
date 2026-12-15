import OMAStatements.S_mo_250839

/- Crux. For every measurable space Ω, every probability-preserving system W on Ω,
   every measurable p : Ω → Fin 2, and every d n : ℕ, there exists a function
   g : (Fin n → Fin 2) → (Fin d → Fin 2) for which the W.μ-probability of
   {x | (fun i : Fin d => p ((W.T^[i.val]) x)) ≠
        g (fun i : Fin n => p ((W.T^[i.val]) ((W.T^[d]) x)))}
   is at most blockEntropy W p (d+n) minus blockEntropy W p n. The predictor chooses
   a most probable prefix in each suffix fiber. The bound uses log t ≤ t−1. -/

open OMA.S_mo_250839 MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open Set Filter Function

namespace OMA.Mo250839

private noncomputable def finiteEntropy {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    (μ : Measure Ω) (f : Ω → A) : ℝ :=
  ∑ a, Real.negMulLog (μ.real (f ⁻¹' {a}))

private lemma mode_bound {A : Type*} [Fintype A] (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (m : A) (hm : ∀ a, p a ≤ p m) :
    (∑ a, p a) - p m ≤ (∑ a, Real.negMulLog (p a)) - Real.negMulLog (∑ a, p a) := by
  classical
  let q := ∑ a, p a
  have hle (a : A) : p a ≤ q := Finset.single_le_sum (fun b _ => hp b) (Finset.mem_univ a)
  by_cases hq : q = 0
  · have hzero (a : A) : p a = 0 := le_antisymm (hq ▸ hle a) (hp a)
    simp [hzero]
  have hpos : 0 < q := lt_of_le_of_ne (Finset.sum_nonneg fun a _ => hp a) (Ne.symm hq)
  have ht (a : A) :
      p a * (1 - p m / q) ≤ Real.negMulLog (p a) + p a * Real.log q := by
    by_cases ha : p a = 0
    · simp [ha]
    have hap : 0 < p a := lt_of_le_of_ne (hp a) (Ne.symm ha)
    have hh := Real.log_le_sub_one_of_pos (div_pos hap hpos)
    rw [Real.log_div ha hq] at hh
    have hd := div_le_div_of_nonneg_right (hm a) hpos.le
    have h := mul_le_mul_of_nonneg_left (show 1 - p m / q ≤ Real.log q - Real.log (p a) by linarith) (hp a)
    unfold Real.negMulLog
    linarith only [h]
  have h := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => ht a)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at h
  change q * (1 - p m / q) ≤ _ + q * Real.log q at h
  have he : q * (1 - p m / q) = q - p m := by field_simp
  rw [he] at h
  rw [Real.negMulLog, neg_mul, sub_neg_eq_add]
  exact h

private lemma finite_prediction {Ω A B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {a : Ω → A} {b : Ω → B}
    (ha : Measurable a) (hb : Measurable b) :
    ∃ g : B → A, μ.real {x | a x ≠ g (b x)} ≤
      finiteEntropy μ (fun x => (b x, a x)) - finiteEntropy μ b := by
  classical
  let f := fun x => (b x, a x)
  have hf : Measurable f := hb.prodMk ha
  let p := fun j i => μ.real (f ⁻¹' {(j, i)})
  have hq (j : B) : (∑ i, p j i) = μ.real (b ⁻¹' {j}) := by
    let e : A ↪ B × A := ⟨fun i => (j,i), fun _ _ h => (Prod.mk.inj h).2⟩
    have h := sum_measureReal_preimage_singleton (μ := μ) (f := f)
      (Finset.univ.map e) (fun y _ => hf (measurableSet_singleton y))
    rw [Finset.sum_map] at h
    have he : f ⁻¹' (↑(Finset.univ.map e) : Set (B × A)) = b ⁻¹' {j} := by
      ext x
      change (b x, a x) ∈ Finset.univ.map e ↔ b x = j
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        exact (Prod.mk.inj hi).1.symm
      · intro hx
        exact ⟨a x, Prod.ext hx.symm rfl⟩
    rw [he] at h
    exact h
  have hm (j : B) : ∃ i, ∀ i', p j i' ≤ p j i := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (p j) Finset.univ_nonempty
    exact ⟨i, fun i' => hi i' (Finset.mem_univ _)⟩
  choose g hg using hm
  refine ⟨g, ?_⟩
  have hc : (∑ j, p j (g j)) = μ.real {x | a x = g (b x)} := by
    let e : B ↪ B × A := ⟨fun j => (j,g j), fun _ _ h => (Prod.mk.inj h).1⟩
    have h := sum_measureReal_preimage_singleton (μ := μ) (f := f)
      (Finset.univ.map e) (fun y _ => hf (measurableSet_singleton y))
    rw [Finset.sum_map] at h
    have he : f ⁻¹' (↑(Finset.univ.map e) : Set (B × A)) = {x | a x = g (b x)} := by
      ext x
      change (b x, a x) ∈ Finset.univ.map e ↔ a x = g (b x)
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj⟩
        have hh : j = b x ∧ g j = a x := Prod.mk.inj hj
        exact hh.2.symm.trans (congrArg g hh.1)
      · intro hx
        exact ⟨b x, Prod.ext rfl hx.symm⟩
    rw [he] at h
    exact h
  have hs : (∑ j, μ.real (b ⁻¹' {j})) = 1 := by
    simpa using sum_measureReal_preimage_singleton (μ := μ) (f := b) Finset.univ
      (fun j _ => hb (measurableSet_singleton j))
  have hcompl : μ.real {x | a x ≠ g (b x)} = 1 - μ.real {x | a x = g (b x)} :=
    probReal_compl_eq_one_sub (μ := μ) (measurableSet_eq_fun ha ((measurable_of_finite g).comp hb))
  have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
    mode_bound (p j) (fun _ => measureReal_nonneg) (g j) (hg j))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h
  simpa only [hq, hc, hs, ← hcompl, finiteEntropy, Fintype.sum_prod_type] using h

private def word {Ω : Type*} [MeasurableSpace Ω] (W : System Ω)
    {k : ℕ} (p : Ω → Fin k) (n : ℕ) (x : Ω) : Fin n → Fin k :=
  fun i => p ((W.T^[i.val]) x)

private lemma word_measurable {Ω : Type*} [MeasurableSpace Ω] (W : System Ω)
    {k : ℕ} {p : Ω → Fin k} (hp : Measurable p) (n : ℕ) : Measurable (word W p n) :=
  measurable_pi_lambda _ fun i => hp.comp (W.preserving.measurable.iterate i.val)

private lemma block_eq {Ω : Type*} [MeasurableSpace Ω] (W : System Ω)
    {k : ℕ} (p : Ω → Fin k) (n : ℕ) :
    blockEntropy W p n = finiteEntropy W.μ (word W p n) := by
  unfold blockEntropy finiteEntropy
  congr with i
  congr 2
  exact Set.ext fun x => by simp [word, funext_iff]

private lemma finiteEntropy_relabel {Ω A B : Type*} [MeasurableSpace Ω]
    [Fintype A] [Fintype B] (μ : Measure Ω) (f : Ω → A) (e : A ≃ B) :
    finiteEntropy μ (e ∘ f) = finiteEntropy μ f := by
  unfold finiteEntropy
  apply Fintype.sum_equiv e.symm
  intro b
  congr 2
  ext x
  simp [Equiv.apply_eq_iff_eq_symm_apply]

private lemma finiteEntropy_factor {Ω Δ A : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    {μ : Measure Ω} {ν : Measure Δ} {f : Ω → Δ}
    (hf : MeasurePreserving f μ ν) {p : Δ → A} (hp : Measurable p) :
    finiteEntropy μ (p ∘ f) = finiteEntropy ν p := by
  unfold finiteEntropy
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg Real.negMulLog
    (hf.measureReal_preimage (hp (measurableSet_singleton a)).nullMeasurableSet)

private lemma block_prediction {Ω : Type*} [MeasurableSpace Ω] (W : System Ω)
    {p : Ω → Fin 2} (hp : Measurable p) (d n : ℕ) :
    ∃ g : (Fin n → Fin 2) → (Fin d → Fin 2),
      W.μ.real {x | word W p d x ≠ g (word W p n ((W.T^[d]) x))} ≤
        blockEntropy W p (d + n) - blockEntropy W p n := by
  letI := W.probability
  let a := word W p d
  let b := word W p n ∘ W.T^[d]
  obtain ⟨g, hg⟩ := finite_prediction W.μ (word_measurable W hp d)
    ((word_measurable W hp n).comp (W.preserving.measurable.iterate d))
  refine ⟨g, ?_⟩
  change W.μ.real {x | a x ≠ g (b x)} ≤ _ at hg
  have hb := finiteEntropy_factor (W.preserving.iterate d) (word_measurable W hp n)
  let e : (Fin n → Fin 2) × (Fin d → Fin 2) ≃ (Fin (d + n) → Fin 2) :=
    (Equiv.prodComm _ _).trans (Fin.appendEquiv d n)
  have he : e ∘ (fun x => (b x, a x)) = word W p (d+n) := by
    funext x i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [e, a, word]
    · simp [e, b, word, Nat.add_comm d, Function.iterate_add_apply]
  have h := finiteEntropy_relabel W.μ (fun x => (b x, a x)) e
  rw [he] at h
  rw [← h, hb] at hg
  simpa only [block_eq, a, b, Function.comp_apply] using hg

private noncomputable def bernoulli {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] : System (ℕ → A) where
  μ := Measure.infinitePi fun _ => ν
  probability := inferInstance
  T x i := x (i + 1)
  preserving := ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj
    (fun _ _ h => Nat.add_right_cancel h)⟩

private lemma bernoulli_iterate {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] (n : ℕ) (x : ℕ → A) (j : ℕ) :
    ((bernoulli ν).T^[n]) x j = x (j + n) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((bernoulli ν).T^[n]) x (j + 1) = _
    rw [ih]
    congr 1
    omega

private lemma factor_word {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {X : System A} {Y : System B} {f : A → B} (hf : IsFactorMap X Y f)
    (n : ℕ) : f ∘ X.T^[n] =ᵐ[X.μ] Y.T^[n] ∘ f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := X.preserving.quasiMeasurePreserving.ae_eq_comp ih
    filter_upwards [h, hf.2] with x hx hx'
    simpa only [Function.comp_apply, Function.iterate_succ_apply] using
      hx.trans (congrArg (Y.T^[n]) hx')

private lemma rate_le_entropy {Ω : Type*} [MeasurableSpace Ω] (W : System Ω)
    {k : ℕ} {p : Ω → Fin k} (hp : Measurable p) :
    (⨅ n : ℕ, ENNReal.ofReal (blockEntropy W p (n + 1) / (n + 1 : ℕ))) ≤ entropy W := by
  unfold entropy
  exact le_iSup_of_le k (le_iSup_of_le ⟨p, hp⟩ le_rfl)

private lemma low_increment {Ω : Type*} [MeasurableSpace Ω] (W : System Ω)
    {p : Ω → Fin 2} (hp : Measurable p) (h₁ : 0 < blockEntropy W p 1)
    (hz : entropy W = 0) {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, blockEntropy W p (d+n) - blockEntropy W p n < ε := by
  let H := blockEntropy W p
  change ∃ n, H (d+n) - H n < ε
  have hsmall (n : ℕ) : H 1 ≤ H (n + 1) := by
    obtain ⟨g, hg⟩ := block_prediction W hp n 1
    have h := measureReal_nonneg.trans hg
    linarith
  by_contra! h
  let c : ℝ := min (H 1) ε / d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : 0 < c := div_pos (lt_min h₁ hε) hd'
  have hcd : c * d = min (H 1) ε := div_mul_cancel₀ _ hd'.ne'
  have hlinear (n : ℕ) : c * n ≤ H n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : d ≤ n
      · have ha := h (n-d)
        rw [Nat.add_sub_of_le hn] at ha
        have hi := ih (n-d) (by omega)
        have hh : (n : ℝ) = (d : ℝ) + ((n-d : ℕ) : ℝ) := by
          exact_mod_cast (Nat.add_sub_of_le hn).symm
        rw [hh, mul_add, hcd]
        linarith [min_le_right (H 1) ε]
      · cases n with
        | zero =>
          simp only [Nat.cast_zero, mul_zero]
          exact Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg measureReal_nonneg
            (by
              letI := W.probability
              simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := W.μ)))
        | succ n =>
          calc
            c * (n+1 : ℕ) ≤ c * d :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast le_of_lt (Nat.lt_of_not_ge hn)) hc.le
            _ ≤ H 1 := hcd.le.trans (min_le_left _ _)
            _ ≤ H (n+1) := hsmall n
  have hr : ENNReal.ofReal c ≤ entropy W := by
    apply le_trans _ (rate_le_entropy W hp)
    apply le_iInf
    intro n
    apply ENNReal.ofReal_le_ofReal
    have hn : (0 : ℝ) < (n+1 : ℕ) := by positivity
    exact (le_div_iff₀ hn).2 (hlinear (n+1))
  rw [hz] at hr
  exact (ENNReal.ofReal_pos.mpr hc).not_ge hr

private abbrev coordinateSpace {A : Type*} [m : MeasurableSpace A] (i : ℕ) :
    MeasurableSpace (ℕ → A) :=
  m.comap (fun x : ℕ → A => x i)

private abbrev tailSpace {A : Type*} [MeasurableSpace A] (d : ℕ) :
    MeasurableSpace (ℕ → A) :=
  ⨆ i ≥ d, coordinateSpace i

set_option maxHeartbeats 1000000 in
private lemma bernoulli_isK {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] : IsK (bernoulli ν) := by
  classical
  intro Δ _ W f hf hn
  by_contra! he
  have hz : entropy W = 0 := le_antisymm he bot_le
  letI := W.probability
  obtain ⟨s, hs, h₀, h₁⟩ := hn
  let p : Δ → Fin 2 := fun y => if y ∈ s then 1 else 0
  have hp : Measurable p := Measurable.ite hs measurable_const measurable_const
  have hps (y : Δ) : p y = 1 ↔ y ∈ s := by
    simp [p]
  have hpositive : 0 < blockEntropy W p 1 := by
    let b : Fin 1 → Fin 2 := fun _ => 1
    have hb : {y | ∀ i : Fin 1, p ((W.T^[i.val]) y) = b i} = s := by
      ext y
      simp [b, Fin.forall_fin_one, hps]
    have hterm : 0 < Real.negMulLog (W.μ.real s) := by
      have hpos := ENNReal.toReal_pos h₀.ne' (measure_ne_top W.μ s)
      have hlt : W.μ.real s < 1 := by
        simpa [measureReal_def] using ENNReal.toReal_strict_mono ENNReal.one_ne_top h₁
      simpa only [Real.negMulLog, neg_mul, measureReal_def] using
        neg_pos.mpr (mul_neg_of_pos_of_neg hpos (Real.log_neg hpos hlt))
    apply hterm.trans_le
    rw [← hb]
    unfold blockEntropy
    refine Finset.single_le_sum
      (f := fun a : Fin 1 → Fin 2 => Real.negMulLog
        (W.μ.real {y | ∀ i : Fin 1, p ((W.T^[i.val]) y) = a i}))
      (fun a _ => Real.negMulLog_nonneg measureReal_nonneg ?_) (Finset.mem_univ b)
    simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := W.μ))
  let X := bernoulli ν
  let S := f ⁻¹' s
  let error (t : Set (ℕ → A)) := {x | ¬ (x ∈ S ↔ x ∈ t)}
  have htail (d : ℕ) : @Measurable _ _ (tailSpace d) inferInstance (X.T^[d]) := by
    refine @measurable_pi_lambda (ℕ → A) ℕ (fun _ => A) (tailSpace d)
      (fun _ => inferInstance) _ (fun i => ?_)
    simp only [X, bernoulli_iterate]
    apply Measurable.of_comap_le
    exact le_iSup_of_le (i+d) (le_iSup_of_le (by omega : d ≤ i+d) le_rfl)
  have approx (j : ℕ) : ∃ t, MeasurableSet[tailSpace (j+1)] t ∧
      X.μ (error t) ≤ (2⁻¹ : ℝ≥0∞)^j := by
    let d := j+1
    let ε := ((2⁻¹ : ℝ≥0∞)^j).toReal
    have hε : 0 < ε := by
      simp only [ε, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      positivity
    obtain ⟨n, hinc⟩ := low_increment W hp hpositive hz (Nat.succ_pos j) hε
    obtain ⟨g, hg⟩ := block_prediction W hp d n
    let k : Fin d := ⟨0, Nat.succ_pos j⟩
    let pred : Δ → Fin 2 := fun y => g (word W p n y) k
    have hpred : Measurable pred := (measurable_of_finite (fun w => g w k)).comp
      (word_measurable W hp n)
    let t : Set (ℕ → A) := {x | pred (f ((X.T^[d]) x)) = 1}
    refine ⟨t, ((hpred.comp hf.1.measurable).comp (htail d)) (measurableSet_singleton 1), ?_⟩
    let bad : Set Δ := {y | word W p d y ≠ g (word W p n ((W.T^[d]) y))}
    have hbad : MeasurableSet bad := (measurableSet_eq_fun (word_measurable W hp d)
      ((measurable_of_finite g).comp
        ((word_measurable W hp n).comp (W.preserving.measurable.iterate d)))).compl
    have hsub : error t ≤ᵐ[X.μ] f ⁻¹' bad := by
      filter_upwards [factor_word hf d] with x hx hxt
      intro hgood
      have hh := congrFun hgood k
      change p (f x) = pred ((W.T^[d]) (f x)) at hh
      change f ((X.T^[d]) x) = (W.T^[d]) (f x) at hx
      change ¬ (f x ∈ s ↔ pred (f ((X.T^[d]) x)) = 1) at hxt
      exact hxt (by rw [hx, ← hh, hps])
    apply (measure_mono_ae hsub).trans
    rw [hf.1.measure_preimage hbad.nullMeasurableSet]
    apply (ENNReal.toReal_le_toReal (measure_ne_top W.μ bad) (by finiteness)).mp
    exact hg.trans hinc.le
  choose t ht htbound using approx
  have hsum : (∑' j, X.μ (error (t j))) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum htbound)
    rw [ENNReal.tsum_geometric_two]
    exact ENNReal.ofNat_ne_top
  let lim := limsup t atTop
  have hm : MeasurableSet[limsup (coordinateSpace (A := A)) atTop] lim := by
    rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
    intro j
    change MeasurableSet[tailSpace j] (limsup t atTop)
    rw [← limsup_nat_add t j]
    refine @MeasurableSet.measurableSet_limsup _ (tailSpace j) _ (fun i => ?_)
    have hle : tailSpace (i+j+1) ≤ tailSpace (A := A) j := by
      refine iSup_le fun k => iSup_le fun hk => ?_
      exact le_iSup_of_le k (le_iSup_of_le (by omega : j ≤ k) le_rfl)
    exact hle _ (ht (i+j))
  have hae : S =ᵐ[X.μ] lim := by
    refine eventuallyEq_set.2 ?_
    filter_upwards [ae_eventually_notMem hsum] with x hx
    change x ∈ S ↔ x ∈ limsup t atTop
    rw [Filter.mem_limsup_iff_frequently_mem]
    have hh : ∀ᶠ j in atTop, x ∈ t j ↔ x ∈ S := by
      filter_upwards [hx] with j hj
      exact (not_not.mp hj).symm
    exact (frequently_congr hh).trans frequently_const |>.symm
  have hi : iIndep (coordinateSpace (A := A)) X.μ :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hl (n : ℕ) : coordinateSpace (A := A) n ≤ (inferInstance : MeasurableSpace (ℕ → A)) :=
    (measurable_pi_apply (X := fun _ : ℕ => A) n).comap_le
  have h01 := measure_zero_or_one_of_measurableSet_limsup_atTop hl hi hm
  rw [← measure_congr hae, hf.1.measure_preimage hs.nullMeasurableSet] at h01
  exact h01.elim (fun h => h₀.ne' h) (fun h => h₁.ne h)

private noncomputable def coin : Measure (Fin 2) := (PMF.uniformOfFintype (Fin 2)).toMeasure

private noncomputable instance : IsProbabilityMeasure coin :=
  inferInstanceAs (IsProbabilityMeasure (PMF.uniformOfFintype (Fin 2)).toMeasure)

private lemma coin_singleton (i : Fin 2) : coin {i} = (2 : ℝ≥0∞)⁻¹ := by
  rw [coin, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]
  rfl

private noncomputable def grid : System (ℕ → ℕ → Fin 2) :=
  bernoulli (Measure.infinitePi fun _ => coin)

private lemma row_mass (m : ℕ) (b : Fin m → Fin 2) :
    (Measure.infinitePi fun _ : ℕ => coin) {x | ∀ j : Fin m, x j.val = b j} =
      (2⁻¹ : ℝ≥0∞)^m := by
  let R : (ℕ → Fin 2) → (Fin m → Fin 2) := fun x j => x j.val
  have hR : MeasurePreserving R (Measure.infinitePi fun _ : ℕ => coin)
      (Measure.infinitePi fun _ : Fin m => coin) :=
    ⟨measurable_pi_lambda _ fun j => measurable_pi_apply j.val,
      Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective⟩
  let S : Set (Fin m → Fin 2) := Set.univ.pi (fun j => {b j})
  have hs : MeasurableSet S := MeasurableSet.univ_pi fun j => measurableSet_singleton (b j)
  have he : {x : ℕ → Fin 2 | ∀ j : Fin m, x j.val = b j} = R ⁻¹' S := by
    ext x
    simp [R, S]
  rw [he, hR.measure_preimage hs.nullMeasurableSet]
  have h := Measure.infinitePi_pi (fun _ : Fin m => coin)
    (s := Finset.univ) (t := fun j => {b j}) (fun j _ => measurableSet_singleton (b j))
  simpa [S, coin_singleton] using h

private lemma grid_word_mass (m n : ℕ) (b : Fin n → Fin m → Fin 2) :
    grid.μ {x | ∀ i : Fin n, ∀ j : Fin m, x i.val j.val = b i j} =
      (2⁻¹ : ℝ≥0∞)^(m*n) := by
  let R : (ℕ → ℕ → Fin 2) → (Fin n → ℕ → Fin 2) := fun x i => x i.val
  let ν := Measure.infinitePi fun _ : ℕ => coin
  have hR : MeasurePreserving R grid.μ (Measure.infinitePi fun _ : Fin n => ν) :=
    ⟨measurable_pi_lambda _ fun i => measurable_pi_apply i.val,
      Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective⟩
  let U (i : Fin n) : Set (ℕ → Fin 2) := {y | ∀ j : Fin m, y j.val = b i j}
  have hu (i : Fin n) : MeasurableSet (U i) := by
    change MeasurableSet {y : ℕ → Fin 2 | ∀ j : Fin m, y j.val = b i j}
    rw [show {y : ℕ → Fin 2 | ∀ j : Fin m, y j.val = b i j} =
      ⋂ j : Fin m, (fun y : ℕ → Fin 2 => y j.val) ⁻¹' {b i j} by ext y; simp]
    exact MeasurableSet.iInter fun j => (measurable_pi_apply j.val) (measurableSet_singleton _)
  have he : {x : ℕ → ℕ → Fin 2 | ∀ i : Fin n, ∀ j : Fin m, x i.val j.val = b i j} =
      R ⁻¹' (Set.univ.pi U) := by
    ext x
    simp [R, U]
  rw [he, hR.measure_preimage (MeasurableSet.univ_pi hu).nullMeasurableSet, pow_mul]
  have h := Measure.infinitePi_pi (fun _ : Fin n => ν) (s := Finset.univ)
    (t := U) (fun i _ => hu i)
  simpa [ν, U, row_mass] using h

private lemma grid_entropy : entropy grid = ∞ := by
  classical
  have hr (m : ℕ) : ENNReal.ofReal (m * Real.log 2) ≤ entropy grid := by
    let e : (Fin m → Fin 2) ≃ Fin (2^m) :=
      (Fintype.equivFin _).trans (finCongr (by simp))
    let p : (ℕ → ℕ → Fin 2) → Fin (2^m) := fun x => e (fun j => x 0 j.val)
    have hp : Measurable p := (measurable_of_finite e).comp
      (measurable_pi_lambda _ fun j => (measurable_pi_apply j.val).comp (measurable_pi_apply 0))
    have he (n : ℕ) : blockEntropy grid p n = (m*n : ℕ) * Real.log 2 := by
      have hmass (b : Fin n → Fin (2^m)) :
          grid.μ {x | ∀ i : Fin n, p ((grid.T^[i.val]) x) = b i} =
            (2⁻¹ : ℝ≥0∞)^(m*n) := by
        convert grid_word_mass m n (fun i => e.symm (b i)) using 2
        ext x
        simp [p, grid, bernoulli_iterate, Equiv.apply_eq_iff_eq_symm_apply, funext_iff]
      unfold blockEntropy
      simp only [measureReal_def, hmass, ENNReal.toReal_pow, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      rw [Real.negMulLog, Real.log_pow, Real.log_inv, inv_pow]
      field_simp
    have hn (n : ℕ) : blockEntropy grid p (n + 1) / (n + 1 : ℕ) = m * Real.log 2 := by
      rw [he, Nat.cast_mul]
      have hh : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    apply le_trans _ (rate_le_entropy grid hp)
    exact le_iInf fun n => by rw [hn n]
  apply top_unique
  by_contra! h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt ((entropy grid).toReal / Real.log 2)
  have hh := ENNReal.toReal_mono h.ne (hr m)
  rw [ENNReal.toReal_ofReal (by positivity)] at hh
  exact (not_lt_of_ge hh) ((div_lt_iff₀ hl).mp hm)

private lemma no_iso_prod_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (X : System α) (Y : System β) (h : X.Nontrivial) :
    ¬ IsFactorIsomorphism (X.prod Y) Y Prod.snd := by
  letI := X.probability
  letI := Y.probability
  obtain ⟨s, hs, hs0, hs1⟩ := h
  intro hi
  obtain ⟨t, ht, he⟩ := hi.2 (s ×ˢ Set.univ) (hs.prod MeasurableSet.univ)
  change s ×ˢ Set.univ =ᵐ[X.μ.prod Y.μ] Prod.snd ⁻¹' t at he
  have e : Prod.snd ⁻¹' t = (Set.univ : Set α) ×ˢ t := by ext x; simp
  rw [e] at he
  have h1 := measure_congr he
  rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul] at h1
  have h2 := measure_congr (ae_eq_set_inter he (ae_eq_refl (s ×ˢ (Set.univ : Set β))))
  rw [inter_self, Set.prod_inter_prod, Set.univ_inter, Set.inter_univ,
    Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, ← h1] at h2
  have hh := congrArg ENNReal.toReal h2
  have hfinite : X.μ s ≠ ∞ := measure_ne_top _ _
  rw [ENNReal.toReal_mul] at hh
  have hpos := ENNReal.toReal_pos hs0.ne' hfinite
  have hlt : (X.μ s).toReal < 1 := by
    simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hs1
  nlinarith

private lemma factor_comp {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {X : System A} {Y : System B} {Z : System C} {f : A → B} {g : B → C}
    (hf : IsFactorMap X Y f) (hg : IsFactorMap Y Z g) : IsFactorMap X Z (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, ?_⟩
  filter_upwards [hf.2, hf.1.quasiMeasurePreserving.ae_eq_comp hg.2] with x h₁ h₂
  exact (congrArg g h₁).trans h₂

private noncomputable def transport {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (X : System A) (e : A ≃ᵐ B) : System B := by
  letI := X.probability
  let he : MeasurePreserving e X.μ (X.μ.map e) := ⟨e.measurable, rfl⟩
  exact ⟨X.μ.map e, Measure.isProbabilityMeasure_map e.measurable.aemeasurable,
    e ∘ X.T ∘ e.symm, he.comp (X.preserving.comp (he.symm e))⟩

private lemma transport_to {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (X : System A) (e : A ≃ᵐ B) : IsFactorMap X (transport X e) e := by
  refine ⟨⟨e.measurable, rfl⟩, ae_of_all _ ?_⟩
  intro x
  simp [transport, Function.comp_def]

private lemma transport_from {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (X : System A) (e : A ≃ᵐ B) : IsFactorMap (transport X e) X e.symm := by
  refine ⟨(transport_to X e).1.symm e, ae_of_all _ ?_⟩
  intro x
  simp [transport, Function.comp_def]

private lemma transport_nontrivial {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {X : System A} (e : A ≃ᵐ B) (h : X.Nontrivial) : (transport X e).Nontrivial := by
  obtain ⟨s, hs, h₀, h₁⟩ := h
  refine ⟨e.symm ⁻¹' s, e.symm.measurable hs, ?_⟩
  rw [(transport_from X e).1.measure_preimage hs.nullMeasurableSet]
  exact ⟨h₀, h₁⟩

private lemma factor_snd {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (X : System A) (Y : System B) : IsFactorMap (X.prod Y) Y Prod.snd := by
  letI := X.probability
  letI := Y.probability
  exact ⟨measurePreserving_snd, by rfl⟩

private lemma coin_nontrivial : (bernoulli coin).Nontrivial := by
  refine ⟨(fun x : ℕ → Fin 2 => x 0) ⁻¹' {(0 : Fin 2)},
    (measurable_pi_apply 0) (measurableSet_singleton _), ?_⟩
  have hm := (measurePreserving_eval_infinitePi (fun _ : ℕ => coin) 0).measure_preimage
    (measurableSet_singleton (0 : Fin 2)).nullMeasurableSet
  change Measure.infinitePi (fun _ : ℕ => coin) _ = _ at hm
  change 0 < Measure.infinitePi (fun _ : ℕ => coin) _ ∧
    Measure.infinitePi (fun _ : ℕ => coin) _ < 1
  rw [hm, coin_singleton]
  norm_num

private lemma entropy_of_factor {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {X : System A} {Y : System B} {f : A → B} (hf : IsFactorMap X Y f) :
    entropy Y ≤ entropy X := by
  refine iSup_le fun k => iSup_le fun p => ?_
  let q : {q : A → Fin k // Measurable q} := ⟨p.1 ∘ f, p.2.comp hf.1.measurable⟩
  apply le_trans _ (rate_le_entropy X q.2)
  have he (n : ℕ) : blockEntropy Y p.1 n = blockEntropy X q.1 n := by
    rw [block_eq, block_eq, ← finiteEntropy_factor hf.1 (word_measurable Y p.2 n)]
    unfold finiteEntropy
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    apply measureReal_congr
    have hh := ae_all_iff.mpr (fun i : Fin n => factor_word hf i.val)
    filter_upwards [hh] with x hx
    change (word Y p.1 n (f x) ∈ {a}) = (word X q.1 n x ∈ {a})
    congr 1
    funext i
    exact congrArg p.1 (hx i).symm
  simp only [he, le_refl]

end OMA.Mo250839

open OMA.Mo250839 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250839.main) := by
  intro h
  let X := transport (bernoulli coin) MeasurableEquiv.ulift.symm
  let Y := transport grid MeasurableEquiv.ulift.symm
  have hK : IsK X := fun W f hf hn =>
    bernoulli_isK coin W _ (factor_comp (transport_to _ _) hf) hn
  have hnon : X.Nontrivial := transport_nontrivial _ coin_nontrivial
  have hp : ¬ IsFactorIsomorphism (X.prod Y) Y Prod.snd := no_iso_prod_snd X Y hnon
  have hrel := h X Y hK hp
  let e : _ ≃ᵐ ULift ((ℕ → Fin 2) × (ℕ → ℕ → Fin 2)) :=
    (MeasurableEquiv.ulift.prodCongr MeasurableEquiv.ulift).trans MeasurableEquiv.ulift.symm
  let Z := transport (X.prod Y) e
  let g := Prod.snd ∘ e.symm
  have hf : IsFactorMap (X.prod Y) Z e := transport_to _ _
  have hg : IsFactorMap Z Y g := factor_comp (transport_from _ _) (factor_snd _ _)
  have he : g ∘ e = Prod.snd := by funext x; simp [g]
  have hgn : ¬ IsFactorIsomorphism Z Y g := by
    intro hi
    apply hp
    rw [← he]
    refine ⟨factor_comp hf hg, ?_⟩
    intro s hs
    obtain ⟨t, ht, ha⟩ := hi.2 (e.symm ⁻¹' s) (e.symm.measurable hs)
    refine ⟨t, ht, ?_⟩
    have hh : e ⁻¹' (e.symm ⁻¹' s) =ᵐ[(X.prod Y).μ] e ⁻¹' (g ⁻¹' t) :=
      hf.1.quasiMeasurePreserving.ae_eq_comp ha
    refine eventuallyEq_set.2 ?_
    filter_upwards [eventuallyEq_set.1 hh] with x hx
    simpa only [Set.mem_preimage, MeasurableEquiv.symm_apply_apply, Function.comp_apply] using hx
  have hlt := hrel.2 Z e g hf hg (Filter.EventuallyEq.of_eq he) hgn
  have htop : entropy Y = ∞ := by
    have hh := entropy_of_factor (transport_from grid (MeasurableEquiv.ulift.symm))
    rw [grid_entropy] at hh
    exact top_unique hh
  rw [htop] at hlt
  exact not_lt_of_ge le_top hlt
