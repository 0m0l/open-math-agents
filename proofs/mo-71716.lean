import OMAStatements.S_mo_71716

open OMA.S_mo_71716 Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

/- Fair finite words determine the path measure and the transition probabilities of the killed walk. -/
private def word (n : ℕ) (ω : CoinPath) : Fin n → Bool := fun i => ω i

private lemma word_meas (n : ℕ) : Measurable (word n) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

private lemma fair_word {μ : Measure CoinPath} (h : IsFair μ) (n : ℕ)
    (s : Set (Fin n → Bool)) :
    μ (word n ⁻¹' s) = (Nat.card s : ℝ≥0∞) * ((2 : ℝ≥0∞)^n)⁻¹ := by
  classical
  have he : word n ⁻¹' s = ⋃ b : s, word n ⁻¹' {b.val} := by
    ext ω
    simp
  rw [he, measure_iUnion, tsum_fintype]
  · simp only [show ∀ b : Fin n → Bool,
        word n ⁻¹' {b} = {ω | ∀ i : Fin n, ω i.val = b i} by
          intro b; ext ω; exact funext_iff]
    unfold IsFair at h
    simp [h, Nat.card_eq_fintype_card]
  · intro a b hab
    apply Disjoint.preimage
    simpa [Subtype.ext_iff] using hab
  · intro b
    exact (word_meas n) (measurableSet_singleton _)

private noncomputable def coin : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

private lemma coin_single (b : Bool) : coin {b} = (2 : ℝ≥0∞)⁻¹ := by simp [coin]

private instance : IsProbabilityMeasure coin := by
  constructor
  simp [coin, Measure.count_apply_finite, ENNReal.inv_mul_cancel]

private noncomputable def fairProduct : Measure CoinPath := Measure.infinitePi fun _ => coin

private lemma fair_fairProduct : IsFair fairProduct := by
  intro n b
  let s := Finset.range n
  let a : ℕ → Set Bool := fun i => if hi : i < n then {b ⟨i, hi⟩} else Set.univ
  have hs : {ω : CoinPath | ∀ i : Fin n, ω i.val = b i} = (s : Set ℕ).pi a := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, s, Finset.mem_range]
    constructor
    · intro h i hi
      simpa [a, hi] using h ⟨i, hi⟩
    · intro h i
      simpa [a, i.isLt] using h i i.isLt
  rw [hs, fairProduct, Measure.infinitePi_pi (μ := fun _ : ℕ => coin) (s := s) (t := a) (fun i _ => (Set.toFinite _).measurableSet)]
  rw [Finset.prod_congr rfl (g := fun _ => (2 : ℝ≥0∞)⁻¹), Finset.prod_const, Finset.card_range,
    ENNReal.inv_pow]
  intro i hi
  simp [a, Finset.mem_range.mp hi, coin_single]

private lemma fair_unique {μ : Measure CoinPath} [IsProbabilityMeasure μ] (h : IsFair μ) :
    μ = fairProduct := by
  apply Measure.ext_of_generateFrom_of_iUnion (measurableCylinders (fun _ : ℕ => Bool))
    (fun _ : ℕ => Set.univ)
  · exact generateFrom_measurableCylinders.symm
  · exact isPiSystem_measurableCylinders
  · exact Set.iUnion_const _
  · intro _
    exact univ_mem_measurableCylinders _
  · simp
  · intro A hA
    obtain ⟨I, S, _, rfl⟩ := (mem_measurableCylinders A).mp hA
    let n := I.sup id + 1
    let r : (Fin n → Bool) → (I → Bool) :=
      fun w i => w ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
    change μ (word n ⁻¹' (r ⁻¹' S)) = fairProduct (word n ⁻¹' (r ⁻¹' S))
    rw [fair_word h, fair_word fair_fairProduct]

private lemma step_position (ω : CoinPath) (n : ℕ) :
    position ω (n + 1) = position ω n + (if ω n then 1 else -1) := by
  simp [position, Finset.sum_range_succ]

private lemma position_meas (n : ℕ) : Measurable (fun ω : CoinPath => position ω n) := by
  induction n with
  | zero => simp [position]
  | succ n ih =>
    simp_rw [step_position]
    exact ih.add ((measurable_of_finite (fun b : Bool => if b then (1 : ℤ) else -1)).comp
      (measurable_pi_apply n))

private def window (f : ℕ → ℝ) (t : ℝ) (M N : ℕ) : Set CoinPath :=
  {ω | ∀ k, M ≤ k → k ≤ N → |(position ω k : ℝ)| ≤ t * f k}

private lemma window_meas (f : ℕ → ℝ) (t : ℝ) (M N : ℕ) :
    MeasurableSet (window f t M N) := by
  have he : window f t M N = ⋂ k : {k // M ≤ k ∧ k ≤ N},
      {ω | |(position ω k : ℝ)| ≤ t * f k} := by
    ext ω
    simp [window, and_imp]
  rw [he]
  exact MeasurableSet.iInter fun k =>
    measurableSet_le (((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (position_meas k)).abs) measurable_const

private lemma position_bound (ω : CoinPath) (n : ℕ) :
    -(n : ℤ) ≤ position ω n ∧ position ω n ≤ n := by
  induction n with
  | zero => simp [position]
  | succ n ih =>
    rw [step_position, Nat.cast_succ]
    split <;> omega

private lemma position_word {ω ψ : CoinPath} {n k : ℕ} (h : word n ω = word n ψ)
    (hk : k ≤ n) : position ω k = position ψ k := by
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := lt_of_lt_of_le (Finset.mem_range.mp hi) hk
  have he := congrFun h ⟨i, hi'⟩
  change ω i = ψ i at he
  rw [he]

private def extendWord {n : ℕ} (w : Fin n → Bool) : CoinPath :=
  fun i => if h : i < n then w ⟨i, h⟩ else false

private lemma word_extend {n : ℕ} (w : Fin n → Bool) : word n (extendWord w) = w := by
  funext i
  simp [word, extendWord, i.isLt]

private def state (f : ℕ → ℝ) (t : ℝ) (M n : ℕ) (z : ℤ) : Set CoinPath :=
  {ω ∈ window f t M n | position ω n = z}

private lemma state_meas (f : ℕ → ℝ) (t : ℝ) (M n : ℕ) (z : ℤ) :
    MeasurableSet (state f t M n z) :=
  (window_meas f t M n).inter (position_meas n (measurableSet_singleton z))

private lemma state_word (f : ℕ → ℝ) (t : ℝ) (M n : ℕ) (z : ℤ) :
    state f t M n z = word n ⁻¹' (extendWord ⁻¹' state f t M n z) := by
  ext ω
  have h : word n (extendWord (word n ω)) = word n ω := word_extend _
  change (_ ∧ position ω n = z) ↔ (_ ∧ position (extendWord (word n ω)) n = z)
  rw [position_word h le_rfl]
  refine and_congr ?_ Iff.rfl
  constructor <;> intro H k hk hkn
  · rw [position_word h hkn]; exact H k hk hkn
  · rw [← position_word h hkn]; exact H k hk hkn

private lemma fair_split {μ : Measure CoinPath} (h : IsFair μ) (n : ℕ)
    (S : Set (Fin n → Bool)) (b : Bool) :
    μ ((word n ⁻¹' S) ∩ {ω | ω n = b}) = μ (word n ⁻¹' S) * (2 : ℝ≥0∞)⁻¹ := by
  let T : Set (Fin (n + 1) → Bool) := {w | Fin.init w ∈ S ∧ w (Fin.last n) = b}
  have ht : (word n ⁻¹' S) ∩ {ω | ω n = b} = word (n + 1) ⁻¹' T := rfl
  have hc : Nat.card T = Nat.card S := by
    refine Nat.card_congr
      { toFun := fun w => ⟨Fin.init w.val, w.property.1⟩
        invFun := fun w => ⟨Fin.snoc w.val b, by
          change Fin.init (Fin.snoc (α := fun _ => Bool) w.val b) ∈ S ∧ Fin.snoc (α := fun _ => Bool) w.val b (Fin.last n) = b
          simp only [Fin.init_snoc, Fin.snoc_last]
          exact ⟨w.property, trivial⟩⟩
        left_inv := fun w => Subtype.ext (by
          change Fin.snoc (α := fun _ => Bool) (Fin.init w.val) b = w.val
          rw [← w.property.2, Fin.snoc_init_self])
        right_inv := fun w => Subtype.ext (by
          change Fin.init (Fin.snoc (α := fun _ => Bool) w.val b) = w.val
          exact Fin.init_snoc _ _) }
  rw [ht, fair_word h, fair_word h, hc, pow_succ, ENNReal.mul_inv, mul_assoc]
  · simp
  · simp

private lemma measure_state {μ : Measure CoinPath} [IsProbabilityMeasure μ] (hμ : IsFair μ)
    (f : ℕ → ℝ) (t : ℝ) {M : ℕ} (hM : 2 ≤ M) (n : ℕ) (z : ℤ) :
    μ (state f t M n z) = (survivingCount f t M n z : ℝ≥0∞) * ((2 : ℝ≥0∞)^n)⁻¹ := by
  induction n generalizing z with
  | zero =>
    have hw : window f t M 0 = Set.univ := by
      ext ω
      simp only [window, mem_ofPred_eq, mem_univ, iff_true]
      omega
    by_cases hz : z = 0
    · subst z
      simp [survivingCount, state, hw, position]
    · have h' : (0 : ℤ) ≠ z := Ne.symm hz
      simp [survivingCount, state, hw, position, hz, h']
  | succ n ih =>
    rw [survivingCount]
    split_ifs with hk
    · have he : state f t M (n + 1) z = ∅ := by
        ext ω
        refine ⟨?_, by simp⟩
        rintro ⟨hw, hp⟩
        exact (not_le_of_gt hk.2) (hp ▸ hw (n+1) hk.1 le_rfl)
      simp [he]
    · let A : Set CoinPath := state f t M n (z - 1) ∩ {ω | ω n = true}
      let B : Set CoinPath := state f t M n (z + 1) ∩ {ω | ω n = false}
      have hd : Disjoint A B := by
        refine Set.disjoint_left.2 ?_
        rintro ω ⟨_, ha⟩ ⟨_, hb⟩
        cases ha.symm.trans hb
      have he : state f t M (n + 1) z = A ∪ B := by
        ext ω
        have hlast (hh : M ≤ n + 1) : |(z : ℝ)| ≤ t * f (n + 1) :=
          le_of_not_gt fun h => hk ⟨hh, h⟩
        constructor
        · rintro ⟨hw, hz⟩
          have hp : ω ∈ window f t M n := fun i hi hi' => hw i hi (by omega)
          rw [step_position] at hz
          cases hv : ω n
          · exact Or.inr ⟨⟨hp, by simp [hv] at hz; omega⟩, hv⟩
          · exact Or.inl ⟨⟨hp, by simp [hv] at hz; omega⟩, hv⟩
        · intro hab
          have hp : ω ∈ window f t M n := hab.elim (fun h => h.1.1) (fun h => h.1.1)
          have hz : position ω (n + 1) = z := by
            rw [step_position]
            rcases hab with ⟨⟨_, hz⟩, hv⟩ | ⟨⟨_, hz⟩, hv⟩
            · change ω n = true at hv
              simp [hz, hv]
            · change ω n = false at hv
              simp [hz, hv]
          refine ⟨fun i hi hi' => ?_, hz⟩
          rcases eq_or_lt_of_le hi' with rfl | hi'
          · rw [hz]; exact hlast hi
          · exact hp i hi (by omega)
      have hm : MeasurableSet B := (state_meas ..).inter ((measurable_pi_apply n) (measurableSet_singleton _))
      have hs (b : Bool) (x : ℤ) :
          μ (state f t M n x ∩ {ω | ω n = b}) =
            μ (state f t M n x) * (2 : ℝ≥0∞)⁻¹ := by
        rw [state_word f t M n x]
        exact fair_split hμ _ _ _
      rw [he, measure_union hd hm]
      change μ (state f t M n (z - 1) ∩ _) +
        μ (state f t M n (z + 1) ∩ _) = _
      rw [hs, hs, ih, ih, Nat.cast_add, pow_succ, ENNReal.mul_inv, add_mul, ← mul_assoc, ← mul_assoc]
      · simp
      · simp

private lemma measure_window {μ : Measure CoinPath} [IsProbabilityMeasure μ] (hμ : IsFair μ)
    (f : ℕ → ℝ) (t : ℝ) {M : ℕ} (hM : 2 ≤ M) (N : ℕ) :
    (μ (window f t M N)).toReal = survivingFraction f t M N := by
  have he : window f t M N = ⋃ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), state f t M N z := by
    ext ω
    simp only [mem_iUnion, Finset.mem_Icc]
    exact ⟨fun h => ⟨position ω N, position_bound ω N, h, rfl⟩,
      fun ⟨_, _, h, _⟩ => h⟩
  rw [he, measure_biUnion_finset]
  · simp_rw [measure_state hμ f t hM N]
    rw [← Finset.sum_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_sum (by simp)]
    simp [survivingFraction, div_eq_mul_inv]
  · intro a _ b _ hab
    exact Set.disjoint_left.mpr fun ω ha hb => hab (ha.2.symm.trans hb.2)
  · exact fun z _ => state_meas f t M N z

private noncomputable def threshold (m : ℕ) : ℝ := 1 - 1 / (m : ℝ)

private lemma threshold_lt (m : ℕ) (hm : 2 ≤ m) : threshold m < 1 := by
  have : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  unfold threshold
  linarith [one_div_pos.mpr this]

private lemma exists_threshold (t : ℝ) (ht : t < 1) :
    ∃ m : ℕ, 2 ≤ m ∧ t < threshold m := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 2 (1 / (1 - t)))
  have hp : (0 : ℝ) < m := by linarith [lt_of_le_of_lt (le_max_left 2 _) hm]
  refine ⟨m, by exact_mod_cast (le_of_lt (lt_of_le_of_lt (le_max_left 2 _) hm)), ?_⟩
  have hh := lt_of_le_of_lt (le_max_right 2 _) hm
  have hh' := (div_lt_iff₀ (sub_pos.mpr ht)).mp hh
  have hh'' := (div_lt_iff₀ hp).mpr (by rwa [mul_comm])
  unfold threshold
  linarith

private lemma crosses_iff {f : ℕ → ℝ} (hf : ∀ n, 0 < f n) (ω : CoinPath) :
    Crosses f ω ↔ ∀ m M : ℕ, 2 ≤ m → 2 ≤ M →
      ∃ n ≥ M, threshold m * f n < |(position ω n : ℝ)| := by
  refine ⟨fun h m M hm _ => h _ (threshold_lt m hm) M, ?_⟩
  intro h t ht M
  obtain ⟨m, hm, htm⟩ := exists_threshold t ht
  obtain ⟨n, hn, hn'⟩ := h m (max 2 M) hm (le_max_left _ _)
  exact ⟨n, (le_max_right _ _).trans hn, (mul_lt_mul_of_pos_right htm (hf n)).trans hn'⟩

private lemma crosses_meas {f : ℕ → ℝ} (hf : ∀ n, 0 < f n) :
    MeasurableSet {ω | Crosses f ω} := by
  have he : {ω | Crosses f ω} =
      ⋂ m : {m : ℕ // 2 ≤ m}, ⋂ M : {M : ℕ // 2 ≤ M},
        (⋂ N, window f (threshold m) M N)ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    rw [crosses_iff hf]
    have aux (m M : ℕ) : (¬ ∀ i, ω ∈ window f (threshold m) M i) ↔
        ∃ n ≥ M, threshold m * f n < |(position ω n : ℝ)| := by
      simp only [window, mem_ofPred_eq, not_forall, not_le, exists_prop]
      exact ⟨fun ⟨_, n, hn, _, h⟩ => ⟨n, hn, h⟩, fun ⟨n, hn, h⟩ => ⟨n, n, hn, le_rfl, h⟩⟩
    simp only [aux]
    exact ⟨fun h m M => h m M m.property M.property, fun h m M hm hM => h ⟨m, hm⟩ ⟨M, hM⟩⟩
  rw [he]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (MeasurableSet.iInter fun _ => window_meas ..).compl

/- Continuity from above identifies infinite-window survival with the limit of finite-window survival probabilities. -/
private lemma window_criterion {μ : Measure CoinPath} [IsProbabilityMeasure μ] (hμ : IsFair μ)
    {f : ℕ → ℝ} (hf : ∀ n, 0 < f n) :
    μ {ω | Crosses f ω} = 1 ↔ HasWindowCriterion f := by
  rw [← (show μ Set.univ = 1 from measure_univ), ← ae_iff_measure_eq (crosses_meas hf).nullMeasurableSet]
  simp_rw [crosses_iff hf]
  have hlim (m M : ℕ) : Tendsto (fun N => (μ (window f (threshold m) M N)).toReal)
      atTop (nhds ((μ (⋂ N, window f (threshold m) M N)).toReal)) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iInter_atTop
        (fun _ => (window_meas ..).nullMeasurableSet)
        (fun _ _ hij _ hw k hk hk' => hw k hk (hk'.trans hij)) ⟨0, measure_ne_top μ _⟩)
  have he (m M : ℕ) : (∀ᵐ ω ∂μ, ∃ n ≥ M, threshold m * f n < |(position ω n : ℝ)|) ↔
      μ (⋂ N, window f (threshold m) M N) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    apply Filter.eventually_congr
    apply Filter.Eventually.of_forall
    intro ω
    simp only [mem_iInter, window, mem_ofPred_eq, not_forall, not_le, exists_prop]
    exact ⟨fun ⟨n, hn, h⟩ => ⟨n, n, hn, le_rfl, h⟩, fun ⟨_, n, hn, _, h⟩ => ⟨n, hn, h⟩⟩
  constructor
  · intro h m M hm hM ε hε
    have hz := (he m M).mp (h.mono fun ω hw => hw m M hm hM)
    have ht := hlim m M
    rw [hz, ENNReal.toReal_zero] at ht
    obtain ⟨N, hl, hN⟩ := ((ht.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop M)).exists
    exact ⟨N, hN, (measure_window hμ f _ hM N) ▸ hl⟩
  · intro h
    rw [ae_all_iff]
    intro m
    rw [ae_all_iff]
    intro M
    by_cases hm : 2 ≤ m
    · by_cases hM : 2 ≤ M
      · refine (he m M).mpr ?_ |>.mono (fun ω hw _ _ => hw)
        apply (ENNReal.toReal_eq_zero_iff _).mp _ |>.resolve_right (measure_ne_top μ _)
        apply le_antisymm _ ENNReal.toReal_nonneg
        by_contra! hpos
        obtain ⟨N, _, hN⟩ := h m M hm hM _ hpos
        rw [← measure_window hμ f _ hM N] at hN
        exact (not_lt_of_ge (ENNReal.toReal_mono (measure_ne_top μ _)
          (measure_mono (iInter_subset _ N)))) hN
      · exact Filter.Eventually.of_forall fun _ _ hM' => (hM hM').elim
    · exact Filter.Eventually.of_forall fun _ hm' => (hm hm').elim

private instance fairProduct_prob : IsProbabilityMeasure fairProduct := by
  unfold fairProduct
  infer_instance

/- The exponential moment of a sum of independent symmetric signs is a power of the hyperbolic cosine. -/
private noncomputable def increment (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def walkSum (s : Finset ℕ) (ω : CoinPath) : ℝ :=
  ∑ i ∈ s, increment (ω i)

private lemma walkSum_meas (s : Finset ℕ) : Measurable (walkSum s) :=
  Finset.measurable_sum _ fun i _ =>
    (measurable_of_finite increment).comp (measurable_pi_apply i)

private lemma walkSum_range (ω : CoinPath) (n : ℕ) :
    walkSum (Finset.range n) ω = (position ω n : ℝ) := by
  simp only [walkSum, position, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases ω i <;> simp [increment]

private lemma bits_indep : iIndepFun (fun (i : ℕ) (ω : CoinPath) => ω i) fairProduct :=
  iIndepFun_infinitePi (P := fun _ : ℕ => coin) (X := fun _ => id) fun _ => measurable_id

private lemma exp_bit (i : ℕ) (a : ℝ) :
    (∫ ω, Real.exp (a * increment (ω i)) ∂fairProduct) = Real.cosh a := by
  let g : Bool → ℝ := fun b => Real.exp (a * increment b)
  have he : fairProduct.map (fun ω : CoinPath => ω i) = coin :=
    Measure.infinitePi_map_eval (fun _ : ℕ => coin) i
  change (∫ ω, g (ω i) ∂fairProduct) = _
  rw [← integral_map (measurable_pi_apply i).aemeasurable (measurable_of_finite g).aestronglyMeasurable,
    he, coin, integral_smul_measure, integral_count]
  simp [g, increment, Real.cosh_eq, div_eq_mul_inv, mul_comm]

private lemma exp_walk (s : Finset ℕ) (a : ℝ) :
    (∫ ω, Real.exp (a * walkSum s ω) ∂fairProduct) = Real.cosh a ^ s.card := by
  classical
  have he (ω : CoinPath) : Real.exp (a * walkSum s ω) =
      ∏ i : s, Real.exp (a * increment (ω i)) := by
    rw [walkSum, Finset.mul_sum, Real.exp_sum, ← Finset.prod_coe_sort]
  simp_rw [he]
  have h := (bits_indep.restrict s).integral_fun_prod_comp (f := fun _ b => Real.exp (a * increment b))
    (fun i => (measurable_pi_apply (i : ℕ)).aemeasurable)
    (fun _ => (measurable_of_finite (fun b => Real.exp (a * increment b))).aestronglyMeasurable)
  simp only [Finset.restrict_def] at h
  rw [h]
  simp [exp_bit]

private lemma exp_walk_integrable (s : Finset ℕ) (a : ℝ) :
    Integrable (fun ω => Real.exp (a * walkSum s ω)) fairProduct := by
  have h (ω : CoinPath) : |walkSum s ω| ≤ (s.card : ℝ) := by
    unfold walkSum
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    have he (i : ℕ) : |increment (ω i)| = 1 := by cases ω i <;> simp [increment]
    simp [he]
  apply (integrable_const (Real.exp (|a| * s.card))).mono'
    ((Real.measurable_exp.comp (measurable_const.mul (walkSum_meas s))).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun ω => by
    change ‖Real.exp (a * walkSum s ω)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (calc
      a * walkSum s ω ≤ |a * walkSum s ω| := le_abs_self _
      _ = |a| * |walkSum s ω| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (h ω) (abs_nonneg _))

private lemma exp_walk_upper (s : Finset ℕ) (a : ℝ) :
    (∫ ω, Real.exp (a * walkSum s ω) ∂fairProduct) ≤ Real.exp (s.card * (a ^ 2 / 2)) := by
  rw [exp_walk, Real.exp_nat_mul]
  gcongr
  exact Real.cosh_le_exp_half_sq a

private def walkFiltration : Filtration ℕ (inferInstance : MeasurableSpace CoinPath) where
  seq n := (Filtration.piFinset (X := fun _ : ℕ => Bool)) (Finset.range n)
  mono' _ _ h := Filtration.piFinset.mono (Finset.range_mono h)
  le' n := Filtration.piFinset.le (Finset.range n)

private lemma expWalk_adapted (a : ℝ) :
    StronglyAdapted walkFiltration (fun n ω => Real.exp (a * walkSum (Finset.range n) ω)) := by
  intro n
  let S := Finset.range n
  let F : (S → Bool) → ℝ := fun w => Real.exp (a * ∑ i : S, increment (w i))
  have hm : Measurable[walkFiltration n] (F ∘ S.restrict) :=
    (measurable_of_finite F).comp (comap_measurable _)
  convert hm.stronglyMeasurable using 1
  funext ω
  simp only [Function.comp_apply, walkSum, F, S, Finset.restrict_def]
  rw [← Finset.sum_coe_sort]

private lemma bit_indep_filtration (n : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : CoinPath => ω n) inferInstance)
      (walkFiltration n) fairProduct := by
  have h := bits_indep.indepFun_finset {n} (Finset.range n)
    (by simp) (fun i => measurable_pi_apply i)
  have he := h.comp (measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ↥({n} : Finset ℕ)))
    measurable_id
  exact he

private lemma expWalk_submartingale (a : ℝ) :
    Submartingale (fun n ω => Real.exp (a * walkSum (Finset.range n) ω))
      walkFiltration fairProduct := by
  let F : ℕ → CoinPath → ℝ := fun n ω => Real.exp (a * walkSum (Finset.range n) ω)
  let G (n : ℕ) (ω : CoinPath) := Real.exp (a * increment (ω n))
  have hFG (n : ℕ) : F (n + 1) = F n * G n := by
    funext ω
    simp [F, G, walkSum, Finset.sum_range_succ, mul_add, Real.exp_add]
  have hG (n : ℕ) : Integrable (G n) fairProduct := by
    simpa [G, walkSum] using exp_walk_integrable {n} a
  change Submartingale F _ _
  refine submartingale_nat (expWalk_adapted a) (fun n => exp_walk_integrable _ _) fun n => ?_
  have h₁ := condExp_mul_of_stronglyMeasurable_left
    (μ := fairProduct) (expWalk_adapted a n) (by rw [← hFG]; exact exp_walk_integrable _ _) (hG n)
  have h₂ : fairProduct[G n | walkFiltration n] =ᵐ[fairProduct] fun _ => Real.cosh a := by
    rw [← exp_bit n a]
    exact condExp_indep_eq (measurable_pi_apply n).comap_le (walkFiltration.le n)
      (((measurable_of_finite (fun b => Real.exp (a * increment b))).comp
        (comap_measurable _)).stronglyMeasurable) (bit_indep_filtration n)
  rw [hFG]
  filter_upwards [h₁, h₂] with ω hω hω'
  rw [hω, Pi.mul_apply, hω']
  exact le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_cosh a)

private lemma signed_max_bound (n : ℕ) (x v : ℝ) (hx : 0 < x)
    (hv : 0 < v) (hn : (n : ℝ) ≤ v) (e : ℝ) (he : e ^ 2 = 1) :
    fairProduct {ω | ∃ k ≤ n, x ≤ e * walkSum (Finset.range k) ω}
      ≤ ENNReal.ofReal (Real.exp (- x^2 / (2 * v))) := by
  let a := x / v
  have ha : 0 < a := div_pos hx hv
  let F : ℕ → CoinPath → ℝ := fun k ω => Real.exp ((a * e) * walkSum (Finset.range k) ω)
  let c : NNReal := ⟨Real.exp (a * x), (Real.exp_pos _).le⟩
  let E : Set CoinPath := {ω | (c : ℝ) ≤
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k => F k ω}
  have hE : {ω | ∃ k ≤ n, x ≤ e * walkSum (Finset.range k) ω} ⊆ E := by
    rintro ω ⟨k, hk, hω⟩
    change (c : ℝ) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => F k ω)
    exact (Finset.le_sup'_iff _).2 ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), by
      change Real.exp (a * x) ≤ Real.exp ((a * e) * walkSum (Finset.range k) ω)
      rw [Real.exp_le_exp, mul_assoc]
      exact mul_le_mul_of_nonneg_left hω ha.le⟩
  have hmax := maximal_ineq (ε := c) (expWalk_submartingale (a * e))
    (fun _ _ => (Real.exp_pos _).le) n
  change (c : ℝ≥0∞) * fairProduct E ≤ ENNReal.ofReal (∫ ω in E, F n ω ∂fairProduct) at hmax
  have hfull : (∫ ω in E, F n ω ∂fairProduct) ≤ Real.exp (v * (a^2 / 2)) := by
    refine (setIntegral_le_integral (exp_walk_integrable _ _) (ae_of_all _ fun _ =>
      (Real.exp_pos _).le)).trans ((exp_walk_upper _ _).trans ?_)
    rw [Finset.card_range, mul_pow, he, mul_one, Real.exp_le_exp]
    gcongr
  have hb : (c : ℝ≥0∞) * fairProduct {ω | ∃ k ≤ n, x ≤ e * walkSum (Finset.range k) ω} ≤
      ENNReal.ofReal (Real.exp (v * (a^2 / 2))) :=
    (mul_le_mul_right (measure_mono hE) _).trans (hmax.trans (ENNReal.ofReal_le_ofReal hfull))
  have hid : (c : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-x^2 / (2 * v))) =
      ENNReal.ofReal (Real.exp (v * (a^2 / 2))) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal (Real.exp (a*x)) * _ = _
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    dsimp [c, a]
    field_simp
    ring
  rw [← hid] at hb
  have hc : (c : ℝ≥0∞) ≠ 0 := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  exact (ENNReal.mul_le_mul_iff_right hc (by simp)).mp hb

private lemma abs_max_bound (n : ℕ) (x v : ℝ) (hx : 0 < x) (hv : 0 < v) (hn : (n : ℝ) ≤ v) :
    fairProduct {ω | ∃ k ≤ n, x ≤ |(position ω k : ℝ)|}
      ≤ ENNReal.ofReal (Real.exp (-x^2 / (2*v))) + ENNReal.ofReal (Real.exp (-x^2 / (2*v))) := by
  have he : {ω | ∃ k ≤ n, x ≤ |(position ω k : ℝ)|} =
      {ω | ∃ k ≤ n, x ≤ (1 : ℝ) * walkSum (Finset.range k) ω} ∪
        {ω | ∃ k ≤ n, x ≤ (-1 : ℝ) * walkSum (Finset.range k) ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, walkSum_range, one_mul, neg_one_mul, le_abs]
    simp only [and_or_left, exists_or]
  rw [he]
  exact (measure_union_le _ _).trans
    (add_le_add (signed_max_bound n x v hx hv hn 1 (by norm_num))
      (signed_max_bound n x v hx hv hn (-1) (by norm_num)))

private lemma lil_pos_eventually : ∀ᶠ n : ℕ in atTop, 0 < lilScale n := by
  have ht := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_gt_atTop 0, eventually_ge_atTop (1 : ℕ)] with n hn hn'
  unfold lilScale
  exact Real.sqrt_pos.2 (mul_pos (by exact_mod_cast (show 0 < 2 * n by omega)) hn)

/- Doob’s maximal inequality on geometric time intervals gives summable upper-tail probabilities. -/
private lemma lil_upper (a : ℝ) (ha : 1 < a) :
    ∀ᵐ ω ∂fairProduct, ∀ᶠ n in atTop, |(position ω n : ℝ)| ≤ a * lilScale n := by
  have ha2 : 1 < a^2 := by nlinarith
  obtain ⟨p, hp, hpa⟩ := exists_between ha2
  have hdiv : 1 < a^2/p := (lt_div_iff₀ (by linarith : 0 < p)).2 (by simpa using hpa)
  obtain ⟨q, hq, hqa⟩ := exists_between hdiv
  have h0q : 0 < q := by linarith
  have hpq : p*q < a^2 := by linarith [(lt_div_iff₀ (by linarith : 0 < p)).1 hqa]
  let X (k : ℕ) := Real.sqrt (2 * p * q^(k+1) * Real.log (k : ℝ))
  let E (k : ℕ) : Set CoinPath :=
    if 2 ≤ k then {ω | ∃ n ≤ Nat.floor (q^(k+1)), X k ≤ |(position ω n : ℝ)|} else ∅
  have hb (k : ℕ) : fairProduct (E k) ≤ ENNReal.ofReal (2 * (k : ℝ)^(-p)) := by
    by_cases hk : 2 ≤ k
    · have hlog : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
      have hxp : 0 < 2 * p * q^(k+1) * Real.log (k : ℝ) := by positivity
      have hh := abs_max_bound (Nat.floor (q^(k+1))) (X k) (q^(k+1))
        (Real.sqrt_pos.mpr hxp) (pow_pos h0q _) (Nat.floor_le (by positivity))
      have hid : -(X k)^2 / (2 * q^(k+1)) = Real.log (k : ℝ) * (-p) := by
        dsimp [X]
        rw [Real.sq_sqrt hxp.le]
        field_simp
      rw [hid, ← Real.rpow_def_of_pos (by exact_mod_cast (show 0 < k by omega)),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← two_mul] at hh
      simpa only [E, if_pos hk] using hh
    · simp [E, hk]
  have hsum : (∑' k, fairProduct (E k)) ≠ ∞ :=
    ne_top_of_le_ne_top (((Real.summable_nat_rpow.2 (by linarith : -p < -1)).mul_left 2).tsum_ofReal_ne_top)
      (ENNReal.tsum_le_tsum hb)
  have hc : ∀ᶠ k : ℕ in atTop,
      2 ≤ k ∧ Real.exp 1 ≤ q^k ∧
        p*q*Real.log (k : ℝ) ≤ a^2 * Real.log (Real.log (q^k)) := by
    have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hqlog : 0 < Real.log q := Real.log_pos hq
    have hδ : 0 < a^2 - p*q := sub_pos.mpr hpq
    have ht := (hl.const_mul_atTop hδ).eventually_ge_atTop (-a^2 * Real.log (Real.log q))
    filter_upwards [eventually_ge_atTop (2 : ℕ),
      (tendsto_pow_atTop_atTop_of_one_lt hq).eventually_ge_atTop (Real.exp 1), ht] with k hk hbig ht'
    refine ⟨hk, hbig, ?_⟩
    rw [Real.log_pow, Real.log_mul (by exact_mod_cast (show k ≠ 0 by omega)) hqlog.ne']
    dsimp at ht'
    nlinarith
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hω.and hc)
  apply eventually_atTop.2
  refine ⟨Nat.ceil (q^K), fun n hn => ?_⟩
  have hnK : q^K ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hn1 : 1 ≤ (n : ℝ) := (one_le_pow₀ hq.le).trans hnK
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hn1 hq
  have hKk : K ≤ k := by
    by_contra! h
    exact (not_lt_of_ge ((pow_le_pow_right₀ hq.le (by omega : k+1 ≤ K)).trans hnK)) hk'
  obtain ⟨havoid, hk2, hkbig, hlog⟩ := hK k hKk
  have hn' : n ≤ Nat.floor (q^(k+1)) := Nat.le_floor hk'.le
  have habs : |(position ω n : ℝ)| < X k := by
    apply lt_of_not_ge
    intro hnX
    exact havoid (by simpa only [E, if_pos hk2, mem_ofPred_eq] using ⟨n, hn', hnX⟩)
  have hlogq : 0 < Real.log (q^k) := Real.log_pos
    ((Real.one_lt_exp_iff.2 (by norm_num : (0 : ℝ) < 1)).trans_le hkbig)
  have hlogn : Real.log (q^k) ≤ Real.log (n : ℝ) := Real.log_le_log (pow_pos h0q _) hk
  have hll : Real.log (Real.log (q^k)) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log hlogq hlogn
  have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hL : 0 ≤ Real.log (Real.log (q^k)) := by
    apply Real.log_nonneg
    simpa using Real.log_le_log (Real.exp_pos 1) hkbig
  have hs : X k ≤ a * lilScale n := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by unfold lilScale; positivity)).1
    rw [lilScale, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (mul_nonneg (by positivity) (hL.trans hll))]
    calc
      2 * p * q ^ (k + 1) * Real.log (k : ℝ) =
          (2 * q^k) * (p*q*Real.log (k : ℝ)) := by rw [pow_succ]; ring
      _ ≤ (2 * q^k) * (a^2 * Real.log (Real.log (q^k))) := by gcongr
      _ ≤ (2 * (n : ℝ)) * (a^2 * Real.log (Real.log (n : ℝ))) := by gcongr
      _ = _ := by ring
  exact habs.le.trans hs

private lemma log_cosh_lower (a : ℝ) : a^2/2 - (a^2/2)^2 ≤ Real.log (Real.cosh a) := by
  have hc : 1 + a^2/2 ≤ Real.cosh a := by
    have hh := (Real.hasSum_cosh a).summable.sum_le_tsum (Finset.range 2)
      (fun i _ => by rw [pow_mul]; positivity)
    rw [(Real.hasSum_cosh a).tsum_eq] at hh
    simpa [Finset.sum_range_succ, Nat.factorial] using hh
  set x := a^2/2 with hx
  have h0 : 0 ≤ x := by positivity
  refine le_trans ?_ ((Real.le_log_one_add_of_nonneg h0).trans (Real.log_le_log (by linarith) hc))
  apply (le_div_iff₀ (by linarith)).2
  have hh : 0 ≤ x^2 * (x+1) := by positivity
  nlinarith

/- Exponential tilting bounds the weighted mass outside a short interval around the tilted position. -/
private lemma walk_tail_lower (s : Finset ℕ) {a d : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hsmall : a^2/2 ≤ d^2/2)
    (hbig : 4 ≤ Real.exp (d^2/2 * (s.card * (a^2/2)))) :
    (1/2 : ℝ) * Real.exp (-(1+2*d+d^2/2) * (s.card * (a^2/2))) ≤
      fairProduct.real {ω | (1-d) * s.card * a ≤ walkSum s ω} := by
  let n : ℝ := s.card
  let u := n * (a^2/2)
  let L := (1-d)*n*a
  let H := (1+d)*n*a
  let E : Set CoinPath := {ω | L ≤ walkSum s ω ∧ walkSum s ω ≤ H}
  let C := Real.exp (a*H)
  let B₁ := Real.exp (a*d*L)
  let B₂ := Real.exp (-a*d*H)
  have he : MeasurableSet E := (measurableSet_le measurable_const (walkSum_meas s)).inter
    (measurableSet_le (walkSum_meas s) measurable_const)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hlower : Real.exp ((1-d^2/2)*u) ≤ ∫ ω, Real.exp (a * walkSum s ω) ∂fairProduct := by
    rw [exp_walk, ← Real.exp_log (Real.cosh_pos a), ← Real.exp_nat_mul, Real.exp_le_exp]
    change (1-d^2/2)*u ≤ n * Real.log (Real.cosh a)
    have h := log_cosh_lower a
    have h' := mul_nonneg (sub_nonneg.mpr hsmall) (show 0 ≤ a^2/2 by positivity)
    have hh : (1-d^2/2)*(a^2/2) ≤ Real.log (Real.cosh a) := by nlinarith
    rw [show (1-d^2/2)*u = n*((1-d^2/2)*(a^2/2)) by dsimp [u]; ring]
    exact mul_le_mul_of_nonneg_left hh hn
  have hb₁ : B₁ * (∫ ω, Real.exp ((a*(1-d)) * walkSum s ω) ∂fairProduct)
      ≤ Real.exp ((1-d^2)*u) := by
    refine (mul_le_mul_of_nonneg_left (exp_walk_upper s _) (Real.exp_pos _).le).trans_eq ?_
    dsimp [B₁, L, u, n]
    rw [← Real.exp_add]
    congr 1
    ring
  have hb₂ : B₂ * (∫ ω, Real.exp ((a*(1+d)) * walkSum s ω) ∂fairProduct)
      ≤ Real.exp ((1-d^2)*u) := by
    refine (mul_le_mul_of_nonneg_left (exp_walk_upper s _) (Real.exp_pos _).le).trans_eq ?_
    dsimp [B₂, H, u, n]
    rw [← Real.exp_add]
    congr 1
    ring
  have hpoint (ω : CoinPath) : Real.exp (a * walkSum s ω) ≤
      B₁ * Real.exp ((a*(1-d)) * walkSum s ω) +
        B₂ * Real.exp ((a*(1+d)) * walkSum s ω) + E.indicator (fun _ => C) ω := by
    have h₁ : 0 ≤ B₁ * Real.exp ((a*(1-d)) * walkSum s ω) := by positivity
    have h₂ : 0 ≤ B₂ * Real.exp ((a*(1+d)) * walkSum s ω) := by positivity
    have h₃ : 0 ≤ E.indicator (fun _ => C) ω := Set.indicator_nonneg (fun _ _ => by positivity) _
    by_cases hL : L ≤ walkSum s ω
    · by_cases hH : walkSum s ω ≤ H
      · have hw : ω ∈ E := ⟨hL, hH⟩
        rw [Set.indicator_of_mem hw]
        have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hH ha.le)
        change Real.exp (a * walkSum s ω) ≤ C at this
        linarith
      · have hh : Real.exp (a * walkSum s ω) ≤ B₂ * Real.exp ((a*(1+d)) * walkSum s ω) := by
          dsimp [B₂]
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith [mul_nonneg (mul_nonneg ha.le hd.le) (sub_nonneg.mpr (le_of_not_ge hH))]
        linarith
    · have hh : Real.exp (a * walkSum s ω) ≤ B₁ * Real.exp ((a*(1-d)) * walkSum s ω) := by
        dsimp [B₁]
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_nonneg (mul_nonneg ha.le hd.le) (sub_nonneg.mpr (le_of_not_ge hL))]
      linarith
  have hI₁ := (exp_walk_integrable s (a*(1-d))).const_mul B₁
  have hI₂ := (exp_walk_integrable s (a*(1+d))).const_mul B₂
  have hIC := (integrable_const C (μ := fairProduct)).indicator he
  have hI := integral_mono (exp_walk_integrable s a) ((hI₁.add hI₂).add hIC) hpoint
  rw [integral_add' (hI₁.add hI₂) hIC, integral_add' hI₁ hI₂,
    integral_const_mul, integral_const_mul, integral_indicator_const C he, smul_eq_mul] at hI
  have hratio : Real.exp ((1-d^2/2)*u) =
      Real.exp (d^2/2*u) * Real.exp ((1-d^2)*u) := by rw [← Real.exp_add]; congr 1; ring
  have hle : 2 * Real.exp ((1-d^2)*u) ≤ (1/2) * Real.exp ((1-d^2/2)*u) := by
    rw [hratio]
    have := mul_le_mul_of_nonneg_right hbig (Real.exp_pos ((1-d^2)*u)).le
    change 4 * Real.exp ((1-d^2)*u) ≤ _ at this
    linarith
  have hmul : (1/2) * Real.exp ((1-d^2/2)*u) ≤ fairProduct.real E * C := by linarith
  have hsub : E ⊆ {ω | (1-d) * s.card * a ≤ walkSum s ω} := fun _ hω => hω.1
  refine le_trans ?_ (measureReal_mono hsub)
  apply (le_of_mul_le_mul_right _ (Real.exp_pos (a*H)))
  change (1/2) * Real.exp (-(1+2*d+d^2/2)*u) * C ≤ _
  rw [mul_assoc, ← Real.exp_add]
  convert hmul using 2
  dsimp [H, u]
  ring

private lemma indep_block_sums (S : ℕ → Finset ℕ)
    (hS : Pairwise fun i j => Disjoint (S i) (S j)) :
    iIndepFun (fun k => walkSum (S k)) fairProduct := by
  let e : (Σ k, ↥(S k)) → ℕ := fun x => x.2.val
  have he : Function.Injective e := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    change x.val = y.val at h
    have hij : i = j := by
      by_contra hn
      exact (Finset.disjoint_left.mp (hS hn)) x.property (h ▸ y.property)
    subst j
    cases Subtype.ext h
    rfl
  let B : CoinPath → ((k : ℕ) → S k → Bool) := fun ω k i => ω i.val
  let C : CoinPath → ((Σ k, ↥(S k)) → Bool) := fun ω x => ω (e x)
  let A (k : ℕ) : (S k → Bool) → ℝ := fun w => ∑ i : S k, increment (w i)
  have hC : Measurable C := measurable_pi_lambda _ fun i => measurable_pi_apply (e i)
  have hB : Measurable B := measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun i =>
    measurable_pi_apply (i : ℕ)
  let ν : Measure ((k : ℕ) → S k → Bool) :=
    Measure.infinitePi fun k => Measure.infinitePi fun _ : S k => coin
  have hmap : fairProduct.map B = ν := by
    let D := MeasurableEquiv.piCurry (fun (k : ℕ) (_ : S k) => Bool)
    have hBC : B = D ∘ C := rfl
    rw [hBC, ← Measure.map_map D.measurable hC, fairProduct,
      Measure.map_infinitePi_infinitePi_of_inj he]
    exact Measure.infinitePi_map_piCurry (fun _ _ => coin)
  let F (k : ℕ) (w : (j : ℕ) → S j → Bool) : ℝ := A k (w k)
  have hF (k : ℕ) : Measurable (F k) :=
    (measurable_of_finite (A k)).comp (measurable_pi_apply k)
  have hi : iIndepFun F ν :=
    iIndepFun_infinitePi (fun k => measurable_of_finite (A k))
  have hs (k : ℕ) (ω : CoinPath) : walkSum (S k) ω = F k (B ω) := by
    change ∑ i ∈ S k, increment (ω i) = ∑ i : S k, increment (ω i.val)
    rw [← Finset.sum_coe_sort]
  rw [show (fun k => walkSum (S k)) = (fun k ω => F k (B ω)) from funext fun k => funext (hs k)]
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro T t ht
  have ht' (i : ℕ) (hi' : i ∈ T) : MeasurableSet ((F i) ⁻¹' t i) := hF i (ht i hi')
  have hT : MeasurableSet (⋂ i ∈ T, (F i) ⁻¹' t i) :=
    MeasurableSet.biInter T.countable_toSet ht'
  change fairProduct (⋂ i ∈ T, B ⁻¹' ((F i) ⁻¹' t i)) =
    ∏ i ∈ T, fairProduct (B ⁻¹' ((F i) ⁻¹' t i))
  rw [← Set.preimage_iInter₂, ← Measure.map_apply hB hT, hmap]
  rw [hi.measure_inter_preimage_eq_mul T ht]
  apply Finset.prod_congr rfl
  intro i hi'
  rw [← Measure.map_apply hB (ht' i hi'), hmap]

private lemma indep_block_events (S : ℕ → Finset ℕ)
    (hS : Pairwise fun i j => Disjoint (S i) (S j)) (b : ℕ → ℝ) :
    iIndepSet (fun k => {ω | b k ≤ walkSum (S k) ω}) fairProduct := by
  rw [iIndepSet_iff_iIndep]
  apply iIndep_of_iIndep_of_le
    ((iIndepFun_iff_iIndep _ _ _).mp (indep_block_sums S hS))
  intro i
  apply MeasurableSpace.generateFrom_le
  intro t ht
  have he : t = walkSum (S i) ⁻¹' Set.Ici (b i) := Set.mem_singleton_iff.mp ht
  rw [he]
  exact ⟨_, measurableSet_Ici, rfl⟩

private lemma walkSum_Ico (ω : CoinPath) {m n : ℕ} (hmn : m ≤ n) :
    walkSum (Finset.Ico m n) ω = (position ω n : ℝ) - (position ω m : ℝ) := by
  rw [← walkSum_range, ← walkSum_range]
  unfold walkSum
  rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]

private lemma block_frequently (K : ℕ) (hK : 1 < K) {p d : ℝ} (hp : 0 < p)
    (hd : 0 < d) (hr : (1+2*d+d^2/2)*p < 1) :
    ∀ᵐ ω ∂fairProduct, ∃ᶠ k : ℕ in atTop,
      (1-d)*Real.sqrt (2 * ((K : ℝ)-1) * (K : ℝ)^k * (p * Real.log (k : ℝ))) ≤
        (position ω (K^(k+1)) : ℝ) - (position ω (K^k) : ℝ) := by
  let S (k : ℕ) := Finset.Ico (K^k) (K^(k+1))
  let m (k : ℕ) := ((K : ℝ)-1) * (K : ℝ)^k
  let u (k : ℕ) := p * Real.log (k : ℝ)
  let L (k : ℕ) := (1-d)*Real.sqrt (2*m k*u k)
  let E (k : ℕ) : Set CoinPath := {ω | L k ≤ walkSum (S k) ω}
  have hKr : (1 : ℝ) < K := by exact_mod_cast hK
  have hm (k : ℕ) : 0 < m k := mul_pos (sub_pos.mpr hKr) (pow_pos (by linarith) _)
  have hc (k : ℕ) : ((S k).card : ℝ) = m k := by
    have hh : K^k ≤ K^(k+1) := pow_le_pow_right₀ (by omega) (by omega)
    simp only [S, m, Nat.card_Ico]
    rw [Nat.cast_sub hh, Nat.cast_pow, Nat.cast_pow, pow_succ]
    ring
  have hS : Pairwise fun i j => Disjoint (S i) (S j) := by
    have aux {i j : ℕ} (h : i < j) : Disjoint (S i) (S j) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have hx' := (Finset.mem_Ico.mp hx).2
      have hy' := (Finset.mem_Ico.mp hy).1
      exact (not_lt_of_ge ((pow_le_pow_right₀ (by omega : 1 ≤ K) h).trans hy')) hx'
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact aux h
    · exact (aux h).symm
  have he (k : ℕ) : MeasurableSet (E k) := measurableSet_le measurable_const (walkSum_meas _)
  have hu : Tendsto u atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hp
  have hrate : Tendsto (fun k : ℕ => p / ((K : ℝ)-1) * ((k : ℝ) / (K : ℝ)^k))
      atTop (nhds 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 hKr).const_mul (p / ((K : ℝ)-1))
  let r := (1+2*d+d^2/2)*p
  have hprob : ∀ᶠ k : ℕ in atTop, (1/2 : ℝ) * (k : ℝ)^(-r) ≤ fairProduct.real (E k) := by
    have hbig := ((Real.tendsto_exp_atTop.comp (hu.const_mul_atTop
      (show 0 < d^2/2 by positivity))).eventually_ge_atTop 4)
    filter_upwards [hu.eventually_gt_atTop 0, hbig,
      hrate.eventually (gt_mem_nhds (show 0 < d^2/2 by positivity)),
      eventually_ge_atTop (1 : ℕ)] with k huk hbigk hratek hk
    let lam := Real.sqrt (2*u k/m k)
    have hmk := hm k
    have hlam : 0 < lam := Real.sqrt_pos.2 (by positivity)
    have hlamsq : lam^2/2 = u k / m k := by
      dsimp [lam]
      rw [Real.sq_sqrt (by positivity)]
      ring
    have hlamsmall : lam^2/2 ≤ d^2/2 := by
      rw [hlamsq]
      refine le_trans ?_ hratek.le
      have hlog : Real.log (k : ℝ) ≤ k := by
        have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have := Real.log_le_sub_one_of_pos hk0
        linarith
      dsimp [u, m]
      rw [div_mul_div_comm]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hp.le) (hm k).le
    have hmu : ((S k).card : ℝ) * (lam^2/2) = u k := by
      rw [hc, hlamsq]
      exact mul_div_cancel₀ _ (hm k).ne'
    have hL : (1-d) * ((S k).card : ℝ) * lam = L k := by
      rw [hc, show L k = (1-d)*Real.sqrt (2*m k*u k) from rfl, mul_assoc]
      congr 1
      apply (sq_eq_sq₀ (mul_nonneg (hm k).le hlam.le) (Real.sqrt_nonneg _)).mp
      have heq : lam^2 = 2*u k/m k := Real.sq_sqrt (by positivity)
      have hrad : 0 ≤ 2*m k*u k := by positivity
      rw [mul_pow, heq, Real.sq_sqrt hrad]
      field_simp [(hm k).ne']
    have hres := walk_tail_lower (S k) hlam hd hlamsmall (by rw [hmu]; exact hbigk)
    rw [hmu, hL] at hres
    rw [Real.rpow_def_of_pos (by exact_mod_cast (show 0 < k by omega)),
      show Real.log (k : ℝ) * (-r) = -(1+2*d+d^2/2)*u k by dsimp [r, u]; ring]
    exact hres
  have hsum : (∑' k, fairProduct (E k)) = ∞ := by
    by_contra hn
    obtain ⟨N, hN⟩ := eventually_atTop.1 hprob
    have hsum := (ENNReal.hasSum_toReal hn).summable
    have hs : Summable (fun k : ℕ => (1/2 : ℝ) * ((k : ℝ)^(-r))) := by
      apply (summable_nat_add_iff N).mp
      apply Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => hN _ (by omega))
      exact (summable_nat_add_iff N).mpr hsum
    have hsr : Summable (fun k : ℕ => (k : ℝ)^(-r)) := by
      have heq : (fun k : ℕ => 2 * ((1/2 : ℝ) * (k : ℝ)^(-r))) =
          (fun k : ℕ => (k : ℝ)^(-r)) := by funext k; ring
      rw [← heq]
      exact hs.mul_left 2
    exact (not_lt_of_ge (by dsimp [r]; linarith [hr])) (Real.summable_nat_rpow.mp hsr)
  have hbc := measure_limsup_eq_one he (indep_block_events S hS L) hsum
  rw [← (show fairProduct Set.univ = 1 from measure_univ),
    ← ae_mem_iff_measure_eq (MeasurableSet.measurableSet_limsup he).nullMeasurableSet] at hbc
  filter_upwards [hbc] with ω hω
  apply (mem_limsup_iff_frequently_mem.mp hω).mono
  intro k hk
  change L k ≤ walkSum (S k) ω at hk
  rw [walkSum_Ico ω (pow_le_pow_right₀ (by omega : 1 ≤ K) (by omega : k ≤ k+1))] at hk
  simpa only [L, m, u, mul_assoc] using hk

/- Independent block crossings occur infinitely often, and a large geometric ratio controls the contribution of the preceding position. -/
private lemma lil_lower {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∀ᵐ ω ∂fairProduct, ∃ᶠ n in atTop, a * lilScale n < |(position ω n : ℝ)| := by
  obtain ⟨b, hab, hb⟩ := exists_between ha1
  have hb0 := ha.trans hab
  obtain ⟨p, hbp, hp⟩ := exists_between (show b^2 < 1 by nlinarith)
  have hp0 : 0 < p := (sq_nonneg b).trans_lt hbp
  have hsmall : ∀ᶠ d : ℝ in nhds 0,
      b^2 < (1-d)^2*p ∧ (1+2*d+d^2/2)*p < 1 := by
    have hc₁ : Continuous (fun d : ℝ => (1-d)^2*p) := by fun_prop
    have hc₂ : Continuous (fun d : ℝ => (1+2*d+d^2/2)*p) := by fun_prop
    have h₁ : b^2 < (fun d : ℝ => (1-d)^2*p) 0 := by simpa using hbp
    have h₂ : (fun d : ℝ => (1+2*d+d^2/2)*p) 0 < 1 := by simpa using hp
    exact (hc₁.continuousAt.eventually (lt_mem_nhds h₁)).and
      (hc₂.continuousAt.eventually (gt_mem_nhds h₂))
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.mp hsmall
  let d := min (ε/2) (1/2)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hd1 : d < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hdc : dist d 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hd.le]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨hrb, hrp⟩ := hε' hdc
  let r := (1-d)^2*p
  obtain ⟨K, hK⟩ := exists_nat_gt (max 2 (max (r/(r-b^2)) (4/(b-a)^2)))
  let q : ℝ := K
  have hq : 1 < q := by
    change max 2 _ < q at hK
    linarith [lt_of_le_of_lt (le_max_left 2 _) hK]
  have hKn : 1 < K := by
    change (1 : ℝ) < (K : ℝ) at hq
    exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hcor : a + 2 / Real.sqrt q < b := by
    have hx : 4/(b-a)^2 < q :=
      (le_max_right (r/(r-b^2)) _).trans_lt ((le_max_right 2 _).trans_lt hK)
    have hsq := (div_lt_iff₀ (by positivity : 0 < (b-a)^2)).mp hx
    have hh : (2 : ℝ) < (b-a)*Real.sqrt q := by
      apply (sq_lt_sq₀ (by norm_num) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt hqpos.le]
      nlinarith
    have := (div_lt_iff₀ (Real.sqrt_pos.mpr hqpos)).mpr hh
    linarith
  have hrate : b^2 < r*(1-1/q) := by
    have hx : r/(r-b^2) < q :=
      (le_max_left _ _).trans_lt ((le_max_right 2 _).trans_lt hK)
    have hh : r < q*(r-b^2) := (div_lt_iff₀ (sub_pos.mpr hrb)).mp hx
    apply (lt_of_mul_lt_mul_right _ hqpos.le)
    calc
      b^2 * q < r*q-r := by linarith
      _ = r*(1-1/q)*q := by field_simp
  have hpow : Tendsto (fun k : ℕ => K^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hKn
  have hpow' : Tendsto (fun k : ℕ => K^(k+1)) atTop atTop :=
    hpow.comp (tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id)
  have hlogq := Real.log_pos hq
  have hgeo : ∀ᶠ k : ℕ in atTop,
      Real.sqrt q * lilScale (K^k) ≤ lilScale (K^(k+1)) := by
    have ht := (tendsto_pow_atTop_atTop_of_one_lt hq).eventually_ge_atTop (Real.exp 1)
    filter_upwards [ht] with k hk
    have hpowle : q^k ≤ q^(k+1) := pow_le_pow_right₀ hq.le (by omega)
    have hlog : 1 ≤ Real.log (q^k) := by
      simpa using Real.log_le_log (Real.exp_pos 1) hk
    have hle : Real.log (Real.log (q^k)) ≤ Real.log (Real.log (q^(k+1))) :=
      Real.log_le_log (by linarith) (Real.log_le_log (pow_pos hqpos _) hpowle)
    have hL : 0 ≤ Real.log (Real.log (q^k)) := Real.log_nonneg hlog
    apply (sq_le_sq₀ (by unfold lilScale; positivity) (Real.sqrt_nonneg _)).mp
    unfold lilScale
    push_cast
    change (Real.sqrt q * Real.sqrt (2*q^k*Real.log (Real.log (q^k))))^2 ≤
      (Real.sqrt (2*q^(k+1)*Real.log (Real.log (q^(k+1)))))^2
    rw [mul_pow, Real.sq_sqrt hqpos.le, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (mul_nonneg (by positivity) (hL.trans hle))]
    calc
      q*(2*q^k*Real.log (Real.log (q^k))) =
        (2*q^(k+1))*Real.log (Real.log (q^k)) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
  have hscale : ∀ᶠ k : ℕ in atTop,
      b * lilScale (K^(k+1)) ≤ (1-d)*Real.sqrt (2*(q-1)*q^k*(p*Real.log (k : ℝ))) := by
    have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have ht := ((hl.const_mul_atTop (sub_pos.mpr hrate)).eventually_ge_atTop
      (b^2 * Real.log (2*Real.log q)))
    filter_upwards [ht, eventually_ge_atTop (1 : ℕ), hpow'.eventually lil_pos_eventually] with k hk hk1 hlil
    have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
    have hlog : Real.log (Real.log (q^(k+1))) ≤ Real.log (k : ℝ) + Real.log (2*Real.log q) := by
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one, ← Real.log_mul hk0.ne' (by positivity)]
      apply Real.log_le_log (by positivity)
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      nlinarith [mul_nonneg (sub_nonneg.mpr hk') hlogq.le]
    have hcomp : b^2 * Real.log (Real.log (q^(k+1))) ≤ r*(1-1/q)*Real.log (k : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hlog (sq_nonneg b)
      dsimp at hk
      linarith
    have hrad : 0 ≤ 2*q^(k+1)*Real.log (Real.log (q^(k+1))) := by
      unfold lilScale at hlil
      push_cast at hlil
      exact (Real.sqrt_pos.mp hlil).le
    apply (sq_le_sq₀ (by positivity) (mul_nonneg (sub_nonneg.mpr hd1.le) (Real.sqrt_nonneg _))).mp
    rw [mul_pow, mul_pow, lilScale]
    push_cast
    change b^2 * (Real.sqrt (2*q^(k+1)*Real.log (Real.log (q^(k+1)))))^2 ≤ _
    rw [Real.sq_sqrt hrad, Real.sq_sqrt (by positivity)]
    calc
      b^2 * (2*q^(k+1)*Real.log (Real.log (q^(k+1)))) =
        (2*q^(k+1))*(b^2*Real.log (Real.log (q^(k+1)))) := by ring
      _ ≤ (2*q^(k+1))*(r*(1-1/q)*Real.log (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hcomp (by positivity)
      _ = _ := by dsimp [r]; rw [pow_succ]; field_simp
  filter_upwards [block_frequently K hKn hp0 hd hrp, lil_upper 2 (by norm_num)] with ω hw hω
  have huv := hpow.eventually hω
  have hgood := ((hw.and_eventually (huv.and (hgeo.and (hscale.and (hpow'.eventually lil_pos_eventually)))))).mono
    (fun k ⟨hk, hprev, hgeom, hbound, hpos⟩ => show a * lilScale (K^(k+1)) < |(position ω (K^(k+1)) : ℝ)| from by
      have hscale' : 2 * lilScale (K^k) ≤ (2 / Real.sqrt q) * lilScale (K^(k+1)) := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ (Real.sqrt_pos.mpr hqpos)).mpr
        linarith [show 2 * (Real.sqrt q * lilScale (K^k)) ≤ 2 * lilScale (K^(k+1)) by linarith]
      have hneg : -(2 * lilScale (K^k)) ≤ (position ω (K^k) : ℝ) :=
        neg_le.mp ((neg_le_abs _).trans hprev)
      have hh : b * lilScale (K^(k+1)) ≤
          (position ω (K^(k+1)) : ℝ) - (position ω (K^k) : ℝ) := hbound.trans hk
      have hstrict := mul_lt_mul_of_pos_right hcor hpos
      linarith [le_abs_self (position ω (K^(k+1)) : ℝ)])
  rw [frequently_atTop] at hgood ⊢
  intro N
  obtain ⟨i, hi⟩ := eventually_atTop.1 (hpow'.eventually_ge_atTop N)
  obtain ⟨k, hk, hk'⟩ := hgood i
  exact ⟨_, hi k hk, hk'⟩

private lemma lil_threshold {f : ℕ → ℝ} (hf : ∀ n, 0 < f n) {c : ℝ} (hc : 0 < c)
    (hlim : Tendsto (fun n => f n / lilScale n) atTop (nhds c)) :
    fairProduct {ω | Crosses f ω} = 1 ↔ c ≤ 1 := by
  rw [← (show fairProduct Set.univ = 1 from measure_univ),
    ← ae_iff_measure_eq (crosses_meas hf).nullMeasurableSet]
  have hscaled (t : ℝ) : Tendsto (fun n => t * (f n / lilScale n)) atTop (nhds (t*c)) :=
    hlim.const_mul t
  constructor
  · intro h
    by_contra! hgt
    let t := (c+1)/(2*c)
    have ht : t < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have htc : 1 < t*c := by
      have he : t*c = (c+1)/2 := by dsimp [t]; field_simp
      linarith
    obtain ⟨a, ha, hat⟩ := exists_between htc
    have H : ∀ᶠ n in atTop, a * lilScale n < t * f n := by
      filter_upwards [(hscaled t).eventually (lt_mem_nhds hat), lil_pos_eventually] with n hn hs
      have hh := mul_lt_mul_of_pos_right hn hs
      have he : t * (f n / lilScale n) * lilScale n = t * f n := by
        rw [mul_assoc, div_mul_cancel₀ _ hs.ne']
      exact he ▸ hh
    obtain ⟨ω, hω, hω'⟩ := (h.and (lil_upper a ha)).exists
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hω'.and H)
    obtain ⟨n, hn, hn'⟩ := hω t ht M
    have ⟨h₁, h₂⟩ := hM n hn
    linarith
  · intro hc1
    have H (m : ℕ) : ∀ᵐ ω ∂fairProduct, ∀ M : ℕ, 2 ≤ m → 2 ≤ M →
        ∃ n ≥ M, threshold m * f n < |(position ω n : ℝ)| := by
      by_cases hm : 2 ≤ m
      · have ht := threshold_lt m hm
        have htn : 0 ≤ threshold m := by
          have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
          unfold threshold
          have : 1 / (m : ℝ) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
          linarith
        have htc : threshold m * c < 1 := (mul_le_of_le_one_right htn hc1).trans_lt ht
        obtain ⟨a, ha, ha1⟩ := exists_between (max_lt (by norm_num : (0 : ℝ) < 1) htc)
        have ha0 := (le_max_left 0 _).trans_lt ha
        have hta := (le_max_right 0 _).trans_lt ha
        have H' : ∀ᶠ n in atTop, threshold m * f n < a * lilScale n := by
          filter_upwards [(hscaled (threshold m)).eventually (gt_mem_nhds hta), lil_pos_eventually] with n hn hs
          have hh := mul_lt_mul_of_pos_right hn hs
          have he : threshold m * (f n / lilScale n) * lilScale n = threshold m * f n := by
            rw [mul_assoc, div_mul_cancel₀ _ hs.ne']
          exact he ▸ hh
        filter_upwards [lil_lower ha0 ha1] with ω hω M _ _
        exact frequently_atTop.mp ((hω.and_eventually H').mono (fun _ h => h.2.trans h.1)) M
      · exact Filter.Eventually.of_forall fun _ _ h _ => (hm h).elim
    exact (ae_all_iff.mpr H).mono fun ω hω =>
      (crosses_iff hf ω).mpr fun m M hm hM => hω m M hm hM

theorem OMA.solution : type_of% @OMA.S_mo_71716.main := by
  intro μ _ hμ f _ hf
  refine ⟨window_criterion hμ hf, ?_⟩
  intro c hc hlim
  rw [fair_unique hμ]
  exact lil_threshold hf hc hlim
