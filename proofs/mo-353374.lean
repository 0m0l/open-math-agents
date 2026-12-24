import OMAStatements.S_mo_353374

namespace OMA.S_mo_353374

private lemma exists_dyadic_bracket {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, (2 : ℝ) ^ k ≤ x ∧ x < (2 : ℝ) ^ (k + 1) := by
  let n : ℕ := Nat.floor x
  have hn1 : 1 ≤ n := Nat.le_floor (by simpa using hx)
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  let k : ℕ := Nat.log 2 n
  refine ⟨k, ?_, ?_⟩
  · have h1 : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (Nat.ne_of_gt hn_pos)
    have h2 : ((2 ^ k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h1
    push_cast at h2
    exact le_trans h2 (Nat.floor_le (le_trans zero_le_one hx))
  · have h1 : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : (n + 1 : ℕ) ≤ 2 ^ (k + 1) := h1
    have h3 : ((n + 1 : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := Nat.cast_le.mpr h2
    push_cast at h3
    exact lt_of_lt_of_le (Nat.lt_floor_add_one x) h3

private lemma indicator_scale_eq {Ω : Type*} (c : ℝ) (A : Set Ω) :
    (fun ω => c * Set.indicator A (fun _ => (1 : ℝ)) ω) =
    Set.indicator A (fun _ => c) := by
  ext ω
  by_cases h : ω ∈ A <;> simp [h]

end OMA.S_mo_353374

theorem OMA.solution : type_of% @OMA.S_mo_353374.main := by
  intro Ω _ μ _ X p r hp hpr C hC hfund f hf hInt
  have hr : 0 < r := lt_trans hp hpr
  let I : ENNReal := ∫⁻ ω, (ENNReal.ofReal |f ω|) ^ r ∂μ
  have hI : I ≠ ⊤ := hInt
  let A : ℕ → Set Ω := fun k => {ω | (2 : ℝ) ^ k ≤ |f ω| ∧ |f ω| < (2 : ℝ) ^ (k + 1)}
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := by
    intro k
    have h1 : MeasurableSet {ω | (2 : ℝ) ^ k ≤ |f ω|} :=
      measurableSet_le measurable_const hf.abs
    have h2 : MeasurableSet {ω | |f ω| < (2 : ℝ) ^ (k + 1)} :=
      measurableSet_lt hf.abs measurable_const
    exact h1.inter h2
  let g : ℕ → Ω → ℝ := fun n =>
    match n with
    | 0 => Set.indicator Set.univ (fun _ => (1 : ℝ))
    | k + 1 => fun ω => (2 : ℝ) ^ (k + 1) * Set.indicator (A k) (fun _ => (1 : ℝ)) ω
  have hdom : ∀ ω, ENNReal.ofReal |f ω| ≤ ∑' n, ENNReal.ofReal |g n ω| := by
    intro ω
    by_cases h1 : |f ω| < 1
    · refine le_trans ?_ (ENNReal.le_tsum (0 : ℕ))
      apply ENNReal.ofReal_le_ofReal
      simp [g, le_of_lt h1]
    · push_neg at h1
      rcases OMA.S_mo_353374.exists_dyadic_bracket h1 with ⟨k, hk1, hk2⟩
      refine le_trans ?_ (ENNReal.le_tsum (k + 1))
      apply ENNReal.ofReal_le_ofReal
      have hmem : ω ∈ A k := ⟨hk1, hk2⟩
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by positivity
      simp [g, hmem, abs_of_nonneg hpos, le_of_lt hk2]
  have hle : X.norm f ≤ ∑' n, X.norm (g n) := X.countable_subadd f g hdom
  -- Show the tsum is < ⊤
  have htsum_ne_top : (∑' n, X.norm (g n)) ≠ ⊤ := by
    have hsplit : (∑' n : ℕ, X.norm (g n)) ≤ X.norm (g 0) + ∑' k : ℕ, X.norm (g (k + 1)) := by
      rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      have hsub : s ⊆ Finset.range (s.sup id + 1) := by
        intro n hn
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
      calc ∑ n ∈ s, X.norm (g n)
          ≤ ∑ n ∈ Finset.range (s.sup id + 1), X.norm (g n) := Finset.sum_le_sum_of_subset hsub
        _ = (∑ k ∈ Finset.range (s.sup id), X.norm (g (k + 1))) + X.norm (g 0) :=
            Finset.sum_range_succ' (fun n => X.norm (g n)) (s.sup id)
        _ = X.norm (g 0) + ∑ k ∈ Finset.range (s.sup id), X.norm (g (k + 1)) := add_comm _ _
        _ ≤ X.norm (g 0) + ∑' k : ℕ, X.norm (g (k + 1)) := by
            gcongr
            exact ENNReal.sum_le_tsum _
    refine ne_top_of_le_ne_top ?_ hsplit
    apply ENNReal.add_ne_top.mpr
    constructor
    · -- n = 0 term
      have h0 : X.norm (g 0) ≤ C * (μ Set.univ) ^ (1 / p) := hfund Set.univ MeasurableSet.univ
      have huniv : μ Set.univ = 1 := MeasureTheory.measure_univ
      rw [huniv, ENNReal.one_rpow, mul_one] at h0
      exact ne_top_of_le_ne_top hC h0
    · -- k + 1 terms
      let q : ℝ := (2 : ℝ) ^ (1 - r / p)
      have hq_pos : 0 < q := by positivity
      have hq_lt_one : q < 1 := by
        have hexp : 1 - r / p < 0 := by
          have : 1 < r / p := (one_lt_div hp).mpr hpr
          linarith
        exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp
      have hterm : ∀ k : ℕ, X.norm (g (k + 1)) ≤
          (ENNReal.ofReal 2 * C * I ^ (1 / p)) * (ENNReal.ofReal q) ^ k := by
        intro k
        have hsc : X.norm (g (k + 1)) =
            ENNReal.ofReal |(2 : ℝ) ^ (k + 1)| * X.norm (Set.indicator (A k) (fun _ => (1 : ℝ))) :=
          X.scale ((2 : ℝ) ^ (k + 1)) (Set.indicator (A k) (fun _ => (1 : ℝ)))
        rw [hsc, abs_of_nonneg (by positivity)]
        have hfA : X.norm (Set.indicator (A k) (fun _ => (1 : ℝ))) ≤ C * (μ (A k)) ^ (1 / p) :=
          hfund (A k) (hA_meas k)
        -- Markov bound: (2^k)^r * μ(A k) ≤ I
        have hmarkov : (ENNReal.ofReal ((2 : ℝ) ^ k)) ^ r * μ (A k) ≤ I := by
          calc (ENNReal.ofReal ((2 : ℝ) ^ k)) ^ r * μ (A k)
              = ∫⁻ _ in A k, (ENNReal.ofReal ((2 : ℝ) ^ k)) ^ r ∂μ := by
                rw [MeasureTheory.setLIntegral_const]
            _ ≤ ∫⁻ ω in A k, (ENNReal.ofReal |f ω|) ^ r ∂μ := by
                apply MeasureTheory.setLIntegral_mono' (hA_meas k)
                intro ω hω
                exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hω.1) (le_of_lt hr)
            _ ≤ ∫⁻ ω, (ENNReal.ofReal |f ω|) ^ r ∂μ :=
                MeasureTheory.setLIntegral_le_lintegral (A k) _
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have h2k_ne_zero : (ENNReal.ofReal ((2 : ℝ) ^ k)) ^ r ≠ 0 := by
          rw [ENNReal.ofReal_rpow_of_pos h2k_pos]
          exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos h2k_pos r))
        have h2k_ne_top : (ENNReal.ofReal ((2 : ℝ) ^ k)) ^ r ≠ ⊤ := by
          rw [ENNReal.ofReal_rpow_of_pos h2k_pos]
          exact ENNReal.ofReal_ne_top
        have hmu_le : μ (A k) ≤ ((ENNReal.ofReal ((2 : ℝ) ^ k)) ^ r)⁻¹ * I := by
          calc μ (A k)
              = ((ENNReal.ofReal ((2 : ℝ) ^ k)) ^ r)⁻¹ *
                  ((ENNReal.ofReal ((2 : ℝ) ^ k)) ^ r * μ (A k)) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel h2k_ne_zero h2k_ne_top, one_mul]
            _ ≤ ((ENNReal.ofReal ((2 : ℝ) ^ k)) ^ r)⁻¹ * I := by gcongr
        have hpow_le : (μ (A k)) ^ (1 / p) ≤
            (ENNReal.ofReal ((2 : ℝ) ^ k)) ^ (-(r / p)) * I ^ (1 / p) := by
          calc (μ (A k)) ^ (1 / p)
              ≤ (((ENNReal.ofReal ((2 : ℝ) ^ k)) ^ r)⁻¹ * I) ^ (1 / p) :=
                ENNReal.rpow_le_rpow hmu_le (by positivity)
            _ = (((ENNReal.ofReal ((2 : ℝ) ^ k)) ^ r)⁻¹) ^ (1 / p) * I ^ (1 / p) :=
                ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
            _ = (ENNReal.ofReal ((2 : ℝ) ^ k)) ^ (-(r / p)) * I ^ (1 / p) := by
                congr 1
                rw [← ENNReal.rpow_neg, ← ENNReal.rpow_mul]
                congr 1
                ring
        calc ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * X.norm (Set.indicator (A k) (fun _ => (1 : ℝ)))
            ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * (C * (μ (A k)) ^ (1 / p)) := by gcongr
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
                (C * ((ENNReal.ofReal ((2 : ℝ) ^ k)) ^ (-(r / p)) * I ^ (1 / p))) := by gcongr
          _ = (ENNReal.ofReal 2 * C * I ^ (1 / p)) * (ENNReal.ofReal q) ^ k := by
              have hq_eq : (ENNReal.ofReal q) ^ k =
                  ENNReal.ofReal ((2 : ℝ) ^ k) * (ENNReal.ofReal ((2 : ℝ) ^ k)) ^ (-(r / p)) := by
                rw [← ENNReal.ofReal_pow (le_of_lt hq_pos)]
                rw [ENNReal.ofReal_rpow_of_pos h2k_pos]
                rw [← ENNReal.ofReal_mul (le_of_lt h2k_pos)]
                congr 1
                dsimp [q]
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                congr 1
                ring
              have h2kp1 : ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) =
                  ENNReal.ofReal 2 * ENNReal.ofReal ((2 : ℝ) ^ k) := by
                rw [pow_succ', ENNReal.ofReal_mul (by norm_num)]
              rw [hq_eq, h2kp1]
              ring
      have hsum_le : (∑' k : ℕ, X.norm (g (k + 1))) ≤
          (ENNReal.ofReal 2 * C * I ^ (1 / p)) * ∑' k : ℕ, (ENNReal.ofReal q) ^ k := by
        rw [← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_le_tsum hterm
      have hgeom : (∑' k : ℕ, (ENNReal.ofReal q) ^ k) ≠ ⊤ := by
        rw [ENNReal.tsum_geometric]
        have hlt : ENNReal.ofReal q < 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hq_lt_one
        exact ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hlt))
      have hcoeff_ne_top : ENNReal.ofReal 2 * C * I ^ (1 / p) ≠ ⊤ := by
        apply ENNReal.mul_ne_top
        · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC
        · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hI
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hcoeff_ne_top hgeom) hsum_le
  exact ne_top_of_le_ne_top htsum_ne_top hle
