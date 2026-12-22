import OMAStatements.S_mo_207503

open MeasureTheory OMA.S_mo_207503

namespace OMA.T

noncomputable instance instMS : MeasurableSpace ℚ_[3] := borel _
instance instBS : BorelSpace ℚ_[3] := ⟨rfl⟩

abbrev TS := TestSpace 3

lemma supp_bound (ψ : TS) : ∃ R : ℕ, ∀ x, ψ.1 x ≠ 0 → ‖x‖ ≤ (3:ℝ) ^ R := by
  obtain ⟨r, hr⟩ := ψ.2.2.isBounded.subset_closedBall (0 : ℚ_[3])
  obtain ⟨R, hR⟩ := pow_unbounded_of_one_lt r (by norm_num : (1:ℝ) < 3)
  refine ⟨R, fun x hx => ?_⟩
  have := hr (subset_tsupport _ hx)
  simp only [Metric.mem_closedBall, dist_zero_right] at this
  linarith

lemma cont (ψ : TS) : Continuous ψ.1 := ψ.2.1.continuous

lemma integrable_shift (ψ : TS) (b : ℚ_[3]) :
    Integrable (fun x => ψ.1 (x + b)) (Measure.addHaar : Measure ℚ_[3]) := by
  have h1 : Continuous (fun x => ψ.1 (x + b)) := (cont ψ).comp (continuous_id.add continuous_const)
  have h2 : HasCompactSupport (fun x => ψ.1 (x + b)) := by
    exact ψ.2.2.comp_homeomorph (Homeomorph.addRight b)
  exact h1.integrable_of_hasCompactSupport h2

noncomputable def F : TS →ₗ[ℝ] ℝ where
  toFun ψ := ∫ x, ψ.1 x ∂(Measure.addHaar : Measure ℚ_[3])
  map_add' ψ χ := by
    have := integral_add (integrable_shift ψ 0) (integrable_shift χ 0)
    simpa using this
  map_smul' c ψ := by
    simp [integral_const_mul]


section disc
variable {ι : Type*} (w : ι → ℝ) (b : ι → ℚ_[3])
    (hb : ∀ R : ℕ, ∃ s : Finset ι, ∀ i, ‖b i‖ ≤ (3:ℝ)^R → i ∈ s)

include hb in
lemma vanish (ψ : TS) : ∃ s : Finset ι, ∀ i ∉ s, ψ.1 (b i) = 0 := by
  obtain ⟨R, hR⟩ := supp_bound ψ
  obtain ⟨s, hs⟩ := hb R
  refine ⟨s, fun i hi => ?_⟩
  by_contra h
  exact hi (hs i (hR _ h))

noncomputable def disc : TS →ₗ[ℝ] ℝ where
  toFun ψ := ∑' i, w i * ψ.1 (b i)
  map_add' ψ χ := by
    classical
    obtain ⟨s, hs⟩ := vanish b hb ψ
    obtain ⟨t, ht⟩ := vanish b hb χ
    have e1 : (∑' i, w i * (ψ + χ).1 (b i)) = ∑ i ∈ s ∪ t, w i * (ψ + χ).1 (b i) := by
      apply tsum_eq_sum
      intro i hi
      simp only [Finset.mem_union, not_or] at hi
      simp [hs i hi.1, ht i hi.2]
    have e2 : (∑' i, w i * ψ.1 (b i)) = ∑ i ∈ s ∪ t, w i * ψ.1 (b i) := by
      apply tsum_eq_sum
      intro i hi
      simp only [Finset.mem_union, not_or] at hi
      simp [hs i hi.1]
    have e3 : (∑' i, w i * χ.1 (b i)) = ∑ i ∈ s ∪ t, w i * χ.1 (b i) := by
      apply tsum_eq_sum
      intro i hi
      simp only [Finset.mem_union, not_or] at hi
      simp [ht i hi.2]
    rw [e1, e2, e3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_add]
  map_smul' c ψ := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← tsum_mul_left]
    congr 1
    funext i
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

lemma disc_apply (ψ : TS) (s : Finset ι) (h : ∀ i ∉ s, ψ.1 (b i) = 0) :
    disc w b hb ψ = ∑ i ∈ s, w i * ψ.1 (b i) := by
  show (∑' i, w i * ψ.1 (b i)) = _
  apply tsum_eq_sum
  intro i hi
  simp [h i hi]

lemma outer_apply (k : ℕ) (φ : TS) (s : Finset ι) (hs : ∀ i, i ∈ s ↔ ‖b i‖ ≤ (3:ℝ)^k)
    (x : ℚ_[3]) :
    (outerTest (disc w b hb) k φ).1 x = ∑ i ∈ s, w i * φ.1 (x + b i) := by
  show disc w b hb (innerTest k φ x) = _
  rw [disc_apply w b hb _ s]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hm : b i ∈ Metric.closedBall (0:ℚ_[3]) (((3:ℕ):ℝ)^k) := by
      rw [mem_closedBall_zero_iff]; push_cast; exact (hs i).1 hi
    simp only [innerTest, Set.indicator_of_mem hm]
  · intro i hi
    have hm : b i ∉ Metric.closedBall (0:ℚ_[3]) (((3:ℕ):ℝ)^k) := by
      rw [mem_closedBall_zero_iff]; push_cast; exact fun h => hi ((hs i).2 h)
    simp only [innerTest, Set.indicator_of_notMem hm]

lemma F_outer (k : ℕ) (φ : TS) (s : Finset ι) (hs : ∀ i, i ∈ s ↔ ‖b i‖ ≤ (3:ℝ)^k) :
    F (outerTest (disc w b hb) k φ) = (∑ i ∈ s, w i) * F φ := by
  show ∫ x, (outerTest (disc w b hb) k φ).1 x ∂(Measure.addHaar : Measure ℚ_[3]) = _
  simp_rw [outer_apply w b hb k φ s hs]
  rw [integral_finsetSum]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    congr 1
    exact integral_add_right_eq_self (fun x => φ.1 x) (b i)
  · intro i _
    exact (integrable_shift φ (b i)).const_mul _

end disc

noncomputable def a (n : ℕ) : ℚ_[3] := ((3:ℚ_[3])^n)⁻¹

lemma norm_three : ‖(3:ℚ_[3])‖ = (3:ℝ)⁻¹ := by
  have := Padic.norm_p (p := 3)
  simpa using this

lemma norm_two : ‖(2:ℚ_[3])‖ = 1 := by
  have := (Padic.norm_natCast_eq_one_iff (p := 3) (n := 2)).2 (by norm_num)
  simpa using this

lemma norm_a (n : ℕ) : ‖a n‖ = (3:ℝ)^n := by
  simp [a, norm_inv, norm_pow, norm_three]

lemma pow_le_iff (n k : ℕ) : (3:ℝ)^n ≤ 3^k ↔ n ≤ k :=
  pow_le_pow_iff_right₀ (by norm_num)

lemma norm_aa (n m : ℕ) : ‖a n + a m‖ = (3:ℝ)^(max n m) := by
  rcases lt_trichotomy n m with h | h | h
  · have hlt : ‖a n‖ < ‖a m‖ := by
      rw [norm_a, norm_a]; exact pow_lt_pow_right₀ (by norm_num) h
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le,
      max_eq_right h.le, norm_a]
  · subst h
    rw [← two_mul, norm_mul, norm_two, one_mul, norm_a, max_self]
  · have hlt : ‖a m‖ < ‖a n‖ := by
      rw [norm_a, norm_a]; exact pow_lt_pow_right₀ (by norm_num) h
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le,
      max_eq_left h.le, norm_a]

lemma hbA : ∀ R : ℕ, ∃ s : Finset ℕ, ∀ i, ‖a i‖ ≤ (3:ℝ)^R → i ∈ s := fun R =>
  ⟨Finset.range (R+1), fun i hi => by
    rw [norm_a, pow_le_iff] at hi; simp; omega⟩

lemma hbAA : ∀ R : ℕ, ∃ s : Finset (ℕ × ℕ),
    ∀ i, ‖(fun q : ℕ × ℕ => a q.1 + a q.2) i‖ ≤ (3:ℝ)^R → i ∈ s := fun R =>
  ⟨Finset.range (R+1) ×ˢ Finset.range (R+1), fun i hi => by
    simp only [norm_aa, pow_le_iff] at hi
    simp only [Finset.mem_product, Finset.mem_range]; omega⟩

noncomputable def c : ℕ → ℝ
  | 0 => 1
  | n+1 => (1/2:ℝ)^(n+1) - (1/2)^n

noncomputable def d : ℕ → ℝ
  | 0 => 1
  | n+1 => (2:ℝ)^(n+1) - 2^n

lemma sum_c (k : ℕ) : ∑ n ∈ Finset.range (k+1), c n = (1/2:ℝ)^k := by
  induction k with
  | zero => simp [c]
  | succ k ih => rw [Finset.sum_range_succ, ih]; simp [c]

lemma sum_d (k : ℕ) : ∑ n ∈ Finset.range (k+1), d n = (2:ℝ)^k := by
  induction k with
  | zero => simp [d]
  | succ k ih => rw [Finset.sum_range_succ, ih]; simp [d]

noncomputable def G : TS →ₗ[ℝ] ℝ := disc c a hbA
noncomputable def H : TS →ₗ[ℝ] ℝ := disc d a hbA
noncomputable def GH : TS →ₗ[ℝ] ℝ :=
  disc (fun q : ℕ × ℕ => c q.1 * d q.2) (fun q => a q.1 + a q.2) hbAA

lemma memA (k : ℕ) : ∀ i, i ∈ Finset.range (k+1) ↔ ‖a i‖ ≤ (3:ℝ)^k := by
  intro i; rw [norm_a, pow_le_iff]; simp

lemma memAA (k : ℕ) : ∀ i, i ∈ Finset.range (k+1) ×ˢ Finset.range (k+1) ↔
    ‖(fun q : ℕ × ℕ => a q.1 + a q.2) i‖ ≤ (3:ℝ)^k := by
  intro i; simp only [norm_aa, pow_le_iff, Finset.mem_product, Finset.mem_range]; omega

lemma conv1 : IsConv F G 0 := by
  intro φ
  have e : (fun k : ℕ => F (outerTest G k φ)) = fun k => (1/2:ℝ)^k * F φ := by
    funext k
    rw [G, F_outer c a hbA k φ _ (memA k), sum_c]
  rw [e]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const (F φ)

lemma conv2 : IsConv (0 : TS →ₗ[ℝ] ℝ) H 0 := by
  intro φ
  simp

lemma conv4 : IsConv F GH F := by
  intro φ
  have e : (fun k : ℕ => F (outerTest GH k φ)) = fun k => F φ := by
    funext k
    rw [GH, F_outer _ _ hbAA k φ _ (memAA k), Finset.sum_product, ← Finset.sum_mul_sum,
      sum_c, sum_d, ← mul_pow]
    norm_num
  rw [e]
  exact tendsto_const_nhds

lemma conv3 : IsConv G H GH := by
  intro φ
  obtain ⟨R, hR⟩ := supp_bound φ
  have vz : ∀ n m, R < max n m → φ.1 (a n + a m) = 0 := by
    intro n m h
    by_contra hne
    have := hR _ hne
    rw [norm_aa, pow_le_iff] at this
    omega
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨R, fun k hk => ?_⟩
  have hout : ∀ n, (outerTest H k φ).1 (a n) = ∑ m ∈ Finset.range (k+1), d m * φ.1 (a n + a m) :=
    fun n => outer_apply d a hbA k φ _ (memA k) (a n)
  symm
  rw [G, disc_apply c a hbA _ (Finset.range (k+1))]
  · rw [GH, disc_apply _ _ hbAA _ (Finset.range (k+1) ×ˢ Finset.range (k+1))]
    · rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hout, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    · intro q hq
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hq
      rw [vz q.1 q.2 (by omega)]
  · intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    rw [hout]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [vz n m (by omega)]
    simp

lemma clopenB : IsClopen (Metric.closedBall (0:ℚ_[3]) 1) :=
  IsUltrametricDist.isClopen_closedBall 0 one_ne_zero

noncomputable def φ0 : TS :=
  ⟨(Metric.closedBall (0:ℚ_[3]) 1).indicator 1, by
    refine ⟨?_, ?_⟩
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro y
      by_cases hy : y ∈ Metric.closedBall (0:ℚ_[3]) 1
      · filter_upwards [clopenB.isOpen.mem_nhds hy] with z hz
        rw [Set.indicator_of_mem hz, Set.indicator_of_mem hy]; rfl
      · filter_upwards [clopenB.isClosed.isOpen_compl.mem_nhds hy] with z hz
        rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hy]
    · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 _)
        Set.support_indicator_subset⟩

lemma F_φ0 : F φ0 ≠ 0 := by
  show ∫ x, (Metric.closedBall (0:ℚ_[3]) 1).indicator 1 x ∂(Measure.addHaar : Measure ℚ_[3]) ≠ 0
  rw [integral_indicator_one Metric.isClosed_closedBall.measurableSet]
  apply ne_of_gt
  rw [measureReal_def]
  apply ENNReal.toReal_pos
  · exact (clopenB.isOpen.measure_pos _ ⟨0, by simp⟩).ne'
  · exact (isCompact_closedBall (0:ℚ_[3]) 1).measure_lt_top.ne

end OMA.T

theorem OMA.solution : type_of% @OMA.S_mo_207503.main := by
  intro Hall
  have h := Hall 3 OMA.T.F OMA.T.G OMA.T.H 0 OMA.T.GH 0 OMA.T.F
    OMA.T.conv1 OMA.T.conv2 OMA.T.conv3 OMA.T.conv4
  apply OMA.T.F_φ0
  rw [← h]
  rfl
