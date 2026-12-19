import OMAStatements.S_mo_453969

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Nat

namespace OMA.X_mo_453969

open OMA.S_mo_453969

private noncomputable def poisson (k : ℕ) : Measure ℕ :=
  poissonMeasure (k : ℝ≥0)

local instance (k : ℕ) : IsProbabilityMeasure (poisson k) := by
  unfold poisson
  infer_instance

private theorem poisson_center (k : ℕ) (hk : 0 < k) :
    Real.exp (-1) / Real.sqrt k ≤ (poisson k).real {k} := by
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hSt : Stirling.stirlingSeq k ≤ Real.exp 1 / Real.sqrt 2 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [← Stirling.stirlingSeq_one]
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le i)
  have hSqrt : Real.sqrt (2 * (k : ℝ)) = Real.sqrt 2 * Real.sqrt k :=
    Real.sqrt_mul (by norm_num) _
  have hD : 0 < Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by positivity
  have hF : (k ! : ℝ) ≤ Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k := by
    have h := (div_le_iff₀ hD).mp hSt
    rw [hSqrt] at h
    calc
      _ ≤ (Real.exp 1 / Real.sqrt 2) * ((Real.sqrt 2 * Real.sqrt k) * ((k : ℝ) / Real.exp 1) ^ k) := h
      _ = _ := by field_simp
  rw [poisson, poissonMeasure_real_singleton]
  push_cast
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ Real.exp (-1) / Real.sqrt k *
      (Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) :=
      mul_le_mul_of_nonneg_left hF (by positivity)
    _ = _ := by
      rw [div_pow, ← Real.exp_nat_mul, Real.exp_neg, Real.exp_neg]
      field_simp [ne_of_gt (Real.sqrt_pos.2 hkR)]

private theorem poisson_compare (m D k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (hkl : k ≤ m ^ 2) (hgap : m ^ 2 ≤ k + D * m) :
    Real.exp (-1 - (D : ℝ) ^ 2) / (m : ℝ) ≤ (poisson (m ^ 2)).real {k} := by
  let L : ℝ := (m : ℝ) ^ 2
  let d : ℝ := L - k
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hL : 0 < L := by positivity
  have ht : (k : ℝ) ≤ L := by
    dsimp [L]
    exact_mod_cast hkl
  have hdk : 0 ≤ d := sub_nonneg.mpr ht
  have hd : d ≤ (D : ℝ) * m := by
    dsimp [d, L]
    have hh : (m : ℝ) ^ 2 ≤ (k : ℝ) + (D : ℝ) * m := by exact_mod_cast hgap
    linarith
  have hratio : 0 < L / k := div_pos hL hkR
  have hlog := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hratio) hkR.le
  rw [inv_div] at hlog
  have hrewrite : (k : ℝ) * (1 - (k : ℝ) / L) - d = -(d ^ 2 / L) := by
    dsimp [d]
    field_simp [hL.ne']
    ring
  have hE : -(D : ℝ) ^ 2 ≤ (k : ℝ) * Real.log (L / k) - d := by
    have hsq : d ^ 2 ≤ (D : ℝ) ^ 2 * L := by
      dsimp [L]
      rw [← mul_pow]
      gcongr
    have hdiv := (div_le_iff₀ hL).mpr hsq
    linarith [hrewrite]
  have heq : (poisson (m ^ 2)).real {k} = (poisson k).real {k} *
      Real.exp ((k : ℝ) * Real.log (L / k) - d) := by
    simp only [poisson, poissonMeasure_real_singleton, NNReal.coe_natCast]
    push_cast
    change Real.exp (-L) * L ^ k / (k ! : ℝ) =
      Real.exp (-(k : ℝ)) * (k : ℝ) ^ k / (k ! : ℝ) * _
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hratio, div_pow]
    have hExp : Real.exp (-L) = Real.exp (-(k : ℝ)) / Real.exp d := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [d]
      ring
    rw [hExp]
    field_simp
  have hsqrt : Real.sqrt k ≤ (m : ℝ) := by
    simpa only [L, Real.sqrt_sq hmR.le] using Real.sqrt_le_sqrt ht
  calc
    _ = (Real.exp (-1) / (m : ℝ)) * Real.exp (-(D : ℝ) ^ 2) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ (Real.exp (-1) / Real.sqrt k) * Real.exp ((k : ℝ) * Real.log (L / k) - d) :=
      mul_le_mul (div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.sqrt_pos.2 hkR) hsqrt)
        (Real.exp_le_exp.mpr hE) (Real.exp_nonneg _) (by positivity)
    _ ≤ _ := heq ▸ mul_le_mul_of_nonneg_right (poisson_center k hk) (Real.exp_nonneg _)

private theorem poisson_lower_bound (D m : ℕ) (hm : D + 1 < m) :
    Real.exp (-1 - ((D + 1 : ℕ) : ℝ) ^ 2) ≤
      (poisson (m ^ 2)).real (Iic (m ^ 2 - D * m)) := by
  classical
  let K := m ^ 2 - D * m
  have hDm : (D + 1) * m < m ^ 2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_right hm (by omega)
  have hmK : m < K := by rw [Nat.add_mul, one_mul] at hDm; omega
  let S : Set ℕ := ⋃ i : Fin m, {K - (i : ℕ)}
  have hsub : S ⊆ Iic K := by
    intro k hk
    obtain ⟨i, rfl⟩ := Set.mem_iUnion.mp hk
    exact Nat.sub_le _ _
  have hdis : Pairwise (fun i j : Fin m => Disjoint ({K - (i : ℕ)} : Set ℕ) {K - (j : ℕ)}) := by
    intro i j hij
    apply Set.disjoint_singleton.mpr
    intro h
    apply hij
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  calc
    _ = ∑ _i : Fin m, Real.exp (-1 - ((D + 1 : ℕ) : ℝ) ^ 2) / (m : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      field_simp [hmR.ne']
    _ ≤ ∑ i : Fin m, (poisson (m ^ 2)).real {K - (i : ℕ)} := by
      apply Finset.sum_le_sum
      intro i _
      apply poisson_compare m (D + 1) (K - i) (by omega)
      · have hi := i.isLt
        omega
      · exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)
      · rw [Nat.add_mul, one_mul]
        have hi := i.isLt
        omega
    _ = (poisson (m ^ 2)).real S := (measureReal_iUnion_fintype hdis (fun _ => measurableSet_singleton _)).symm
    _ ≤ _ := measureReal_mono hsub

local instance : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  simp

private theorem sample_prob (n : ℕ) : IsProbabilityMeasure (uniformSample n) := by
  unfold uniformSample
  infer_instance

private def cumulative (w : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, w i

private theorem cumulative_succ (w : ℕ → ℕ) (j : ℕ) :
    cumulative w (j + 1) = cumulative w j + w j := Finset.sum_range_succ _ _

private theorem cumulative_mono (w : ℕ → ℕ) : Monotone (cumulative w) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)

private noncomputable def cut (w : ℕ → ℕ) (J n j : ℕ) : ℝ :=
  (cumulative w j : ℝ) / ((n : ℝ) + cumulative w J)

private theorem denominator_pos (w : ℕ → ℕ) (J : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < (n : ℝ) + cumulative w J :=
  add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hn) (Nat.cast_nonneg _)

private theorem cut_mono (w : ℕ → ℕ) (J n : ℕ) : Monotone (cut w J n) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (cumulative_mono w hij)) (by positivity)

private theorem cut_nonneg (w : ℕ → ℕ) (J n j : ℕ) : 0 ≤ cut w J n j := by unfold cut; positivity

private theorem cut_le_one (w : ℕ → ℕ) (J n : ℕ) (hn : 0 < n) {j : ℕ} (hj : j ≤ J) :
    cut w J n j ≤ 1 := by
  apply (div_le_one (denominator_pos w J hn)).2
  exact (Nat.cast_le.mpr (cumulative_mono w hj)).trans (le_add_of_nonneg_left (by positivity))

private def cell (w : ℕ → ℕ) (J n : ℕ) : Option (Fin J) → Set ℝ
  | none => Ioi (cut w J n J)
  | some j => if (j : ℕ) = 0 then Iic (cut w J n 1)
    else Ioc (cut w J n j) (cut w J n ((j : ℕ) + 1))

private theorem cell_measurable (w : ℕ → ℕ) (J n : ℕ) (o : Option (Fin J)) :
    MeasurableSet (cell w J n o) := by
  cases o with
  | none => exact measurableSet_Ioi
  | some j =>
    change MeasurableSet (if (j : ℕ) = 0 then Iic (cut w J n 1)
      else Ioc (cut w J n j) (cut w J n ((j : ℕ) + 1)))
    split
    · exact measurableSet_Iic
    · exact measurableSet_Ioc

private theorem mem_cell_some (w : ℕ → ℕ) (J n : ℕ) (j : Fin J) (x : ℝ) :
    x ∈ cell w J n (some j) ↔ x ≤ cut w J n ((j : ℕ) + 1) ∧
      ((j : ℕ) = 0 ∨ cut w J n j < x) := by
  unfold cell
  by_cases h : (j : ℕ) = 0 <;> simp [h, and_comm]

private theorem cell_cover (w : ℕ → ℕ) {J n : ℕ} (hJ : 0 < J) (x : ℝ) :
    ∃ o, x ∈ cell w J n o := by
  classical
  by_cases h : ∃ j : ℕ, j < J ∧ x ≤ cut w J n (j + 1)
  · let j := Nat.find h
    have hj := Nat.find_spec h
    refine ⟨some ⟨j, hj.1⟩, (mem_cell_some w J n _ x).mpr ⟨hj.2, ?_⟩⟩
    change j = 0 ∨ cut w J n j < x
    cases he : j with
    | zero => exact Or.inl rfl
    | succ i =>
      right
      by_contra! hle
      have hmin : j ≤ i := Nat.find_min' h ⟨by omega, by simpa only [he] using hle⟩
      omega
  · refine ⟨none, ?_⟩
    change cut w J n J < x
    exact lt_of_not_ge fun hh => h ⟨J - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩

private theorem cell_disjoint (w : ℕ → ℕ) (J n : ℕ) :
    Pairwise (fun a b => Disjoint (cell w J n a) (cell w J n b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro x ha hb
  cases a with
  | none =>
    cases b with
    | none => exact hab rfl
    | some j =>
      exact (not_le.mpr ha) (((mem_cell_some w J n j x).mp hb).1.trans
        (cut_mono w J n (Nat.succ_le_of_lt j.isLt)))
  | some i =>
    cases b with
    | none =>
      exact (not_le.mpr hb) (((mem_cell_some w J n i x).mp ha).1.trans
        (cut_mono w J n (Nat.succ_le_of_lt i.isLt)))
    | some j =>
      have hi := (mem_cell_some w J n i x).mp ha
      have hj := (mem_cell_some w J n j x).mp hb
      rcases lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
      · have hj0 : (j : ℕ) ≠ 0 := by omega
        exact (hj.2.resolve_left hj0).not_ge (hi.1.trans (cut_mono w J n (by omega)))
      · exact hab (congrArg some (Fin.ext h))
      · have hi0 : (i : ℕ) ≠ 0 := by omega
        exact (hi.2.resolve_left hi0).not_ge (hj.1.trans (cut_mono w J n (by omega)))

private def cellWeight (w : ℕ → ℕ) (J n : ℕ) : Option (Fin J) → ℝ
  | none => n
  | some j => w j

private theorem cell_probability (w : ℕ → ℕ) {J n : ℕ} (hn : 0 < n)
    (o : Option (Fin J)) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (cell w J n o) =
      cellWeight w J n o / ((n : ℝ) + cumulative w J) := by
  rw [measureReal_def, Measure.restrict_apply (cell_measurable w J n o)]
  cases o with
  | none =>
    change (volume (Ioi (cut w J n J) ∩ Icc 0 1)).toReal = _
    have hs : Ioi (cut w J n J) ∩ Icc 0 1 = Ioc (cut w J n J) 1 := by
      ext x
      simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
      constructor
      · exact fun h => ⟨h.1, h.2.2⟩
      · exact fun h => ⟨h.1, (cut_nonneg w J n J).trans h.1.le, h.2⟩
    rw [hs, ← measureReal_def, Real.volume_real_Ioc_of_le (cut_le_one w J n hn le_rfl)]
    change 1 - (cumulative w J : ℝ) / ((n : ℝ) + cumulative w J) =
      (n : ℝ) / ((n : ℝ) + cumulative w J)
    field_simp [(denominator_pos w J hn).ne']
    ring
  | some j =>
    by_cases hj : (j : ℕ) = 0
    · have hJ : 1 ≤ J := by have := j.isLt; omega
      simp only [cell, hj, if_true]
      have hs : Iic (cut w J n 1) ∩ Icc 0 1 = Icc 0 (cut w J n 1) := by
        ext x
        simp only [mem_inter_iff, mem_Iic, mem_Icc]
        constructor
        · exact fun h => ⟨h.2.1, h.1⟩
        · exact fun h => ⟨h.2, h.1, h.2.trans (cut_le_one w J n hn hJ)⟩
      rw [hs, ← measureReal_def, Real.volume_real_Icc_of_le (cut_nonneg w J n 1)]
      simp [cut, cumulative, cellWeight, hj]
    · simp only [cell, hj, if_false]
      have hs : Ioc (cut w J n j) (cut w J n ((j : ℕ) + 1)) ∩ Icc 0 1 =
          Ioc (cut w J n j) (cut w J n ((j : ℕ) + 1)) := by
        apply inter_eq_left.mpr
        intro x hx
        exact ⟨(cut_nonneg w J n _).trans hx.1.le,
          hx.2.trans (cut_le_one w J n hn (Nat.succ_le_of_lt j.isLt))⟩
      rw [hs, ← measureReal_def, Real.volume_real_Ioc_of_le (cut_mono w J n (Nat.le_succ _))]
      simp only [cut, cumulative_succ, Nat.cast_add, cellWeight]
      ring

private def labelBox (w : ℕ → ℕ) (J n : ℕ) (label : Fin n → Option (Fin J)) : Set (Fin n → ℝ) :=
  univ.pi fun i => cell w J n (label i)

private theorem box_measurable (w : ℕ → ℕ) (J n : ℕ) (label : Fin n → Option (Fin J)) :
    MeasurableSet (labelBox w J n label) :=
  MeasurableSet.univ_pi fun i => cell_measurable w J n (label i)

private theorem box_pairwise (w : ℕ → ℕ) (J n : ℕ) :
    Pairwise (fun a b => Disjoint (labelBox w J n a) (labelBox w J n b)) := by
  intro p q h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact disjoint_left.mpr fun _ hp hq =>
    disjoint_left.mp (cell_disjoint w J n hi)
      (Set.mem_univ_pi.mp hp i) (Set.mem_univ_pi.mp hq i)

private theorem box_prob (w : ℕ → ℕ) {J n : ℕ} (hn : 0 < n) (label : Fin n → Option (Fin J)) :
    (uniformSample n).real (labelBox w J n label) =
      (∏ i, cellWeight w J n (label i)) / ((n : ℝ) + cumulative w J) ^ n := by
  rw [uniformSample, labelBox, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, cell_probability w hn, Finset.prod_div_distrib]
  simp

private noncomputable def rate (w : ℕ → ℕ) (n : ℕ) (j : ℕ) : ℝ≥0 :=
  (w j : ℝ≥0) / (n : ℝ≥0)

private noncomputable def poissonArray (w : ℕ → ℕ) (J n : ℕ) : Measure (Fin J → Fin n → ℕ) :=
  Measure.pi fun j : Fin J => Measure.pi fun _ : Fin n => poissonMeasure (rate w n j)

private theorem array_prob (w : ℕ → ℕ) (J n : ℕ) :
    IsProbabilityMeasure (poissonArray w J n) := by
  unfold poissonArray
  infer_instance

private def encodeLabels {J n : ℕ} (labels : Fin n → Option (Fin J)) (j : Fin J) (i : Fin n) : ℕ :=
  if labels i = some j then 1 else 0

private theorem encode_injective (J n : ℕ) :
    Function.Injective (encodeLabels (J := J) (n := n)) := by
  intro b c h
  funext i
  by_cases he : b i = c i
  · exact he
  cases hb : b i
  · cases hc : c i with
    | none => rfl
    | some j =>
      have := congrFun (congrFun h j) i
      simp [encodeLabels, hb, hc] at this
  · rename_i j
    have hc : c i ≠ some j := fun H => he (hb.trans H.symm)
    have := congrFun (congrFun h j) i
    simp [encodeLabels, hb, hc] at this

private noncomputable def comparisonFactor (w : ℕ → ℕ) (J n : ℕ) : ℝ :=
  Real.exp (-(cumulative w J : ℝ)) * (1 + (cumulative w J : ℝ) / (n : ℝ)) ^ n

private theorem comparison_tendsto (w : ℕ → ℕ) (J : ℕ) :
    Tendsto (comparisonFactor w J) atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ => Real.exp (-(cumulative w J : ℝ)) *
    (1 + (cumulative w J : ℝ) / (n : ℝ)) ^ n) atTop (𝓝 1)
  simpa only [← Real.exp_add, neg_add_cancel, Real.exp_zero] using
    (Real.tendsto_one_add_div_pow_exp (cumulative w J : ℝ)).const_mul (Real.exp (-(cumulative w J : ℝ)))

private theorem array_atom (w : ℕ → ℕ) {J n : ℕ} (hn : 0 < n)
    (labels : Fin n → Option (Fin J)) :
    (poissonArray w J n).real {encodeLabels labels} =
      comparisonFactor w J n * (uniformSample n).real (labelBox w J n labels) := by
  classical
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hentry (j : Fin J) (i : Fin n) :
      (poissonMeasure (rate w n j)).real {encodeLabels labels j i} =
        Real.exp (-(w j : ℝ) / (n : ℝ)) *
          (if labels i = some j then (w j : ℝ) / (n : ℝ) else 1) := by
    rw [poissonMeasure_real_singleton]
    by_cases h : labels i = some j <;>
      simp [h, encodeLabels, rate, NNReal.coe_div, neg_div]
  have hin (i : Fin n) : (∏ j : Fin J,
      (if labels i = some j then (w j : ℝ) / (n : ℝ) else 1)) =
        cellWeight w J n (labels i) / (n : ℝ) := by
    cases h : labels i with
    | none => simp [cellWeight, hn'.ne']
    | some j => simp [cellWeight]
  rw [poissonArray, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp_rw [Measure.pi_singleton, ENNReal.toReal_prod, ← measureReal_def, hentry, Finset.prod_mul_distrib]
  have hswap : (∏ j : Fin J, ∏ i : Fin n, if labels i = some j then (w j : ℝ) / (n : ℝ) else 1) =
      ∏ i : Fin n, ∏ j : Fin J, if labels i = some j then (w j : ℝ) / (n : ℝ) else 1 :=
    Finset.prod_comm
  rw [hswap]
  have hexp : (∏ j : Fin J, Real.exp (-(w j : ℝ) / (n : ℝ)) ^ n) =
      Real.exp (-(cumulative w J : ℝ)) := by
    simp_rw [← Real.exp_nat_mul]
    rw [← Real.exp_sum]
    congr 1
    have hterm (j : Fin J) : (n : ℝ) * (-(w j : ℝ) / (n : ℝ)) = -(w j : ℝ) := by
      field_simp [hn'.ne']
    simp only [hterm, Finset.sum_neg_distrib, cumulative, Nat.cast_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (w i : ℝ)) J]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hexp, hin, Finset.prod_div_distrib]
  rw [box_prob w hn, comparisonFactor]
  have he : 1 + (cumulative w J : ℝ) / (n : ℝ) = ((n : ℝ) + cumulative w J) / (n : ℝ) := by
    field_simp [hn'.ne']
  rw [he, div_pow]
  field_simp [hn'.ne', (denominator_pos w J hn).ne']

private def totals {J n : ℕ} (a : Fin J → Fin n → ℕ) (j : Fin J) : ℕ := ∑ i, a j i

private theorem poisson_zero : poissonMeasure 0 = Measure.dirac 0 := by
  ext s hs
  rw [poissonMeasure, Measure.sum_apply _ hs]
  simp only [Measure.smul_apply, smul_eq_mul, NNReal.coe_zero, neg_zero, Real.exp_zero, one_mul]
  rw [tsum_eq_single 0]
  · simp
  · intro u hu
    simp [zero_pow hu]

private theorem law_sum_poisson {ι : Type*} [Fintype ι] (r : ℝ≥0) :
    HasLaw (fun y : ι → ℕ => ∑ i, y i) (poissonMeasure ((Fintype.card ι : ℝ≥0) * r))
      (Measure.pi fun _ : ι => poissonMeasure r) := by
  classical
  let μ := Measure.pi fun _ : ι => poissonMeasure r
  have hmeas (i : ι) : Measurable (fun x : ι → ℕ => x i) := measurable_pi_apply i
  have hInd : iIndepFun (fun i (x : ι → ℕ) => x i) μ :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hX (i : ι) : HasLaw (fun x : ι → ℕ => x i) (poissonMeasure r) μ :=
    ⟨(hmeas i).aemeasurable, (measurePreserving_eval (μ := fun _ => poissonMeasure r) i).map_eq⟩
  have hLaw (s : Finset ι) : HasLaw (∑ i ∈ s, fun x : ι → ℕ => x i)
      (poissonMeasure ((s.card : ℝ≥0) * r)) μ := by
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, poisson_zero]
      exact ⟨aemeasurable_const, by rw [show (0 : (ι → ℕ) → ℕ) = fun _ => 0 by rfl,
        Measure.map_const, measure_univ, one_smul]⟩
    | insert i s hi IH =>
      have h := (hInd.indepFun_finsetSum_of_notMem hmeas hi).hasLaw_add_poissonMeasure IH (hX i)
      rw [Finset.sum_insert hi, add_comm, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      exact h
  have heq : (∑ i : ι, fun x : ι → ℕ => x i) = (fun y => ∑ i, y i) := by
    funext y
    rw [Finset.sum_apply]
  simpa only [heq, Finset.card_univ, μ] using hLaw Finset.univ

private theorem totals_law (w : ℕ → ℕ) {J n : ℕ} (hn : 0 < n) :
    (poissonArray w J n).map totals = Measure.pi (fun j : Fin J => poisson (w j)) := by
  have hc (j : Fin J) : HasLaw (fun y : Fin n → ℕ => ∑ i, y i) (poisson (w j))
      (Measure.pi fun _ : Fin n => poissonMeasure (rate w n j)) := by
    have h : (n : ℝ≥0) * rate w n j = (w j : ℝ≥0) := by
      unfold rate
      rw [mul_div_cancel₀ _ (by positivity : (n : ℝ≥0) ≠ 0)]
    simpa only [Fintype.card_fin, h, poisson] using law_sum_poisson (ι := Fin n) (rate w n j)
  unfold poissonArray
  change (Measure.pi _).map (fun a j => (fun y : Fin n → ℕ => ∑ i, y i) (a j)) = _
  rw [Measure.pi_map_pi (fun j => (hc j).aemeasurable)]
  congr 1
  funext j
  exact (hc j).map_eq

private theorem probability_comparison (w : ℕ → ℕ) {J n : ℕ} (hJ : 0 < J) (hn : 0 < n)
    (A : Set (Fin n → ℝ)) (E : Set (Fin J → ℕ))
    (hA : ∀ labels x, x ∈ A → x ∈ labelBox w J n labels → totals (encodeLabels labels) ∈ E) :
    comparisonFactor w J n * (uniformSample n).real A ≤ (Measure.pi (fun j : Fin J => poisson (w j))).real E := by
  classical
  letI := sample_prob n
  letI := array_prob w J n
  let S : Finset (Fin n → Option (Fin J)) := Finset.univ.filter
    (fun labels => totals (encodeLabels labels) ∈ E)
  have hS : A ⊆ ⋃ labels ∈ S, labelBox w J n labels := by
    intro x hx
    choose labels hlabels using fun i : Fin n => cell_cover w (n := n) hJ (x i)
    have hbox : x ∈ labelBox w J n labels := Set.mem_univ_pi.mpr hlabels
    exact mem_iUnion.mpr ⟨labels, mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA labels x hx hbox⟩, hbox⟩⟩
  have hDis : Pairwise (fun a b : Fin n → Option (Fin J) =>
      Disjoint ({encodeLabels a} : Set (Fin J → Fin n → ℕ)) {encodeLabels b}) :=
    fun _ _ h => disjoint_singleton.mpr fun he => h (encode_injective J n he)
  have hP : (⋃ labels ∈ S, {encodeLabels labels}) ⊆ totals ⁻¹' E := by
    intro a ha
    obtain ⟨l, hl⟩ := mem_iUnion.mp ha
    obtain ⟨hlS, rfl⟩ := mem_iUnion.mp hl
    exact (Finset.mem_filter.mp hlS).2
  have hfac : 0 ≤ comparisonFactor w J n := by unfold comparisonFactor; positivity
  calc
    _ ≤ comparisonFactor w J n * (uniformSample n).real (⋃ labels ∈ S, labelBox w J n labels) :=
      mul_le_mul_of_nonneg_left (measureReal_mono hS (measure_ne_top (uniformSample n) _)) hfac
    _ = ∑ labels ∈ S, comparisonFactor w J n * (uniformSample n).real (labelBox w J n labels) := by
      rw [measureReal_biUnion_finset (fun _ _ _ _ h => box_pairwise w J n h)
        (fun l _ => box_measurable w J n l) (fun _ _ => measure_ne_top (uniformSample n) _),
        Finset.mul_sum]
    _ = (poissonArray w J n).real (⋃ labels ∈ S, {encodeLabels labels}) := by
      simp_rw [← array_atom w hn]
      rw [measureReal_biUnion_finset (μ := poissonArray w J n) (s := S)
        (fun _ _ _ _ h => hDis h) (fun _ _ => measurableSet_singleton _)
        (fun _ _ => measure_ne_top (poissonArray w J n) _)]
    _ ≤ (poissonArray w J n).real (totals ⁻¹' E) :=
      measureReal_mono hP (measure_ne_top (poissonArray w J n) _)
    _ = _ := by
      rw [← totals_law w hn, measureReal_def, measureReal_def,
        Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]

private theorem count_prefix (w : ℕ → ℕ) {J n : ℕ} {x : Fin n → ℝ}
    {labels : Fin n → Option (Fin J)} (h : x ∈ labelBox w J n labels) (j : Fin J) :
    countLE x (cut w J n ((j : ℕ) + 1)) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin J => l ≤ j), totals (encodeLabels labels) l := by
  classical
  have hsum : countLE x (cut w J n ((j : ℕ) + 1)) =
      ∑ i, if x i ≤ cut w J n ((j : ℕ) + 1) then (1 : ℕ) else 0 := by
    unfold countLE
    simpa only [Nat.cast_id] using
      (Finset.sum_boole (R := ℕ) (fun i => x i ≤ cut w J n ((j : ℕ) + 1)) Finset.univ).symm
  rw [hsum]
  change (∑ i, if x i ≤ cut w J n ((j : ℕ) + 1) then (1 : ℕ) else 0) =
    ∑ l ∈ Finset.univ.filter (fun l : Fin J => l ≤ j), ∑ i, encodeLabels labels l i
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hi := Set.mem_univ_pi.mp h i
  cases hlabel : labels i with
  | none =>
    have hnone : x i ∈ cell w J n none := by rw [← hlabel]; exact hi
    change cut w J n J < x i at hnone
    have hgt : cut w J n ((j : ℕ) + 1) < x i :=
      (cut_mono w J n (Nat.succ_le_of_lt j.isLt)).trans_lt hnone
    simp [encodeLabels, hlabel, hgt.not_ge]
  | some r =>
    have hr := (mem_cell_some w J n r _).mp (hlabel ▸ hi)
    have heq : x i ≤ cut w J n ((j : ℕ) + 1) ↔ r ≤ j := by
      refine ⟨fun hx => ?_, fun hrj => hr.1.trans (cut_mono w J n (Nat.succ_le_succ hrj))⟩
      by_contra! hlt
      have h0 : (r : ℕ) ≠ 0 := by have hh : (j : ℕ) < r := hlt; omega
      have hlt' : (j : ℕ) + 1 ≤ r := Nat.succ_le_of_lt hlt
      exact (hr.2.resolve_left h0).not_ge (hx.trans (cut_mono w J n hlt'))
    simp [encodeLabels, hlabel, heq]

private theorem filter_prefix_sum {J : ℕ} (g : ℕ → ℕ) (j : Fin J) :
    (∑ l ∈ Finset.univ.filter (fun l : Fin J => l < j), g l) = cumulative g j := by
  classical
  rw [Finset.sum_filter]
  calc
    (∑ l : Fin J, if l < j then g l else 0) =
        ∑ k ∈ Finset.range J, if k < (j : ℕ) then g k else 0 := by
          simpa only [Fin.lt_def] using
            Fin.sum_univ_eq_sum_range (fun k : ℕ => if k < (j : ℕ) then g k else 0) J
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨And.right, fun h => ⟨h.trans j.isLt, h⟩⟩

private theorem prefix_le_one_plus_prev {J : ℕ} (v : Fin J → ℕ) (j : Fin J) :
    (∑ l ∈ Finset.univ.filter (fun l : Fin J => l ≤ j), v l) =
      (∑ l ∈ Finset.univ.filter (fun l : Fin J => l < j), v l) + v j := by
  classical
  have he : Finset.univ.filter (fun l : Fin J => l ≤ j) =
      insert j (Finset.univ.filter (fun l : Fin J => l < j)) := by
    ext l
    simp [le_iff_eq_or_lt]
  rw [he, Finset.sum_insert (by simp), add_comm]

private theorem poisson_tail (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    ∃ b : ℕ, (poisson k).real (Ioi b) < δ := by
  have h := (ENNReal.tendsto_toReal (by simp : (poisson k) univ ≠ ∞)).comp
    (tendsto_measure_Iic_atTop (poisson k))
  have h' : Tendsto (fun b : ℕ => (poisson k).real (Iic b)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, measureReal_def, measure_univ, ENNReal.toReal_one] using h
  obtain ⟨b, hb⟩ := (h'.eventually_const_lt (show 1 - δ < 1 by linarith)).exists
  refine ⟨b, ?_⟩
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  linarith

private def allocation (cap : ℕ → ℕ) (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => allocation cap L j + cap ((L + allocation cap L j) ^ 2)

private theorem allocation_eq (cap : ℕ → ℕ) (L : ℕ) (j : ℕ) :
    allocation cap L j = cumulative (fun i => cap ((L + allocation cap L i) ^ 2)) j := by
  induction j with
  | zero => simp [allocation, cumulative]
  | succ j ih =>
    rw [cumulative_succ, ← ih]
    rfl

private noncomputable def badCounts {J : ℕ} (bound cap : Fin J → ℕ) : Set (Fin J → ℕ) :=
  (univ.pi fun j => Ioi (bound j)) ∪ ⋃ j, (fun v : Fin J → ℕ => v j) ⁻¹' Ioi (cap j)

private theorem badCounts_bound (w : ℕ → ℕ) {J : ℕ} (lower cap : Fin J → ℕ)
    (c δ : ℝ)
    (hlower : ∀ j : Fin J, c ≤ (poisson (w j)).real (Iic (lower j)))
    (hcap : ∀ j : Fin J, (poisson (w j)).real (Ioi (cap j)) ≤ δ) :
    (Measure.pi (fun j : Fin J => poisson (w j))).real (badCounts lower cap) ≤
      (1 - c) ^ J + J * δ := by
  let μ := Measure.pi (fun j : Fin J => poisson (w j))
  let A : Set (Fin J → ℕ) := univ.pi fun j => Ioi (lower j)
  let B (j : Fin J) : Set (Fin J → ℕ) := (fun v : Fin J → ℕ => v j) ⁻¹' Ioi (cap j)
  have hA : μ.real A ≤ (1 - c) ^ J := by
    unfold A μ
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    rw [show (1 - c) ^ J = ∏ _j : Fin J, (1 - c) by simp]
    apply Finset.prod_le_prod
    · exact fun _ _ => ENNReal.toReal_nonneg
    · intro j _
      change (poisson (w j)).real (Ioi (lower j)) ≤ 1 - c
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
      linarith [hlower j]
  have hB (j : Fin J) : μ.real (B j) ≤ δ := by
    have h := measurePreserving_eval (μ := fun j : Fin J => poisson (w j)) j
    have heq : μ (B j) = poisson (w j) (Ioi (cap j)) :=
      h.measure_preimage (measurableSet_Ioi.nullMeasurableSet)
    exact (congrArg ENNReal.toReal heq).le.trans (hcap j)
  calc
    _ ≤ μ.real A + μ.real (⋃ j, B j) := measureReal_union_le _ _
    _ ≤ (1 - c) ^ J + ∑ _j : Fin J, δ := add_le_add hA
      ((measureReal_iUnion_fintype_le B).trans (Finset.sum_le_sum fun j _ => hB j))
    _ = _ := by simp [nsmul_eq_mul]

private theorem scaled_deviation {n k : ℕ} (hk : k ≤ n) :
    ((n : ℝ) + 1) * deviation n k ≤ Real.sqrt (k : ℝ) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hkR : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
  have hnonneg : 0 ≤ (n : ℝ) + 1 - (k : ℝ) := by linarith
  have h := Real.sq_sqrt (show 0 ≤ (k : ℝ) * ((n : ℝ) + 1 - (k : ℝ)) /
      (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) by positivity)
  change deviation n k ^ 2 = _ at h
  have h' : (((n : ℝ) + 1) * deviation n k) ^ 2 ≤ k := by
    rw [mul_pow, h]
    have heq : ((n : ℝ) + 1) ^ 2 * ((k : ℝ) * ((n : ℝ) + 1 - (k : ℝ)) /
        (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2))) =
      (k : ℝ) * (((n : ℝ) + 1 - (k : ℝ)) / ((n : ℝ) + 2)) := by
        field_simp
    rw [heq]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _)
      ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
  apply (sq_le_sq₀ (by unfold deviation; positivity) (Real.sqrt_nonneg _)).mp
  rwa [hs]

private theorem threshold_bound (t : ℝ) {n k : ℕ} (hk : k ≤ n) :
    ((n : ℝ) + 1) * threshold n k t ≤ k + |t| * Real.sqrt (k : ℝ) := by
  unfold threshold mean
  have hc : ((n : ℝ) + 1) ≠ 0 := by positivity
  have he : ((n : ℝ) + 1) * ((k : ℝ) / ((n : ℝ) + 1) + t * deviation n k) =
      k + t * (((n : ℝ) + 1) * deviation n k) := by field_simp [hc]
  rw [he]
  apply add_le_add_right
  calc
    _ ≤ |t| * (((n : ℝ) + 1) * deviation n k) :=
      mul_le_mul_of_nonneg_right (le_abs_self t) (by unfold deviation; positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (scaled_deviation hk) (abs_nonneg _)

private theorem cut_scaled_tendsto (w : ℕ → ℕ) (J j : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * cut w J n j) atTop (𝓝 (cumulative w j : ℝ)) := by
  have hD : Tendsto (fun n : ℕ => (n : ℝ) + cumulative w J) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ => (1 - (cumulative w J : ℝ)) /
      ((n : ℝ) + cumulative w J)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hD
  have hb : Tendsto (fun n : ℕ => (cumulative w j : ℝ) *
      (1 + (1 - (cumulative w J : ℝ)) / ((n : ℝ) + cumulative w J))) atTop (𝓝 (cumulative w j : ℝ)) := by
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [add_zero, mul_one] using (h1.add h0).const_mul (cumulative w j : ℝ)
  apply hb.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  unfold cut
  field_simp [(denominator_pos w J hn).ne']
  ring

private theorem count_mono {n : ℕ} (x : Fin n → ℝ) {a b : ℝ} (h : a ≤ b) :
    countLE x a ≤ countLE x b := by
  classical
  unfold countLE
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi, hia⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi, hia.trans h⟩

private theorem upper_tends (y : ℝ) : Tendsto (fun n : ℕ => upperCDF n y) atTop (𝓝 0) := by
  classical
  apply tendsto_order.2
  refine ⟨fun a ha => Filter.Eventually.of_forall (fun _ => ha.trans_le measureReal_nonneg), ?_⟩
  intro ε hε
  obtain ⟨D : ℕ, hD⟩ := exists_nat_gt |y|
  let L := D + 3
  let c : ℝ := Real.exp (-1 - (((D + 1) + 1 : ℕ) : ℝ) ^ 2)
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c ≤ 1 := by
    dsimp only [c]
    apply Real.exp_le_one_iff.mpr
    nlinarith [sq_nonneg (((D + 1) + 1 : ℕ) : ℝ)]
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hc1) (by linarith : 1 - c < 1)
  obtain ⟨J, hJ, hJpow⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hp.eventually_lt_const (show 0 < ε / 4 by positivity))).exists
  let δ : ℝ := ε / (4 * ((J : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδJ : (J : ℝ) * δ < ε / 4 := by
    change (J : ℝ) * (ε / (4 * ((J : ℝ) + 1))) < ε / 4
    calc
      _ = (ε / 4) * ((J : ℝ) / ((J : ℝ) + 1)) := by
        field_simp
      _ < _ := mul_lt_of_lt_one_right (by positivity)
        ((div_lt_one (by positivity)).mpr (by linarith))
  let cap (k : ℕ) := (poisson_tail δ hδ k).choose
  have hcap (k : ℕ) : (poisson k).real (Ioi (cap k)) < δ := (poisson_tail δ hδ k).choose_spec
  let m (j : ℕ) := L + allocation cap L j
  let w (j : ℕ) := (m j) ^ 2
  let k (j : ℕ) := w j - D * m j
  let bound (j : Fin J) := w j - (D + 1) * m j
  have hlarge (j : ℕ) : D + 2 < m j := by dsimp [m, L]; omega
  have hlarge' (j : ℕ) : (D + 1) * m j < w j := by
    dsimp [w]
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by have := hlarge j; omega) (by have := hlarge j; omega)
  have hkpos (j : ℕ) : 0 < k j := by
    have h := hlarge' j
    rw [Nat.add_mul, one_mul] at h
    dsimp [k]
    omega
  have hkBound (j : ℕ) : D * m j ≤ w j := by
    have h := hlarge' j
    rw [Nat.add_mul, one_mul] at h
    omega
  have hlow (j : Fin J) : c ≤ (poisson (w j)).real (Iic (bound j)) :=
    poisson_lower_bound (D + 1) (m j) (hlarge j)
  have hB := badCounts_bound w bound (fun j => cap (w j)) c δ
    hlow (fun j => (hcap (w j)).le)
  have hB' : (Measure.pi (fun j : Fin J => poisson (w j))).real
      (badCounts bound (fun j => cap (w j))) < ε / 2 := by
    linarith [hB, hJpow, hδJ]
  have hgap (j : Fin J) : (k j : ℝ) + |y| * (m j : ℝ) < (cumulative w ((j : ℕ) + 1) : ℝ) := by
    have hjpos : 0 < (m j : ℝ) := Nat.cast_pos.mpr (by have := hlarge j; omega)
    have hmul := mul_lt_mul_of_pos_right hD hjpos
    have hsum : (k j : ℝ) + (D : ℝ) * (m j : ℝ) = (w j : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (hkBound j)
    calc
      _ < (k j : ℝ) + (D : ℝ) * (m j : ℝ) := add_lt_add_of_le_of_lt le_rfl hmul
      _ = (w j : ℝ) := hsum
      _ ≤ _ := Nat.cast_le.mpr (by rw [cumulative_succ]; exact Nat.le_add_left _ _)
  have hevent : ∀ᶠ n : ℕ in atTop, ∀ j : Fin J, k j ≤ n ∧
      threshold n (k j) y < cut w J n ((j : ℕ) + 1) := by
    apply Filter.eventually_all.mpr
    intro j
    have htime := (cut_scaled_tendsto w J ((j : ℕ) + 1)).eventually_const_lt (hgap j)
    filter_upwards [eventually_ge_atTop (k j), htime] with n hn htime
    refine ⟨hn, ?_⟩
    have hS : Real.sqrt (k j : ℝ) ≤ (m j : ℝ) := by
      have hkw : (k j : ℝ) ≤ (w j : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      have hr := Real.sqrt_le_sqrt hkw
      simpa only [w, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)] using hr
    have hT := (threshold_bound y hn).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hS (abs_nonneg y)) _)
    exact lt_of_mul_lt_mul_left (hT.trans_lt htime) (by positivity)
  have hComparison := (comparison_tendsto w J).eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hevent, hComparison] with n hn hevent hF
  let A : Set (Fin n → ℝ) := {x | ∀ j : Fin n,
    (j : ℕ) + 1 ≤ countLE x (threshold n ((j : ℕ) + 1) y)}
  have hx (labels : Fin n → Option (Fin J)) (x : Fin n → ℝ)
      (hx : x ∈ A) (hbox : x ∈ labelBox w J n labels) :
      totals (encodeLabels labels) ∈ badCounts bound (fun j => cap (w j)) := by
    by_contra hb
    have hgood (j : Fin J) : totals (encodeLabels labels) j ≤ cap (w j) := by
      apply not_lt.mp
      intro h
      exact hb (Or.inr (mem_iUnion.mpr ⟨j, h⟩))
    have hlowExists : ∃ j : Fin J, totals (encodeLabels labels) j ≤ bound j := by
      by_contra! h
      exact hb (Or.inl (Set.mem_univ_pi.mpr h))
    obtain ⟨j, hj⟩ := hlowExists
    have hPrev : (∑ i ∈ Finset.univ.filter (fun i : Fin J => i < j),
        totals (encodeLabels labels) i) ≤ allocation cap L j := by
      calc
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin J => i < j), cap (w i) :=
          Finset.sum_le_sum (fun i _ => hgood i)
        _ = _ := by rw [filter_prefix_sum (fun i => cap (w i)), allocation_eq cap L j]
    have hCount : countLE x (cut w J n ((j : ℕ) + 1)) < k j := by
      rw [count_prefix w hbox j, prefix_le_one_plus_prev]
      apply lt_of_le_of_lt (Nat.add_le_add hPrev hj)
      have h := hlarge' j
      dsimp only [bound, k]
      rw [Nat.add_mul, one_mul] at h ⊢
      have hh : L + allocation cap L j = m j := rfl
      have hL : 0 < L := by dsimp [L]; omega
      omega
    let j' : Fin n := ⟨k j - 1, by have := (hevent j).1; have := hkpos j; omega⟩
    have hr : (j' : ℕ) + 1 = k j := by dsimp [j']; have := hkpos j; omega
    have hs := hx j'
    rw [hr] at hs
    exact hCount.not_ge (hs.trans (count_mono x (hevent j).2.le))
  have hcmp := probability_comparison w hJ hn A (badCounts bound (fun j => cap (w j))) hx
  have hscale := mul_le_mul_of_nonneg_right hF.le (show 0 ≤ (uniformSample n).real A from measureReal_nonneg)
  change (uniformSample n).real A < ε
  linarith [hcmp, hB', hscale]

private def reflect {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ := 1 - x i

private theorem reflect_preserves (n : ℕ) :
    MeasurePreserving (reflect (n := n)) (uniformSample n) (uniformSample n) := by
  let g (x : ℝ) := 1 - x
  have hm : Measurable g := by unfold g; fun_prop
  have hp : MeasurePreserving g volume volume := (volume : Measure ℝ).measurePreserving_sub_left 1
  have hpre : g ⁻¹' Icc (0 : ℝ) 1 = Icc 0 1 := by
    ext x
    simp only [mem_preimage, mem_Icc, g]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hmap : (volume.restrict (Icc (0 : ℝ) 1)).map g = volume.restrict (Icc 0 1) := by
    ext s hs
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs,
      ← hpre, ← preimage_inter, hp.measure_preimage (hs.inter measurableSet_Icc).nullMeasurableSet,
      hpre]
  refine ⟨measurable_pi_lambda _ (fun i => hm.comp (measurable_pi_apply i)), ?_⟩
  change (Measure.pi _).map (fun x (i : Fin n) => g (x i)) = Measure.pi _
  rw [Measure.pi_map_pi (fun _ => hm.aemeasurable)]
  simp only [hmap]

private theorem count_reflect {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    n ≤ countLE x a + countLE (reflect x) (1 - a) := by
  classical
  let P := Finset.univ.filter (fun i : Fin n => x i ≤ a)
  let Q := Finset.univ.filter (fun i : Fin n => reflect x i ≤ 1 - a)
  have hU : P ∪ Q = Finset.univ := by
    ext i
    simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases le_total (x i) a with h | h
    · exact Or.inl h
    · exact Or.inr (by unfold reflect; linarith)
  change n ≤ P.card + Q.card
  have h := Finset.card_union_le P Q
  simpa only [hU, Finset.card_univ, Fintype.card_fin] using h

private theorem threshold_reflect {n k : ℕ} (hk : k ≤ n) (z : ℝ) :
    threshold n (n + 1 - k) (-z) = 1 - threshold n k z := by
  have hcast : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hdev : deviation n (n + 1 - k) = deviation n k := by
    unfold deviation
    rw [hcast]
    congr 1
    ring
  unfold threshold mean
  rw [hdev, hcast]
  field_simp
  ring

private theorem count_measurable (n : ℕ) (a : ℝ) :
    Measurable (fun x : Fin n → ℝ => countLE x a) := by
  classical
  have heq : (fun x : Fin n → ℝ => countLE x a) = fun x => ∑ i, if x i ≤ a then (1 : ℕ) else 0 := by
    funext x
    unfold countLE
    simpa only [Nat.cast_id] using (Finset.sum_boole (R := ℕ) (fun i => x i ≤ a) Finset.univ).symm
  rw [heq]
  exact Finset.measurable_sum _ (fun i _ =>
    Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const)

private theorem lower_tends (z : ℝ) : Tendsto (fun n : ℕ => lowerCDF n z) atTop (𝓝 1) := by
  have hB (n : ℕ) : 1 - upperCDF n (-z) ≤ lowerCDF n z := by
    letI := sample_prob n
    let A : Set (Fin n → ℝ) := {x | ∃ k : Fin n,
      (k : ℕ) + 1 ≤ countLE x (threshold n ((k : ℕ) + 1) z)}
    let B : Set (Fin n → ℝ) := {x | ∀ k : Fin n,
      (k : ℕ) + 1 ≤ countLE x (threshold n ((k : ℕ) + 1) (-z))}
    have measurableRank (k : Fin n) (t : ℝ) :
        MeasurableSet {x : Fin n → ℝ | (k : ℕ) + 1 ≤ countLE x (threshold n ((k : ℕ) + 1) t)} :=
      (count_measurable n _) measurableSet_Ici
    have hAm : MeasurableSet A := by
      have heq : A = ⋃ k : Fin n, {x : Fin n → ℝ |
          (k : ℕ) + 1 ≤ countLE x (threshold n ((k : ℕ) + 1) z)} := by
        ext x
        simp [A]
      rw [heq]
      exact MeasurableSet.iUnion (fun k => measurableRank k z)
    have hBm : MeasurableSet B := by
      have heq : B = ⋂ k : Fin n, {x : Fin n → ℝ |
          (k : ℕ) + 1 ≤ countLE x (threshold n ((k : ℕ) + 1) (-z))} := by
        ext x
        simp [B]
      rw [heq]
      exact MeasurableSet.iInter (fun k => measurableRank k (-z))
    have hSub : Aᶜ ⊆ reflect ⁻¹' B := by
      intro x hx k
      let j : Fin n := ⟨n - ((k : ℕ) + 1), by have := k.isLt; omega⟩
      have hj : (j : ℕ) + 1 ≤ n := Nat.succ_le_of_lt j.isLt
      have hsum : n + 1 - ((j : ℕ) + 1) = (k : ℕ) + 1 := by
        dsimp [j]
        have := k.isLt
        omega
      have hh : countLE x (threshold n ((j : ℕ) + 1) z) < (j : ℕ) + 1 := by
        apply not_le.mp
        intro H
        exact hx ⟨j, H⟩
      have hN := count_reflect x (threshold n ((j : ℕ) + 1) z)
      rw [← threshold_reflect hj z, hsum] at hN
      change (k : ℕ) + 1 ≤ countLE (reflect x) (threshold n ((k : ℕ) + 1) (-z))
      dsimp [j] at hh hN
      have := k.isLt
      omega
    have hF : (uniformSample n).real (reflect ⁻¹' B) = (uniformSample n).real B :=
      congrArg ENNReal.toReal ((reflect_preserves n).measure_preimage hBm.nullMeasurableSet)
    have h := measureReal_mono (μ := uniformSample n) hSub
    rw [probReal_compl_eq_one_sub hAm, hF] at h
    change 1 - (uniformSample n).real B ≤ (uniformSample n).real A
    linarith
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [(upper_tends (-z)).eventually_lt_const (show 0 < 1 - a by linarith)] with n hn
    linarith [hB n]
  · intro b hb
    refine Filter.Eventually.of_forall fun n => ?_
    letI := sample_prob n
    apply lt_of_le_of_lt _ hb
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

end OMA.X_mo_453969

open OMA.S_mo_453969 OMA.X_mo_453969 in
theorem OMA.solution : type_of% @OMA.S_mo_453969.main := by
  intro y z
  exact ⟨upper_tends y, lower_tends z⟩
