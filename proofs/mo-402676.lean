import OMAStatements.S_mo_402676
import Mathlib

open OMA.S_mo_402676 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_402676.main := by
  intro n k q _ _ hq μ X m ε
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  -- pairwise distances are Lipschitz
  have D (x y : Sample n) (i j : Fin n) :
      dist (point x i) (point x j) ≤ dist (point y i) (point y j) + 2 * Real.sqrt 2 * dist x y := by
    have h := dist_triangle4 (point x i) (point y i) (point y j) (point x j)
    have g (x y : Sample n) (i : Fin n) : dist (point x i) (point y i) ≤ Real.sqrt 2 * dist x y := by
      rw [dist_eq_norm]
      refine (Complex.norm_le_sqrt_two_mul_max _).trans ?_
      gcongr
      exact max_le (dist_le_pi_dist x y (i,0)) (dist_le_pi_dist x y (i,1))
    have h1 := g x y i
    have h2 := g y x j
    rw [dist_comm y x] at h2
    linarith
  -- order statistics are Lipschitz
  have U (x y : Sample n) (t : ℝ) (ht : k < ((pairIndices n).filter (fun p => dist (point y p.1) (point y p.2) ≤ t)).card) :
      k < ((pairIndices n).filter (fun p => dist (point x p.1) (point x p.2) ≤ t + 2 * Real.sqrt 2 * dist x y)).card := by
    refine ht.trans_le (Finset.card_le_card fun p hp => ?_)
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, (D x y p.1 p.2).trans (by linarith [hp.2])⟩
  have L (x y : Sample n) : X x ≤ X y + 2 * Real.sqrt 2 * dist x y := by
    unfold X distanceOrder kth
    rcases Set.eq_empty_or_nonempty {t : ℝ | k < ((pairIndices n).filter (fun p => dist (point y p.1) (point y p.2) ≤ t)).card} with h | h
    · have h' : {t : ℝ | k < ((pairIndices n).filter (fun p => dist (point x p.1) (point x p.2) ≤ t)).card} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem] at h ⊢
        exact fun t ht => h _ (U y x t ht)
      rw [h, h']
      simp
    · rw [← sub_le_iff_le_add]
      refine le_csInf h fun t ht => ?_
      rw [sub_le_iff_le_add]
      refine csInf_le ⟨0, fun s hs => ?_⟩ (U x y t ht)
      obtain ⟨p, hp⟩ := Finset.card_pos.1 ((Nat.zero_le _).trans_lt hs)
      exact dist_nonneg.trans (Finset.mem_filter.1 hp).2
  -- cells are small
  have C (x : Sample n) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) : dist x (centers (encode q hq x)) ≤ 1 / (2*q) := by
    refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
    obtain ⟨h0, h1⟩ := hx i
    have f1 := Nat.floor_le (mul_nonneg hq'.le h0)
    have f2 := Nat.lt_floor_add_one (q * x i)
    have f3 : q * x i ≤ q := mul_le_of_le_one_right hq'.le h1
    have f4 : ((min (q-1) ⌊q * x i⌋₊ : ℕ) : ℝ) ≤ q * x i ∧ q * x i ≤ (min (q-1) ⌊q * x i⌋₊ : ℕ) + 1 := by
      rcases le_total (q-1) ⌊q * x i⌋₊ with h | h
      · rw [min_eq_left h]
        have : ((q-1:ℕ):ℝ) ≤ ⌊q * x i⌋₊ := by exact_mod_cast h
        push_cast [Nat.cast_sub (Nat.succ_le_of_lt hq)] at this ⊢
        constructor <;> linarith
      · rw [min_eq_right h]
        exact ⟨f1, f2.le⟩
    rw [Real.dist_eq]
    simp only [centers, encode, gridIndex]
    rw [show x i - (((min (q-1) ⌊q * x i⌋₊ : ℕ) : ℝ) + 1/2)/q = (q * x i - ((min (q-1) ⌊q * x i⌋₊ : ℕ) : ℝ) - 1/2)/q by field_simp; ring,
      abs_div, abs_of_pos hq', show (1:ℝ)/(2*q) = (1/2)/q by field_simp]
    gcongr
    rw [abs_le]
    constructor <;> linarith [f4.1, f4.2]
  have hx (x : Sample n) : x ∈ Set.Icc (0 : Sample n) 1 ↔ ∀ i, x i ∈ Set.Icc (0:ℝ) 1 := by
    simp [Pi.le_def, forall_and]
  have E (x : Sample n) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) : |X x - X (centers (encode q hq x))| ≤ ε := by
    have h := C x hx
    have h2 : 2 * Real.sqrt 2 * dist x (centers (encode q hq x)) ≤ ε := by
      calc _ ≤ 2 * Real.sqrt 2 * (1/(2*q)) := by gcongr
        _ = ε := by simp only [ε]; field_simp
    rw [abs_sub_le_iff]
    have l1 := L x (centers (encode q hq x))
    have l2 := L (centers (encode q hq x)) x
    rw [dist_comm] at l2
    constructor <;> linarith
  have hμ : μ = volume.restrict (Set.Icc (0 : Sample n) 1) := by
    simp only [μ, cube]
    rw [← Measure.restrict_pi_pi, Set.pi_univ_Icc]
    rfl
  have hP : IsProbabilityMeasure μ := by
    rw [hμ]; exact ⟨by simp [Real.volume_Icc_pi]⟩
  have hae : ∀ᵐ x ∂μ, ∀ i, x i ∈ Set.Icc (0:ℝ) 1 := by
    rw [hμ]; filter_upwards [ae_restrict_mem measurableSet_Icc] with x h using (hx x).1 h
  have hcont : Continuous X := (LipschitzWith.of_le_add_mul (2 * NNReal.sqrt 2) (by simpa using L)).continuous
  have hint : Integrable X μ := by rw [hμ]; exact hcont.integrableOn_Icc
  have hmeas1 : Measurable (gridIndex q hq) :=
    Monotone.measurable fun a b h => min_le_min_left _ (Nat.floor_mono (by gcongr))
  have hmeas : Measurable (encode (n := n) q hq) :=
    measurable_pi_lambda _ fun i => hmeas1.comp (measurable_pi_apply i)
  let ν := μ.map (encode q hq)
  have hν : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  have hcard : (Fintype.card (Grid n q) : ℝ) = (q:ℝ) ^ (Fintype.card (Coordinates n)) := by
    simp
  have hle (a : Grid n q) : ν.real {a} ≤ (Fintype.card (Grid n q) : ℝ)⁻¹ := by
    have hsub : encode q hq ⁻¹' {a} ∩ Set.Icc (0 : Sample n) 1 ⊆ Metric.closedBall (centers a) (1/(2*q)) := by
      rintro x ⟨rfl, h⟩
      exact C x ((hx x).1 h)
    have hv : ν {a} ≤ ENNReal.ofReal ((2 * (1/(2*q))) ^ Fintype.card (Coordinates n)) := by
      rw [← Real.volume_pi_closedBall _ (by positivity), Measure.map_apply hmeas (by measurability), hμ,
        Measure.restrict_apply (hmeas (by measurability))]
      exact measure_mono hsub
    rw [hcard, measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hv.trans_eq ?_)
    congr 1
    rw [← inv_pow]
    congr 1
    field_simp
  have hne : Nonempty (Grid n q) := ⟨fun _ => ⟨0, hq⟩⟩
  have heq (a : Grid n q) : ν.real {a} = (Fintype.card (Grid n q) : ℝ)⁻¹ := by
    refine (Finset.sum_eq_sum_iff_of_le fun a _ => hle a).1 ?_ a (Finset.mem_univ a)
    rw [sum_measureReal_singleton]
    simp [hq'.ne']
  have hmean : ∫ x, X (centers (encode q hq x)) ∂μ = gridMean n k q := by
    rw [← integral_map (f := fun a => X (centers a)) hmeas.aemeasurable (by fun_prop), integral_fintype .of_finite]
    change ∑ a, ν.real {a} • X (centers a) = _
    simp only [heq, gridMean, ← Finset.smul_sum, X]
    rw [smul_eq_mul, div_eq_inv_mul]
  have heq' (a : Grid n q) : ν {a} = (Fintype.card (Grid n q) : ENNReal)⁻¹ := by
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp [hq.ne']), ENNReal.toReal_inv]
    exact heq a
  have htail (t : ℝ) : gridTail n k q t = μ {x | t ≤ |X (centers (encode q hq x)) - gridMean n k q|} := by
    have h := Measure.map_apply (μ := μ) hmeas (s := {a | t ≤ |X (centers a) - gridMean n k q|}) .of_discrete
    change _ = μ {x | t ≤ |X (centers (encode q hq x)) - gridMean n k q|} at h
    rw [← h]
    have h2 : {a : Grid n q | t ≤ |X (centers a) - gridMean n k q|} = (Finset.univ.filter fun a : Grid n q => t ≤ |X (centers a) - gridMean n k q| : Finset _) := by
      simp
    rw [h2, ← sum_measure_singleton, Finset.sum_congr rfl fun a _ => heq' a, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    rfl
  have hint2 : Integrable (fun x => X (centers (encode q hq x))) μ :=
    (Integrable.of_finite (f := fun a => X (centers a))).comp_measurable hmeas
  have hm : |m - gridMean n k q| ≤ ε := by
    rw [← hmean]
    change |∫ x, X x ∂μ - ∫ x, X (centers (encode q hq x)) ∂μ| ≤ ε
    rw [← integral_sub hint hint2]
    have h := norm_integral_le_of_norm_le_const (f := fun x => X x - X (centers (encode q hq x))) (hae.mono E)
    simpa using h
  refine ⟨E, hm, fun t => ⟨?_, ?_⟩⟩
  · rw [htail]
    refine measure_mono_ae ?_
    filter_upwards [hae] with x h ht
    have := E x h
    change t ≤ |X x - m|
    change _ ≤ |X (centers (encode q hq x)) - gridMean n k q| at ht
    rw [abs_le] at *
    rw [le_abs] at *
    cases ht
    · left; linarith
    · right; linarith
  · rw [htail]
    refine measure_mono_ae ?_
    filter_upwards [hae] with x h ht
    have := E x h
    change t - 2 * ε ≤ |X (centers (encode q hq x)) - gridMean n k q|
    change _ ≤ |X x - m| at ht
    rw [abs_le] at *
    rw [le_abs] at *
    cases ht
    · left; linarith
    · right; linarith
