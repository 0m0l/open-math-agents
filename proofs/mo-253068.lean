import OMAStatements.S_mo_253068

open MeasureTheory ProbabilityTheory Set Filter

namespace OMA.Aux

noncomputable def φ : ℝ → ℝ := gaussianPDFReal 0 1

lemma φ_eq (x : ℝ) : φ x = (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [φ, gaussianPDFReal_def]

lemma φ_cont : Continuous φ := by
  rw [show φ = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) from funext φ_eq]
  fun_prop

lemma φ_int : Integrable φ := integrable_gaussianPDFReal 0 1

lemma φ_nonneg (x : ℝ) : 0 ≤ φ x := gaussianPDFReal_nonneg 0 1 x

lemma φ_shift (z c : ℝ) (hz : 0 ≤ z ^ 2 + c) :
    φ (√(z ^ 2 + c)) = φ z * Real.exp (-c / 2) := by
  rw [φ_eq, φ_eq, Real.sq_sqrt hz, mul_assoc, ← Real.exp_add]
  congr 2; ring

lemma ratio_int (a c : ℝ) (ha : 1 ≤ a) (hc : 0 ≤ c) :
    Real.exp (-c / 2) / (1 + c) * ∫ x in Ioi a, φ x ≤ ∫ x in Ioi (√(a ^ 2 + c)), φ x := by
  have hpos : ∀ x : ℝ, 0 < x → 0 < √(x ^ 2 + c) := fun x hx => Real.sqrt_pos.2 (by positivity)
  have hint : IntegrableOn (fun x ↦ (φ ∘ fun z ↦ √(z ^ 2 + c)) x * (x / √(x ^ 2 + c))) (Ici a) := by
    refine Integrable.mono' φ_int.integrableOn ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ici
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le one_pos (le_trans ha hx)
      refine ContinuousAt.continuousWithinAt ?_
      have : ContinuousAt (fun z : ℝ => √(z ^ 2 + c)) x := by fun_prop
      exact (φ_cont.continuousAt.comp this).mul (continuousAt_id.div this (hpos x hx0).ne')
    · refine ae_restrict_of_forall_mem measurableSet_Ici ?_
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le one_pos (le_trans ha hx)
      simp only [Function.comp, φ_shift x c (by positivity)]
      have h1 : x / √(x ^ 2 + c) ≤ 1 := by
        rw [div_le_one (hpos x hx0)]
        exact Real.le_sqrt_of_sq_le (by linarith)
      have h2 : Real.exp (-c / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h3 : 0 ≤ x / √(x ^ 2 + c) := div_nonneg hx0.le (Real.sqrt_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (by have := φ_nonneg x; positivity)]
      have := φ_nonneg x
      calc φ x * Real.exp (-c / 2) * (x / √(x ^ 2 + c)) ≤ φ x * 1 * 1 := by gcongr
        _ = φ x := by ring
  have hcv := integral_comp_mul_deriv_Ioi (f := fun z => √(z ^ 2 + c))
    (f' := fun z => z / √(z ^ 2 + c)) (g := φ) (a := a) (by fun_prop)
    (by
      refine tendsto_atTop_mono (fun z => ?_) tendsto_id
      exact le_trans (le_abs_self z) (Real.abs_le_sqrt (by linarith)))
    (by
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le one_pos (le_trans ha (le_of_lt hx))
      have h := (((hasDerivAt_id x).pow 2).add_const c).sqrt (by simp; positivity)
      refine (h.congr_deriv ?_).hasDerivWithinAt
      have := (hpos x hx0).ne'
      simp; field_simp)
    φ_cont.continuousOn φ_int.integrableOn hint
  rw [← hcv, ← integral_const_mul]
  refine setIntegral_mono_on (φ_int.integrableOn.const_mul _) (hint.mono_set Ioi_subset_Ici_self)
    measurableSet_Ioi ?_
  intro x hx
  have hx1 : 1 ≤ x := le_trans ha (le_of_lt hx)
  have hx0 : 0 < x := by linarith
  simp only [Function.comp, φ_shift x c (by positivity)]
  have hk : 1 / (1 + c) ≤ x / √(x ^ 2 + c) := by
    rw [div_le_div_iff₀ (by linarith) (hpos x hx0), one_mul]
    rw [Real.sqrt_le_left (by positivity)]
    have hx2 : 1 ≤ x ^ 2 := by nlinarith
    nlinarith [mul_nonneg hc (sq_nonneg x), mul_nonneg (mul_nonneg hc hc) (sq_nonneg x)]
  have := φ_nonneg x
  have := Real.exp_pos (-c / 2)
  calc Real.exp (-c / 2) / (1 + c) * φ x = φ x * Real.exp (-c / 2) * (1 / (1 + c)) := by ring
    _ ≤ _ := by gcongr


noncomputable abbrev G : Measure ℝ := gaussianReal 0 1

noncomputable def H (u : ℝ) : ℝ := G.real (Ioi u)

lemma H_eq (u : ℝ) : H u = ∫ x in Ioi u, φ x := by
  rw [H, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi (fun x _ => gaussianPDFReal_nonneg 0 1 x))]
  rfl

lemma H_ratio (t c : ℝ) (ht : 1 ≤ t) (hc : 0 ≤ c) :
    Real.exp (-c / 2) / (1 + c) * H (√t) ≤ H (√(t + c)) := by
  have h1 : 1 ≤ √t := by rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt ht
  have := ratio_int (√t) c h1 hc
  rwa [Real.sq_sqrt (by linarith), ← H_eq, ← H_eq] at this

lemma H_pos : 0 < H 1 := by
  rw [H_eq, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (fun x => φ_nonneg x)) φ_int.integrableOn]
  have : Function.support φ = univ := by
    ext x; simp only [Function.mem_support, mem_univ, iff_true]
    exact (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  rw [this, univ_inter, Real.volume_Ioi]; simp

lemma H_chernoff (u : ℝ) (hu : 0 ≤ u) : H u ≤ Real.exp (-u ^ 2 / 2) := by
  have hint : Integrable (fun ω => Real.exp (u * id ω)) G := by
    have := integrableExpSet_id_gaussianReal (μ := 0) (v := 1) ▸ mem_univ u
    exact this
  have h := measure_ge_le_exp_mul_mgf (X := id) (μ := G) u hu hint
  rw [mgf_id_gaussianReal] at h
  calc H u ≤ G.real {ω | u ≤ id ω} := by
        refine measureReal_mono (fun x hx => ?_)
        exact le_of_lt (mem_Ioi.1 hx)
    _ ≤ _ := h
    _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring

lemma H_symm (u : ℝ) : G.real (Iio (-u)) = H u := by
  have hm : G.map (fun x => -x) = G := by
    rw [G, gaussianReal_map_neg, neg_zero]
  rw [H, ← hm, measureReal_def, measureReal_def, Measure.map_apply measurable_neg measurableSet_Ioi]
  congr 2
  ext x; simp

lemma sq_le_prob (k : ℝ) (hk : 0 ≤ k) : 1 - 2 * H (√k) ≤ G.real {x | x ^ 2 ≤ k} := by
  have hc : {x : ℝ | x ^ 2 ≤ k} = {x : ℝ | k < x ^ 2}ᶜ := by ext x; simp
  have hms : MeasurableSet {x : ℝ | k < x ^ 2} := measurableSet_lt measurable_const (by fun_prop)
  rw [hc, probReal_compl_eq_one_sub hms]
  have hsub : {x : ℝ | k < x ^ 2} ⊆ Ioi (√k) ∪ Iio (-√k) := by
    intro x hx
    simp only [mem_ofPred_eq] at hx
    have : √k < |x| := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt hk hx
    rcases le_or_gt 0 x with h | h
    · left; rw [abs_of_nonneg h] at this; exact this
    · right; rw [abs_of_neg h] at this; simp only [mem_Iio]; linarith
  have := (measureReal_mono hsub).trans (measureReal_union_le (μ := G) _ _)
  rw [H_symm] at this
  unfold H at *; linarith


open OMA.S_mo_253068 in
lemma real_ineq (lg A B a b K : ℝ) (hlg : 0 < lg) (ha : 0 < a) (hb : 0 < b) (hK : 0 < K)
    (hKlg : K < 4 * lg) (hA : K + 4 * b < A) (hB0 : 0 ≤ B) (hBK : B ≤ K) :
    ¬ (a ≤ lg * (A / B - 1) ∧ lg * (A / B - 1) ≤ b) := by
  rintro ⟨h1, h2⟩
  rcases hB0.eq_or_lt with h | h
  · subst h; simp at h1; nlinarith
  · have h3 : A / K ≤ A / B := div_le_div_of_nonneg_left (by linarith) h hBK
    have h4 : (K + 4 * b) / K < A / K := div_lt_div_of_pos_right hA hK
    have h5 : (K + 4 * b) / K = 1 + 4 * b / K := by field_simp
    have h6 : 4 * b / K < A / B - 1 := by linarith
    have h7 : lg * (4 * b / K) < lg * (A / B - 1) := mul_lt_mul_of_pos_left h6 hlg
    have h8 : b < lg * (4 * b / K) := by
      rw [mul_div_assoc', lt_div_iff₀ hK]; nlinarith
    linarith

noncomputable def E (n : ℕ) (K s : ℝ) (i : Fin n) : Set (Fin n → ℝ) :=
  Set.pi univ (fun j => if j = i then Ioi (√s) else {x | x ^ 2 ≤ K})

lemma E_meas (n : ℕ) (K s : ℝ) (i : Fin n) : MeasurableSet (E n K s i) := by
  refine MeasurableSet.univ_pi (fun j => ?_)
  split_ifs
  · exact measurableSet_Ioi
  · exact measurableSet_le (by fun_prop) measurable_const

lemma E_prob (n : ℕ) (K s : ℝ) (i : Fin n) :
    (Measure.pi fun _ : Fin n => G).real (E n K s i) = H (√s) * G.real {x | x ^ 2 ≤ K} ^ (n - 1) := by
  rw [E, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [apply_ite, Finset.prod_ite]
  simp [Finset.filter_eq', Finset.filter_ne', H, measureReal_def, Finset.card_erase_of_mem]

lemma E_disj (n : ℕ) (K s : ℝ) (hKs : K ≤ s) : Pairwise (Function.onFun Disjoint (E n K s)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hx hx'
  have h1 := hx i (mem_univ i)
  have h2 := hx' i (mem_univ i)
  simp only at h1
  simp only [if_neg hij] at h2
  have := Real.lt_sq_of_sqrt_lt (mem_Ioi.1 h1)
  simp only [mem_ofPred_eq] at h2
  linarith

open OMA.S_mo_253068 in
lemma E_sub (n : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (K : ℝ) (hK : 0 < K)
    (hKlg : K < 4 * Real.log n) (i : Fin n) :
    E n K (K + 4 * b) i ⊆ {x | a ≤ Real.log (n : ℝ) * (largest x / secondLargest x - 1) ∧
      Real.log (n : ℝ) * (largest x / secondLargest x - 1) ≤ b}ᶜ := by
  intro x hx
  have hxi := hx i (mem_univ i)
  simp only at hxi
  have hA : K + 4 * b < largest x := by
    have := Real.lt_sq_of_sqrt_lt (mem_Ioi.1 hxi)
    refine lt_of_lt_of_le this ?_
    unfold largest
    exact (Finset.le_fold_max _).2 (Or.inr ⟨i, Finset.mem_univ _, le_rfl⟩)
  have hB0 : 0 ≤ secondLargest x := by
    unfold secondLargest; exact (Finset.le_fold_max _).2 (Or.inl le_rfl)
  have hBK : secondLargest x ≤ K := by
    unfold secondLargest
    refine (Finset.fold_max_le _).2 ⟨hK.le, fun p hp => ?_⟩
    have hp' := (Finset.mem_filter.1 hp).2
    by_cases h1 : p.1 = i
    · have h2 : p.2 ≠ i := by rintro h; rw [← h] at h1; rw [h1] at hp'; exact lt_irrefl _ hp'
      have := hx p.2 (mem_univ _)
      simp only [if_neg h2, mem_ofPred_eq] at this
      exact (min_le_right _ _).trans this
    · have := hx p.1 (mem_univ _)
      simp only [if_neg h1, mem_ofPred_eq] at this
      exact (min_le_left _ _).trans this
  have hlg : 0 < Real.log n := by
    by_contra h; push Not at h; linarith
  exact real_ineq _ _ _ a b K hlg ha hb hK hKlg hA hB0 hBK


open OMA.S_mo_253068 in
lemma prob_bound (n : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (K : ℝ) (hK : 0 < K)
    (hKlg : K < 4 * Real.log n) :
    comparisonProbability a b n + n * (H (√(K + 4 * b)) * G.real {x | x ^ 2 ≤ K} ^ (n - 1)) ≤ 1 := by
  unfold comparisonProbability
  set T := {x : Fin n → ℝ | a ≤ Real.log (n : ℝ) * (largest x / secondLargest x - 1) ∧
      Real.log (n : ℝ) * (largest x / secondLargest x - 1) ≤ b}
  have hU : (Measure.pi fun _ : Fin n => G).real (⋃ i, E n K (K + 4 * b) i)
      = n * (H (√(K + 4 * b)) * G.real {x | x ^ 2 ≤ K} ^ (n - 1)) := by
    rw [measureReal_iUnion_fintype (E_disj n K _ (by linarith)) (fun i => E_meas n K _ i)
      (fun i => measure_ne_top _ _)]
    simp [E_prob]
  rw [← hU, ← measureReal_union]
  · exact measureReal_le_one
  · rw [Set.disjoint_right]
    intro x hx hxT
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact E_sub n a b ha hb K hK hKlg i hi hxT
  · exact MeasurableSet.iUnion (fun i => E_meas n K _ i)

end OMA.Aux

open OMA.Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253068.main) := by
  rintro ⟨a, b, ha, hab, hT⟩
  have hb : 0 < b := lt_of_lt_of_le ha hab
  set κ1 := Real.exp (-1 / 2) / (1 + 1) with hκ1def
  set κ2 := Real.exp (-(4 * b) / 2) / (1 + 4 * b) with hκ2def
  have hκ1 : 0 < κ1 := by positivity
  have hκ2 : 0 < κ2 := by positivity
  set δ := κ1 * κ2 / 8 with hδ
  have hδpos : 0 < δ := by positivity
  have hev1 : ∀ᶠ n : ℕ in atTop, 1 - δ < OMA.S_mo_253068.comparisonProbability a b n :=
    hT.eventually (lt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ n : ℕ in atTop, 5 < Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 5)
  have hev3 : ∀ᶠ n : ℕ in atTop, 1 / (4 * H 1) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨n, h1, h2, h3⟩ := (hev1.and (hev2.and hev3)).exists
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at h2; linarith
    · exact_mod_cast h
  have hH1 := H_pos
  have h3' : 1 / (4 * n) < H 1 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at h3
    linarith
  set m0 : ℕ := ⌈2 * Real.log (4 * n)⌉₊ + 1 with hm0def
  have hlog4n : 0 < Real.log (4 * n) := by
    rw [Real.log_mul (by norm_num) hn.ne']
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  have hm0 : H (√(m0 : ℝ)) ≤ 1 / (4 * n) := by
    refine (H_chernoff _ (Real.sqrt_nonneg _)).trans ?_
    rw [Real.sq_sqrt (by positivity)]
    have hc : 2 * Real.log (4 * n) ≤ (m0 : ℝ) := by
      rw [hm0def]; push_cast
      have := Nat.le_ceil (2 * Real.log (4 * n)); linarith
    calc Real.exp (-(m0 : ℝ) / 2) ≤ Real.exp (-Real.log (4 * n)) := by
          apply Real.exp_le_exp.2; linarith
      _ = 1 / (4 * n) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
  have hex : ∃ m : ℕ, 1 ≤ m ∧ H (√(m : ℝ)) ≤ 1 / (4 * n) := ⟨m0, by omega, hm0⟩
  classical
  set K := Nat.find hex with hKdef
  obtain ⟨hK1, hKH⟩ := Nat.find_spec hex
  rw [← hKdef] at hK1 hKH
  have hKle : K ≤ m0 := Nat.find_min' hex ⟨by omega, hm0⟩
  have hK2 : 2 ≤ K := by
    by_contra hcon
    have : K = 1 := by omega
    rw [this, Nat.cast_one, Real.sqrt_one] at hKH
    linarith
  have hKm1 : ¬ (1 ≤ K - 1 ∧ H (√((K - 1 : ℕ) : ℝ)) ≤ 1 / (4 * n)) :=
    Nat.find_min hex (by omega)
  have hKm1' : 1 / (4 * n) < H (√((K - 1 : ℕ) : ℝ)) := by
    by_contra hcon
    exact hKm1 ⟨by omega, le_of_not_gt hcon⟩
  have heq : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ K)]; push_cast; ring
  have r1 := H_ratio ((K - 1 : ℕ) : ℝ) 1 (by
    have : (1 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K - 1)
    exact this) zero_le_one
  rw [heq] at r1
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have r2 := H_ratio (K : ℝ) (4 * b) hKr (by positivity)
  have hHK : κ1 / (4 * n) ≤ H (√(K : ℝ)) := by
    calc κ1 / (4 * n) = κ1 * (1 / (4 * n)) := by ring
      _ ≤ κ1 * H (√((K - 1 : ℕ) : ℝ)) := by gcongr
      _ ≤ _ := r1
  have hHs : κ2 * κ1 / (4 * n) ≤ H (√((K : ℝ) + 4 * b)) := by
    calc κ2 * κ1 / (4 * n) = κ2 * (κ1 / (4 * n)) := by ring
      _ ≤ κ2 * H (√(K : ℝ)) := by gcongr
      _ ≤ _ := r2
  have hKlg : (K : ℝ) < 4 * Real.log n := by
    have hm0r : (m0 : ℝ) < 2 * Real.log (4 * n) + 2 := by
      rw [hm0def]; push_cast
      have := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 2 * Real.log (4 * n)); linarith
    have hKm : (K : ℝ) ≤ m0 := by exact_mod_cast hKle
    have hl4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4); linarith
    rw [Real.log_mul (by norm_num) hn.ne'] at hm0r
    linarith
  have hpb := prob_bound n a b ha hb K (by linarith) hKlg
  have hq : 1 - 1 / (2 * n) ≤ G.real {x | x ^ 2 ≤ (K : ℝ)} := by
    have := sq_le_prob (K : ℝ) (by linarith)
    have e : 1 / (2 * (n : ℝ)) = 2 * (1 / (4 * n)) := by field_simp; ring
    rw [e]; linarith
  have hq0 : 0 ≤ 1 - 1 / (2 * (n : ℝ)) := by
    have hn1 : (1 : ℝ) ≤ n := by
      have : n ≠ 0 := by rintro rfl; simp at hn
      exact_mod_cast Nat.one_le_iff_ne_zero.2 this
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hpow : (1 : ℝ) / 2 ≤ G.real {x | x ^ 2 ≤ (K : ℝ)} ^ (n - 1) := by
    have hb1 := one_add_mul_le_pow (a := -(1 / (2 * (n : ℝ)))) (by
      have : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
      have : 1 / (2 * (n : ℝ)) ≤ 1 := by linarith
      linarith) (n - 1)
    have hc : ((n - 1 : ℕ) : ℝ) ≤ n := by
      have : n - 1 ≤ n := Nat.sub_le n 1
      exact_mod_cast this
    have : (1 : ℝ) / 2 ≤ 1 + ((n - 1 : ℕ) : ℝ) * -(1 / (2 * n)) := by
      have e : ((n - 1 : ℕ) : ℝ) * (1 / (2 * n)) ≤ n * (1 / (2 * n)) := by gcongr
      have e2 : (n : ℝ) * (1 / (2 * n)) = 1 / 2 := by field_simp
      linarith
    calc (1 : ℝ) / 2 ≤ (1 + -(1 / (2 * (n : ℝ)))) ^ (n - 1) := this.trans hb1
      _ = (1 - 1 / (2 * (n : ℝ))) ^ (n - 1) := by ring
      _ ≤ _ := pow_le_pow_left₀ hq0 hq _
  have hfinal : δ ≤ n * (H (√((K : ℝ) + 4 * b)) * G.real {x | x ^ 2 ≤ (K : ℝ)} ^ (n - 1)) := by
    calc δ = n * (κ2 * κ1 / (4 * n) * (1 / 2)) := by
          rw [hδ]; field_simp; ring
      _ ≤ _ := by
          gcongr
          exact (div_pos (mul_pos hκ2 hκ1) (by positivity)).le.trans hHs
  linarith
