import OMAStatements.S_mo_244418
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter Topology

lemma W28a_contInv (A : ℝ → ℝ) (hA : ContinuousOn A (Set.Ioi 0))
    (hpos : ∀ r : ℝ, 0 < r → 0 < A r) : ContinuousOn (fun s => (A s)⁻¹) (Set.Ioi 0) :=
  hA.inv₀ (fun s hs => (hpos s hs).ne')

lemma W28a_ii (A : ℝ → ℝ) (hA : ContinuousOn A (Set.Ioi 0))
    (hpos : ∀ r : ℝ, 0 < r → 0 < A r) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun s => (A s)⁻¹) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply (W28a_contInv A hA hpos).mono
  intro x hx
  rcases Set.mem_uIcc.1 hx with h | h
  · exact lt_of_lt_of_le ha h.1
  · exact lt_of_lt_of_le hb h.1

lemma W28a_pos (A : ℝ → ℝ) (hA : ContinuousOn A (Set.Ioi 0))
    (hpos : ∀ r : ℝ, 0 < r → 0 < A r) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    0 < ∫ s in a..b, (A s)⁻¹ := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (W28a_ii A hA hpos a b ha (ha.trans hab))
  · intro x hx
    exact inv_pos.2 (hpos x (ha.trans hx.1))
  · exact hab

lemma W28a_nonneg (A : ℝ → ℝ) (hpos : ∀ r : ℝ, 0 < r → 0 < A r) (a b : ℝ) (ha : 0 < a)
    (hab : a ≤ b) : 0 ≤ ∫ s in a..b, (A s)⁻¹ := by
  apply intervalIntegral.integral_nonneg hab
  intro u hu
  exact (inv_pos.2 (hpos u (lt_of_lt_of_le ha hu.1))).le

lemma W28a_split (A : ℝ → ℝ) (hA : ContinuousOn A (Set.Ioi 0))
    (hpos : ∀ r : ℝ, 0 < r → 0 < A r) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∫ s in a..b, (A s)⁻¹) + (∫ s in b..c, (A s)⁻¹) = ∫ s in a..c, (A s)⁻¹ :=
  intervalIntegral.integral_add_adjacent_intervals (W28a_ii A hA hpos a b ha hb)
    (W28a_ii A hA hpos b c hb hc)

lemma W28a_deriv (A : ℝ → ℝ) (hA : ContinuousOn A (Set.Ioi 0))
    (hpos : ∀ r : ℝ, 0 < r → 0 < A r) (R r : ℝ) (hR : 0 < R) (hr : 0 < r) :
    HasDerivAt (fun u => ∫ s in u..R, (A s)⁻¹) (-(A r)⁻¹) r := by
  apply intervalIntegral.integral_hasDerivAt_left (W28a_ii A hA hpos r R hr hR)
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (W28a_contInv A hA hpos) r hr
  · exact (W28a_contInv A hA hpos).continuousAt (Ioi_mem_nhds hr)

/-- Part 1 as a standalone lemma. -/
lemma W28a_part1 (A : ℝ → ℝ) (hA : ContinuousOn A (Set.Ioi 0))
    (hpos : ∀ r : ℝ, 0 < r → 0 < A r) (R₀ R : ℝ) (hR₀ : 0 < R₀) (hR : R₀ < R) :
        let I : ℝ := ∫ s in R₀..R, (A s)⁻¹
        let f : ℝ → ℝ := fun r => (∫ s in r..R, (A s)⁻¹) / I
        let f' : ℝ → ℝ := fun r => -((A r)⁻¹ / I)
        0 < I ∧
        f R₀ = 1 ∧
        f R = 0 ∧
        (∀ r ∈ Set.Icc R₀ R, 0 ≤ f r ∧ f r ≤ 1) ∧
        (∀ r ∈ Set.Icc R₀ R, HasDerivAt f (f' r) r ∧ A r * f' r = -I⁻¹) ∧
        (∫ r in R₀..R, (f' r) ^ 2 * A r) = I⁻¹ ∧
        (∀ (φ φ' : ℝ → ℝ), ContinuousOn φ' (Set.Icc R₀ R) →
          (∀ r ∈ Set.Icc R₀ R, HasDerivAt φ (φ' r) r) →
          φ R₀ = 1 → φ R = 0 →
          (∫ r in R₀..R, (φ' r) ^ 2 * A r) =
            I⁻¹ + ∫ r in R₀..R, (φ' r - f' r) ^ 2 * A r ∧
          I⁻¹ ≤ ∫ r in R₀..R, (φ' r) ^ 2 * A r) := by
  intro I f f'
  have hRpos : 0 < R := hR₀.trans hR
  have hI : 0 < I := W28a_pos A hA hpos R₀ R hR₀ hR
  have hIne : I ≠ 0 := hI.ne'
  have hIcc : ∀ r ∈ Set.Icc R₀ R, 0 < r := fun r hr => lt_of_lt_of_le hR₀ hr.1
  have hcontA : ContinuousOn A (Set.Icc R₀ R) := hA.mono (fun r hr => hIcc r hr)
  have huIcc : Set.uIcc R₀ R = Set.Icc R₀ R := Set.uIcc_of_le hR.le
  -- energy of f
  have hE : (∫ r in R₀..R, (f' r) ^ 2 * A r) = I⁻¹ := by
    have hcongr : Set.EqOn (fun r => (f' r) ^ 2 * A r) (fun r => (A r)⁻¹ * (I⁻¹) ^ 2)
        (Set.uIcc R₀ R) := by
      intro r hr
      rw [huIcc] at hr
      have hAr : A r ≠ 0 := (hpos r (hIcc r hr)).ne'
      simp only [f']
      field_simp
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const]
    show I * (I⁻¹) ^ 2 = I⁻¹
    field_simp
  refine ⟨hI, ?_, ?_, ?_, ?_, hE, ?_⟩
  · show (∫ s in R₀..R, (A s)⁻¹) / I = 1
    exact div_self hIne
  · show (∫ s in R..R, (A s)⁻¹) / I = 0
    simp
  · intro r hr
    have hr0 := hIcc r hr
    have h1 : 0 ≤ ∫ s in r..R, (A s)⁻¹ := W28a_nonneg A hpos r R hr0 hr.2
    have h2 : 0 ≤ ∫ s in R₀..r, (A s)⁻¹ := W28a_nonneg A hpos R₀ r hR₀ hr.1
    have h3 := W28a_split A hA hpos R₀ r R hR₀ hr0 hRpos
    refine ⟨div_nonneg h1 hI.le, ?_⟩
    show (∫ s in r..R, (A s)⁻¹) / I ≤ 1
    rw [div_le_one hI]
    show (∫ s in r..R, (A s)⁻¹) ≤ ∫ s in R₀..R, (A s)⁻¹
    linarith
  · intro r hr
    have hr0 := hIcc r hr
    have hAr : A r ≠ 0 := (hpos r hr0).ne'
    refine ⟨?_, ?_⟩
    · have := (W28a_deriv A hA hpos R r hRpos hr0).div_const I
      simpa [f, f', neg_div] using this
    · simp only [f']
      field_simp
  · intro φ φ' hφ' hφ hφ0 hφ1
    have hint_φ' : IntervalIntegrable φ' volume R₀ R := by
      apply ContinuousOn.intervalIntegrable; rw [huIcc]; exact hφ'
    have hFTC : (∫ r in R₀..R, φ' r) = -1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hφ x (huIcc ▸ hx)) hint_φ',
        hφ0, hφ1]
      ring
    have hint_sq : IntervalIntegrable (fun r => (φ' r) ^ 2 * A r) volume R₀ R := by
      apply ContinuousOn.intervalIntegrable; rw [huIcc]; exact (hφ'.pow 2).mul hcontA
    have hint_inv : IntervalIntegrable (fun r => (A r)⁻¹) volume R₀ R :=
      W28a_ii A hA hpos R₀ R hR₀ hRpos
    have hcongr : Set.EqOn (fun r => (φ' r - f' r) ^ 2 * A r)
        (fun r => ((φ' r) ^ 2 * A r + (2 * I⁻¹) * φ' r) + (I⁻¹) ^ 2 * (A r)⁻¹)
        (Set.uIcc R₀ R) := by
      intro r hr
      rw [huIcc] at hr
      have hAr : A r ≠ 0 := (hpos r (hIcc r hr)).ne'
      simp only [f']
      field_simp
      ring
    have hdecomp : (∫ r in R₀..R, (φ' r - f' r) ^ 2 * A r) =
        (∫ r in R₀..R, (φ' r) ^ 2 * A r) - I⁻¹ := by
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_add (hint_sq.add (hint_φ'.const_mul _)) (hint_inv.const_mul _),
        intervalIntegral.integral_add hint_sq (hint_φ'.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hFTC]
      show _ + 2 * I⁻¹ * -1 + I⁻¹ ^ 2 * I = _ - I⁻¹
      field_simp
      ring
    have hnn : 0 ≤ ∫ r in R₀..R, (φ' r - f' r) ^ 2 * A r := by
      apply intervalIntegral.integral_nonneg hR.le
      intro u hu
      exact mul_nonneg (sq_nonneg _) (hpos u (hIcc u hu)).le
    constructor
    · rw [hdecomp]; ring
    · linarith

lemma W28a_div_harm (A : ℝ → ℝ) (hA : ContinuousOn A (Set.Ioi 0))
    (hpos : ∀ r : ℝ, 0 < r → 0 < A r)
    (hdiv : ∀ R₀ : ℝ, 0 < R₀ → ∀ M : ℝ, ∃ R : ℝ, R₀ < R ∧ M < ∫ s in R₀..R, (A s)⁻¹) :
    ∀ R₀ : ℝ, 0 < R₀ → ∀ r : ℝ, R₀ ≤ r →
      Filter.Tendsto
        (fun R : ℝ => (∫ s in r..R, (A s)⁻¹) / (∫ s in R₀..R, (A s)⁻¹))
        Filter.atTop (nhds 1) := by
  intro R₀ hR₀ r hr
  have hJ : Tendsto (fun R => ∫ s in R₀..R, (A s)⁻¹) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨R₁, hR₁, hb⟩ := hdiv R₀ hR₀ b
    refine ⟨R₁, fun R hR => ?_⟩
    have h1 := W28a_split A hA hpos R₀ R₁ R hR₀ (hR₀.trans hR₁) (by linarith)
    have h2 := W28a_nonneg A hpos R₁ R (hR₀.trans hR₁) hR
    linarith
  have hlim : Tendsto (fun R => 1 - (∫ s in R₀..r, (A s)⁻¹) / (∫ s in R₀..R, (A s)⁻¹)) atTop
      (𝓝 (1 - 0)) := tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hJ)
  rw [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop r] with R hR
  have hRpos : 0 < R := by linarith
  have hJpos : 0 < ∫ s in R₀..R, (A s)⁻¹ := W28a_pos A hA hpos R₀ R hR₀ (by linarith)
  have hsplit := W28a_split A hA hpos R₀ r R hR₀ (by linarith) hRpos
  rw [eq_div_iff hJpos.ne', sub_mul, div_mul_cancel₀ _ hJpos.ne']
  linarith

lemma W28a_harm_div (A : ℝ → ℝ) (hA : ContinuousOn A (Set.Ioi 0))
    (hpos : ∀ r : ℝ, 0 < r → 0 < A r)
    (hh : ∀ R₀ : ℝ, 0 < R₀ → ∀ r : ℝ, R₀ ≤ r →
      Filter.Tendsto
        (fun R : ℝ => (∫ s in r..R, (A s)⁻¹) / (∫ s in R₀..R, (A s)⁻¹))
        Filter.atTop (nhds 1)) :
    ∀ R₀ : ℝ, 0 < R₀ → ∀ M : ℝ, ∃ R : ℝ, R₀ < R ∧ M < ∫ s in R₀..R, (A s)⁻¹ := by
  intro R₀ hR₀ M
  by_contra hcon
  push_neg at hcon
  have hc : 0 < ∫ s in R₀..(R₀ + 1), (A s)⁻¹ := W28a_pos A hA hpos R₀ (R₀ + 1) hR₀ (by linarith)
  have hM : 0 < M := lt_of_lt_of_le hc (hcon (R₀ + 1) (by linarith))
  set c := ∫ s in R₀..(R₀ + 1), (A s)⁻¹ with hc_def
  have ht := hh R₀ hR₀ (R₀ + 1) (by linarith)
  have hlt : 1 - c / M < 1 := by
    have : 0 < c / M := div_pos hc hM
    linarith
  have hev := (tendsto_order.1 ht).1 _ hlt
  obtain ⟨R, hR1, hR2⟩ := (hev.and (eventually_gt_atTop (R₀ + 1))).exists
  have hRpos : 0 < R := by linarith
  have hJpos : 0 < ∫ s in R₀..R, (A s)⁻¹ := W28a_pos A hA hpos R₀ R hR₀ (by linarith)
  have hJle : (∫ s in R₀..R, (A s)⁻¹) ≤ M := hcon R (by linarith)
  have hsplit := W28a_split A hA hpos R₀ (R₀ + 1) R hR₀ (by linarith) hRpos
  set J := ∫ s in R₀..R, (A s)⁻¹ with hJ_def
  rw [lt_div_iff₀ hJpos] at hR1
  have h' : (1 - c / M) * J = J - c * J / M := by field_simp
  rw [h'] at hR1
  have h3 : c < c * J / M := by linarith
  rw [lt_div_iff₀ hM] at h3
  have h4 : M < J := lt_of_mul_lt_mul_left h3 hc.le
  linarith

lemma W28a_cut_div (A : ℝ → ℝ) (hA : ContinuousOn A (Set.Ioi 0))
    (hpos : ∀ r : ℝ, 0 < r → 0 < A r)
    (hcut : ∀ R₀ : ℝ, 0 < R₀ → ∀ ε : ℝ, 0 < ε →
          ∃ R : ℝ, R₀ < R ∧
            ∃ (δ : ℝ), 0 < δ ∧
            ∃ (φ φ' : ℝ → ℝ),
              Continuous φ' ∧
              (∀ r : ℝ, HasDerivAt φ (φ' r) r) ∧
              (∀ r : ℝ, 0 ≤ φ r ∧ φ r ≤ 1) ∧
              (∀ r : ℝ, r ≤ R₀ + δ → φ r = 1) ∧
              (∀ r : ℝ, R ≤ r → φ r = 0) ∧
              (∫ r in R₀..R, (φ' r) ^ 2 * A r) < ε) :
    ∀ R₀ : ℝ, 0 < R₀ → ∀ M : ℝ, ∃ R : ℝ, R₀ < R ∧ M < ∫ s in R₀..R, (A s)⁻¹ := by
  intro R₀ hR₀ M
  rcases le_or_gt M 0 with hM | hM
  · exact ⟨R₀ + 1, by linarith, lt_of_le_of_lt hM (W28a_pos A hA hpos R₀ (R₀ + 1) hR₀ (by linarith))⟩
  · obtain ⟨R, hR, δ, hδ, φ, φ', hcont, hder, hbd, h1, h0, hE⟩ := hcut R₀ hR₀ M⁻¹ (inv_pos.2 hM)
    refine ⟨R, hR, ?_⟩
    have P := W28a_part1 A hA hpos R₀ R hR₀ hR
    obtain ⟨hI, -, -, -, -, -, hφ⟩ := P
    have := (hφ φ φ' hcont.continuousOn (fun r _ => hder r) (h1 R₀ (by linarith)) (h0 R le_rfl)).2
    have hlt : (∫ s in R₀..R, (A s)⁻¹)⁻¹ < M⁻¹ := lt_of_le_of_lt this hE
    exact (inv_lt_inv₀ hI hM).1 hlt

lemma W28a_div_cut (A : ℝ → ℝ) (hA : ContinuousOn A (Set.Ioi 0))
    (hpos : ∀ r : ℝ, 0 < r → 0 < A r)
    (hdiv : ∀ R₀ : ℝ, 0 < R₀ → ∀ M : ℝ, ∃ R : ℝ, R₀ < R ∧ M < ∫ s in R₀..R, (A s)⁻¹) :
    ∀ R₀ : ℝ, 0 < R₀ → ∀ ε : ℝ, 0 < ε →
          ∃ R : ℝ, R₀ < R ∧
            ∃ (δ : ℝ), 0 < δ ∧
            ∃ (φ φ' : ℝ → ℝ),
              Continuous φ' ∧
              (∀ r : ℝ, HasDerivAt φ (φ' r) r) ∧
              (∀ r : ℝ, 0 ≤ φ r ∧ φ r ≤ 1) ∧
              (∀ r : ℝ, r ≤ R₀ + δ → φ r = 1) ∧
              (∀ r : ℝ, R ≤ r → φ r = 0) ∧
              (∫ r in R₀..R, (φ' r) ^ 2 * A r) < ε := by
  intro R₀ hR₀ ε hε
  set a := R₀ + 1 with ha_def
  have ha : 0 < a := by linarith
  obtain ⟨R₁, hR₁, hbig⟩ := hdiv (a + 1) (by linarith) ε⁻¹
  set R := R₁ + 1 with hR_def
  set χ : ℝ → ℝ := fun r => max 0 (min 1 (min (r - a) (R - r))) with hχ_def
  set g : ℝ → ℝ := fun r => χ r * (A (max r a))⁻¹ with hg_def
  have hχ0 : ∀ r, 0 ≤ χ r := fun r => le_max_left _ _
  have hχ1 : ∀ r, χ r ≤ 1 := fun r => max_le zero_le_one (min_le_left _ _)
  have hχa : ∀ r, r ≤ a → χ r = 0 := by
    intro r hr
    apply max_eq_left
    exact min_le_of_right_le (min_le_of_left_le (by linarith))
  have hχR : ∀ r, R ≤ r → χ r = 0 := by
    intro r hr
    apply max_eq_left
    exact min_le_of_right_le (min_le_of_right_le (by linarith))
  have hχmid : ∀ r, a + 1 ≤ r → r ≤ R₁ → χ r = 1 := by
    intro r h1 h2
    have h3 : min 1 (min (r - a) (R - r)) = 1 := by
      apply min_eq_left
      exact le_min (by linarith) (by linarith)
    simp only [χ, h3]
    exact max_eq_right zero_le_one
  have hAm : ∀ r, 0 < A (max r a) := fun r => hpos _ (lt_of_lt_of_le ha (le_max_right _ _))
  have hgcont : Continuous g := by
    have h1 : Continuous χ := by
      simp only [χ]
      fun_prop
    have h2 : Continuous (fun r => A (max r a)) :=
      hA.comp_continuous (continuous_id.max continuous_const)
        (fun r => lt_of_lt_of_le ha (le_max_right r a))
    exact h1.mul (h2.inv₀ (fun r => (hAm r).ne'))
  have hg0 : ∀ r, 0 ≤ g r := fun r => mul_nonneg (hχ0 r) (inv_pos.2 (hAm r)).le
  have hga : ∀ r, r ≤ a → g r = 0 := by
    intro r hr
    simp only [g, hχa r hr, zero_mul]
  have hgR : ∀ r, R ≤ r → g r = 0 := by
    intro r hr
    simp only [g, hχR r hr, zero_mul]
  have hgmid : ∀ r, a + 1 ≤ r → r ≤ R₁ → g r = (A r)⁻¹ := by
    intro r h1 h2
    simp only [g, hχmid r h1 h2, one_mul, max_eq_left (by linarith : a ≤ r)]
  have hgii : ∀ x y, IntervalIntegrable g volume x y := fun x y => hgcont.intervalIntegrable x y
  set K := ∫ s in R₀..R, g s with hK_def
  have hK : ε⁻¹ < K := by
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hgii R₀ (a + 1)) (hgii (a + 1) R)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hgii (a + 1) R₁) (hgii R₁ R)
    have n1 : 0 ≤ ∫ s in R₀..(a + 1), g s :=
      intervalIntegral.integral_nonneg (by linarith) (fun u _ => hg0 u)
    have n2 : 0 ≤ ∫ s in R₁..R, g s :=
      intervalIntegral.integral_nonneg (by linarith) (fun u _ => hg0 u)
    have e3 : (∫ s in (a + 1)..R₁, g s) = ∫ s in (a + 1)..R₁, (A s)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hR₁.le] at hu
      exact hgmid u hu.1 hu.2
    linarith
  have hKpos : 0 < K := lt_trans (inv_pos.2 hε) hK
  -- the primitive
  have hG : ∀ r, 0 ≤ (∫ s in R₀..r, g s) ∧ (∫ s in R₀..r, g s) ≤ K := by
    intro r
    rcases le_or_gt r a with hra | hra
    · have : (∫ s in R₀..r, g s) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
        · simp
        · intro u hu
          rcases Set.mem_uIcc.1 hu with h | h
          · exact hga u (by linarith [h.2])
          · exact hga u (by linarith [h.2])
      rw [this]
      exact ⟨le_rfl, hKpos.le⟩
    · rcases le_or_gt r R with hrR | hrR
      · have e := intervalIntegral.integral_add_adjacent_intervals (hgii R₀ r) (hgii r R)
        have n1 : 0 ≤ ∫ s in R₀..r, g s :=
          intervalIntegral.integral_nonneg (by linarith) (fun u _ => hg0 u)
        have n2 : 0 ≤ ∫ s in r..R, g s :=
          intervalIntegral.integral_nonneg hrR (fun u _ => hg0 u)
        constructor <;> linarith
      · have e := intervalIntegral.integral_add_adjacent_intervals (hgii R₀ R) (hgii R r)
        have z : (∫ s in R..r, g s) = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
          · simp
          · intro u hu
            rw [Set.uIcc_of_le hrR.le] at hu
            exact hgR u hu.1
        constructor <;> linarith
  have hGa : ∀ r, r ≤ a → (∫ s in R₀..r, g s) = 0 := by
    intro r hra
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro u hu
      rcases Set.mem_uIcc.1 hu with h | h
      · exact hga u (by linarith [h.2])
      · exact hga u (by linarith [h.2])
  have hGR : ∀ r, R ≤ r → (∫ s in R₀..r, g s) = K := by
    intro r hrR
    have e := intervalIntegral.integral_add_adjacent_intervals (hgii R₀ R) (hgii R r)
    have z : (∫ s in R..r, g s) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro u hu
        rw [Set.uIcc_of_le hrR] at hu
        exact hgR u hu.1
    linarith
  refine ⟨R, by linarith, 1, one_pos, fun r => 1 - (∫ s in R₀..r, g s) / K,
    fun r => -(g r / K), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hgcont.div_const K).neg
  · intro r
    exact ((hgcont.integral_hasStrictDerivAt R₀ r).hasDerivAt.div_const K).const_sub 1
  · intro r
    obtain ⟨h1, h2⟩ := hG r
    constructor
    · have : (∫ s in R₀..r, g s) / K ≤ 1 := (div_le_one hKpos).2 h2
      linarith
    · have : 0 ≤ (∫ s in R₀..r, g s) / K := div_nonneg h1 hKpos.le
      linarith
  · intro r hr
    simp only
    rw [hGa r (by linarith)]
    simp
  · intro r hr
    simp only
    rw [hGR r hr, div_self hKpos.ne']
    simp
  · have hpt : ∀ r ∈ Set.Icc R₀ R, (-(g r / K)) ^ 2 * A r ≤ g r / K ^ 2 := by
      intro r hr
      have hrpos : 0 < r := lt_of_lt_of_le hR₀ hr.1
      have hAr : 0 < A r := hpos r hrpos
      have key : (g r) ^ 2 * A r ≤ g r := by
        rcases le_or_gt r a with hra | hra
        · rw [hga r hra]; simp
        · have hm : max r a = r := max_eq_left hra.le
          simp only [g, hm]
          have hχr0 := hχ0 r
          have hχr1 := hχ1 r
          have e : (χ r * (A r)⁻¹) ^ 2 * A r = χ r ^ 2 * (A r)⁻¹ := by
            field_simp
          rw [e]
          apply mul_le_mul_of_nonneg_right _ (inv_pos.2 hAr).le
          nlinarith
      have e2 : (-(g r / K)) ^ 2 * A r = ((g r) ^ 2 * A r) / K ^ 2 := by
        field_simp
      rw [e2]
      exact div_le_div_of_nonneg_right key (by positivity)
    have hcontA : ContinuousOn A (Set.Icc R₀ R) :=
      hA.mono (fun r hr => lt_of_lt_of_le hR₀ hr.1)
    have hint1 : IntervalIntegrable (fun r => (-(g r / K)) ^ 2 * A r) volume R₀ R := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)]
      exact (((hgcont.div_const K).neg.pow 2).continuousOn).mul hcontA
    have hint2 : IntervalIntegrable (fun r => g r / K ^ 2) volume R₀ R :=
      (hgcont.div_const _).intervalIntegrable _ _
    have hle := intervalIntegral.integral_mono_on (by linarith) hint1 hint2 hpt
    rw [intervalIntegral.integral_div] at hle
    have hfin : K / K ^ 2 < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have : ε⁻¹ * K < K * K := by nlinarith
      have h3 : K = ε * (ε⁻¹ * K) := by field_simp
      nlinarith
    exact lt_of_le_of_lt hle hfin

lemma W28a_log (c : ℝ) (hc : 0 < c) (R₀ : ℝ) (hR₀ : 0 < R₀) (M : ℝ) :
    ∃ R : ℝ, R₀ < R ∧ M < ∫ s in R₀..R, (c * s)⁻¹ := by
  have hE : 1 < Real.exp (c * (|M| + 1)) := Real.one_lt_exp_iff.2 (by positivity)
  refine ⟨R₀ * Real.exp (c * (|M| + 1)), by nlinarith, ?_⟩
  have hR : 0 < R₀ * Real.exp (c * (|M| + 1)) := by positivity
  have e : (∫ s in R₀..(R₀ * Real.exp (c * (|M| + 1))), (c * s)⁻¹) =
      c⁻¹ * Real.log ((R₀ * Real.exp (c * (|M| + 1))) / R₀) := by
    simp_rw [mul_inv]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hR₀ hR]
  rw [e, mul_div_cancel_left₀ _ hR₀.ne', Real.log_exp]
  have : c⁻¹ * (c * (|M| + 1)) = |M| + 1 := by field_simp
  rw [this]
  linarith [le_abs_self M]

lemma W28a_powint (c : ℝ) (hc : 0 < c) (k : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ s in a..b, (c * s ^ (k + 2))⁻¹) =
      ((a ^ (k + 1))⁻¹ - (b ^ (k + 1))⁻¹) / (c * ((k : ℝ) + 1)) := by
  have hpos : ∀ x ∈ Set.uIcc a b, 0 < x := by
    intro x hx
    rcases Set.mem_uIcc.1 hx with h | h
    · exact lt_of_lt_of_le ha h.1
    · exact lt_of_lt_of_le hb h.1
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => -((s ^ (k + 1))⁻¹) / (c * ((k : ℝ) + 1)))
        ((c * x ^ (k + 2))⁻¹) x := by
    intro x hx
    have hx0 : 0 < x := hpos x hx
    have h1 : HasDerivAt (fun s : ℝ => -((s ^ (k + 1))⁻¹) / (c * ((k : ℝ) + 1)))
        (-(-(((k + 1 : ℕ) : ℝ) * x ^ (k + 1 - 1)) / (x ^ (k + 1)) ^ 2) / (c * ((k : ℝ) + 1))) x :=
      ((hasDerivAt_pow (k + 1) x).inv (by positivity)).neg.div_const _
    refine h1.congr_deriv ?_
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have hint : IntervalIntegrable (fun s : ℝ => (c * s ^ (k + 2))⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.inv₀
    · fun_prop
    · intro x hx
      have := hpos x hx
      positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_244418.main := by
  refine ⟨fun A hA hpos R₀ R hR₀ hR => W28a_part1 A hA hpos R₀ R hR₀ hR, fun A hA hpos => ?_,
    ⟨fun c hc R₀ hR₀ M => W28a_log c hc R₀ hR₀ M, fun n hn c hc => ?_⟩⟩
  · intro cutoffDef harmonicDef integralDiv
    exact ⟨⟨fun h => W28a_div_harm A hA hpos (W28a_cut_div A hA hpos h),
      fun h => W28a_div_cut A hA hpos (W28a_harm_div A hA hpos h)⟩,
      ⟨W28a_harm_div A hA hpos, W28a_div_harm A hA hpos⟩⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have e1 : k + 3 - 1 = k + 2 := by omega
    have e2 : k + 3 - 2 = k + 1 := by omega
    simp only [e1, e2]
    have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
    refine ⟨?_, ?_⟩
    · intro h
      obtain ⟨R, hR, hM⟩ := h 1 one_pos (1 / (c * ((k:ℝ) + 1)))
      rw [W28a_powint c hc k 1 R one_pos (by linarith)] at hM
      have : 0 < (R ^ (k + 1))⁻¹ := by
        have : 0 < R := by linarith
        positivity
      rw [one_pow, inv_one] at hM
      have h2 : (1 - (R ^ (k + 1))⁻¹) / (c * ((k:ℝ) + 1)) < 1 / (c * ((k:ℝ) + 1)) := by
        apply div_lt_div_of_pos_right _ (by positivity)
        linarith
      linarith
    · intro R₀ r hR₀ hr
      have hrpos : 0 < r := hR₀.trans hr
      refine ⟨?_, ?_⟩
      · have hu : Tendsto (fun R : ℝ => (R ^ (k + 1))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (Nat.succ_ne_zero k))
        have hnum : Tendsto (fun R : ℝ => ((r ^ (k + 1))⁻¹ - (R ^ (k + 1))⁻¹) / (c * ((k:ℝ) + 1)))
            atTop (𝓝 (((r ^ (k + 1))⁻¹ - 0) / (c * ((k:ℝ) + 1)))) :=
          (tendsto_const_nhds.sub hu).div_const _
        have hden : Tendsto (fun R : ℝ => ((R₀ ^ (k + 1))⁻¹ - (R ^ (k + 1))⁻¹) / (c * ((k:ℝ) + 1)))
            atTop (𝓝 (((R₀ ^ (k + 1))⁻¹ - 0) / (c * ((k:ℝ) + 1)))) :=
          (tendsto_const_nhds.sub hu).div_const _
        have hne : ((R₀ ^ (k + 1))⁻¹ - 0) / (c * ((k:ℝ) + 1)) ≠ 0 := by
          rw [sub_zero]; positivity
        have hq := hnum.div hden hne
        have hval : ((r ^ (k + 1))⁻¹ - 0) / (c * ((k:ℝ) + 1)) /
            (((R₀ ^ (k + 1))⁻¹ - 0) / (c * ((k:ℝ) + 1))) = (R₀ / r) ^ (k + 1) := by
          rw [sub_zero, sub_zero, div_pow]
          field_simp
        rw [hval] at hq
        apply hq.congr'
        filter_upwards [eventually_gt_atTop 0] with R hR
        rw [W28a_powint c hc k r R hrpos hR, W28a_powint c hc k R₀ R hR₀ hR]
        rfl
      · exact pow_lt_one₀ (div_nonneg hR₀.le hrpos.le) ((div_lt_one hrpos).2 hr)
          (Nat.succ_ne_zero k)
