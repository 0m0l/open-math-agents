import OMAStatements.S_mo_361618
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open OMA.S_mo_361618

namespace BrownianClock

noncomputable section

def leftRail (H : ℝ) : ℝ := -(8 * Real.exp H)

def rightRail (H : ℝ) : ℝ := 2 * (H + 4)

def railBound (H : ℝ) : ℝ := max (-leftRail H) (rightRail H)

def roofLipschitz (H : ℝ) : ℝ := 2 * Real.exp (H + railBound H)

theorem continuous_overlap : Continuous overlap :=
  continuous_id.min (continuous_const.sub continuous_id)

theorem overlap_range (s : ℝ) (hs : s ∈ Icc 0 2) : 0 ≤ overlap s ∧ overlap s ≤ 1 := by
  refine ⟨le_min hs.1 (sub_nonneg.mpr hs.2), ?_⟩
  by_cases h : s ≤ 1
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

theorem continuous_intensity (h : ℝ → ℝ) (hh : Continuous h) (z : ℝ) : Continuous (intensity h z) :=
  Real.continuous_exp.comp (hh.add (continuous_const.mul continuous_overlap))

theorem continuous_roof (h : ℝ → ℝ) (hh : Continuous h) : Continuous (roof h) := by
  have hJoint : Continuous (Function.uncurry (intensity h)) :=
    Real.continuous_exp.comp ((hh.comp continuous_snd).add (continuous_fst.mul (continuous_overlap.comp continuous_snd)))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJoint 0 2

theorem roof_strictMono (h : ℝ → ℝ) (hh : Continuous h) : StrictMono (roof h) := by
  intro z₁ z₂ hlt
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
    (continuous_intensity h hh z₁).continuousOn (continuous_intensity h hh z₂).continuousOn
  · intro s hs
    exact Real.exp_le_exp.mpr (add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_right hlt.le (overlap_range s ⟨hs.1.le, hs.2⟩).1))
  · refine ⟨1, by norm_num, ?_⟩
    simpa [intensity, overlap] using hlt

private theorem integral_exp_linear (k a b : ℝ) (hk : k ≠ 0) :
    (∫ s in a..b, Real.exp (k * s)) = (Real.exp (k * b) - Real.exp (k * a)) / k := by
  have hd (s : ℝ) : HasDerivAt (fun y => Real.exp (k * y) / k) (Real.exp (k * s)) s := by
    have hExp := (((hasDerivAt_id s).const_mul k).exp).div_const k
    simpa [id_eq, mul_comm, hk] using hExp
  have hc : Continuous (fun s => Real.exp (k * s)) := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]
  ring

private theorem overlap_exp_integral (K : ℝ) (hK : 0 < K) :
    (∫ s in (0 : ℝ)..2, Real.exp (-K * overlap s)) ≤ 2 / K := by
  have hf : Continuous (fun s => Real.exp (-K * overlap s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_overlap)
  have h₁ : (∫ s in (0 : ℝ)..1, Real.exp (-K * overlap s)) = ∫ s in (0 : ℝ)..1, Real.exp (-K * s) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro s hs
    change Real.exp (-K * overlap s) = Real.exp (-K * s)
    unfold overlap
    rw [min_eq_left (by linarith [hs.2])]
  have h₂ : (∫ s in (1 : ℝ)..2, Real.exp (-K * overlap s)) = ∫ s in (0 : ℝ)..1, Real.exp (-K * s) := by
    calc
      _ = ∫ s in (1 : ℝ)..2, Real.exp (-K * (2 - s)) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
        intro s hs
        change Real.exp (-K * overlap s) = Real.exp (-K * (2 - s))
        unfold overlap
        rw [min_eq_right (by linarith [hs.1])]
      _ = _ := by
        simpa only [sub_self, show (2 : ℝ) - 1 = 1 by norm_num] using
          intervalIntegral.integral_comp_sub_left (a := (1 : ℝ)) (b := 2) (fun s => Real.exp (-K * s)) 2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 1) (hf.intervalIntegrable 1 2),
    h₁, h₂, integral_exp_linear (-K) 0 1 (neg_ne_zero.mpr hK.ne'), mul_one, mul_zero, Real.exp_zero]
  have hpos : 0 < Real.exp (-K) := Real.exp_pos _
  calc
    _ = (2 - 2 * Real.exp (-K)) / K := by field_simp [hK.ne']; ring
    _ ≤ _ := (div_le_div_iff_of_pos_right hK).2 (by linarith)

theorem roof_left (h : ℝ → ℝ) (hh : Continuous h) (H : ℝ)
    (hb : ∀ s ∈ Icc (0 : ℝ) 2, |h s| ≤ H) : roof h (leftRail H) ≤ 1 / 4 := by
  let K := 8 * Real.exp H
  have hK : 0 < K := by dsimp [K]; positivity
  have he : Continuous (fun s => Real.exp (-K * overlap s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_overlap)
  calc
    roof h (leftRail H) ≤ ∫ s in (0 : ℝ)..2, Real.exp H * Real.exp (-K * overlap s) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_intensity h hh (leftRail H)).intervalIntegrable _ _) ((continuous_const.mul he).intervalIntegrable _ _)
      intro s hs
      change Real.exp (h s + -K * overlap s) ≤ Real.exp H * Real.exp (-K * overlap s)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (add_le_add ((le_abs_self _).trans (hb s hs)) (le_refl _))
    _ = Real.exp H * (∫ s in (0 : ℝ)..2, Real.exp (-K * overlap s)) := intervalIntegral.integral_const_mul _ _
    _ ≤ Real.exp H * (2 / K) := mul_le_mul_of_nonneg_left (overlap_exp_integral K hK) (Real.exp_pos _).le
    _ = _ := by dsimp [K]; field_simp [(Real.exp_pos H).ne']; norm_num

theorem roof_right (h : ℝ → ℝ) (hh : Continuous h) (H : ℝ) (hH : 0 ≤ H)
    (hb : ∀ s ∈ Icc (0 : ℝ) 2, |h s| ≤ H) : 2 ≤ roof h (rightRail H) := by
  have hRail : 0 ≤ rightRail H := by dsimp [rightRail]; linarith
  have hLower (s : ℝ) (hs : s ∈ Icc (1 / 2 : ℝ) 1) : Real.exp 4 ≤ intensity h (rightRail H) s := by
    apply Real.exp_le_exp.mpr
    have hs' : s ∈ Icc (0 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hhL := (abs_le.mp (hb s hs')).1
    have hO : (1 / 2 : ℝ) ≤ overlap s := le_min hs.1 (by linarith [hs.2])
    have hm := mul_le_mul_of_nonneg_left hO hRail
    dsimp [intensity, rightRail] at hm ⊢
    linarith
  have hInt : IntervalIntegrable (intensity h (rightRail H)) volume 0 2 :=
    (continuous_intensity h hh (rightRail H)).intervalIntegrable 0 2
  calc
    (2 : ℝ) ≤ (1 / 2 : ℝ) * Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    _ = ∫ _s in (1 / 2 : ℝ)..1, Real.exp 4 := by rw [intervalIntegral.integral_const]; norm_num
    _ ≤ ∫ s in (1 / 2 : ℝ)..1, intensity h (rightRail H) s :=
      intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_const)
        ((continuous_intensity h hh _).intervalIntegrable _ _) hLower
    _ ≤ roof h (rightRail H) := intervalIntegral.integral_mono_interval (by norm_num)
      (by norm_num) (by norm_num) (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) hInt

theorem rail_abs (H z : ℝ) (hz : z ∈ Icc (leftRail H) (rightRail H)) : |z| ≤ railBound H := by
  apply abs_le.mpr
  refine ⟨?_, hz.2.trans (le_max_right _ _)⟩
  have h := neg_le_neg (le_max_left (-leftRail H) (rightRail H))
  exact (by simpa only [railBound, neg_neg] using h : -railBound H ≤ leftRail H).trans hz.1

theorem joined_window_log (before bridge after : ℝ → ℝ) (hb₀ : bridge 0 = 0)
    (z s : ℝ) (hs : s ∈ Icc (0 : ℝ) 2) :
    joined before bridge after z (s + 1) - joined before bridge after z s =
      blockBase before bridge after s + z * overlap s := by
  by_cases h : s ≤ 1
  · have hMin : s ≤ 2 - s := by linarith
    by_cases hz : s = 0
    · subst s
      norm_num [joined, blockBase, overlap, hb₀]
    · have hp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hz)
      have hN : ¬ s + 1 ≤ 1 := by linarith
      have hUpper : s + 1 ≤ 2 := by linarith
      simp only [joined, blockBase, overlap, h, hN, hUpper, if_true, if_false, min_eq_left hMin,
        add_sub_cancel_right]
      ring
  · have hn : 1 < s := lt_of_not_ge h
    have hMin : 2 - s ≤ s := by linarith
    have hFirst : ¬ s + 1 ≤ 1 := by linarith
    have hSecond : ¬ s + 1 ≤ 2 := by linarith
    simp only [joined, blockBase, overlap, h, hFirst, hSecond, hs.2, if_true, if_false, min_eq_right hMin]
    rw [show s + 1 - 2 = s - 1 by ring]
    ring

theorem block_mass_eq_roof (before bridge after : ℝ → ℝ) (hb₀ : bridge 0 = 0) (z : ℝ) :
    blockMass before bridge after z = roof (blockBase before bridge after) z := by
  unfold blockMass roof
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  intro s hs
  change Real.exp (joined before bridge after z (s + 1) - joined before bridge after z s) = _
  rw [joined_window_log before bridge after hb₀ z s hs]
  rfl

theorem continuous_blockBase (before bridge after : ℝ → ℝ) (hx : Continuous before)
    (hz : Continuous bridge) (hy : Continuous after) (hz₀ : bridge 0 = 0) (hy₀ : after 0 = 0) :
    Continuous (blockBase before bridge after) := by
  unfold blockBase
  have hShift : Continuous (fun s : ℝ => s - 1) := continuous_id.sub continuous_const
  refine Continuous.if_le ((continuous_const.sub hx).add hz)
    ((continuous_const.sub (hz.comp hShift)).add (hy.comp hShift)) continuous_id continuous_const ?_
  intro s hs
  change s = 1 at hs
  subst s
  simp [hz₀, hy₀]

theorem blockBase_bound (before bridge after : ℝ → ℝ) (K : ℝ) (_hK : 0 ≤ K)
    (hBefore : ∀ s ∈ Icc (0 : ℝ) 1, |before s| ≤ K)
    (hBridge : ∀ s ∈ Icc (0 : ℝ) 1, |bridge s| ≤ K)
    (hAfter : ∀ s ∈ Icc (0 : ℝ) 1, |after s| ≤ K)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 2) : |blockBase before bridge after s| ≤ 3 * K := by
  unfold blockBase
  have habs (x y z : ℝ) : |x - y + z| ≤ |x| + |y| + |z| := by
    refine (abs_add_le (x - y) z).trans ?_
    have hd : |x - y| ≤ |x| + |y| := by simpa [sub_eq_add_neg] using abs_add_le x (-y)
    exact add_le_add hd le_rfl
  split
  · rename_i h
    refine (habs _ _ _).trans ?_
    linarith [hBefore 1 (by norm_num), hBefore s ⟨hs.1, h⟩, hBridge s ⟨hs.1, h⟩]
  · rename_i h
    have hs' : s - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [lt_of_not_ge h], by linarith [hs.2]⟩
    refine (habs _ _ _).trans ?_
    linarith [hBridge 1 (by norm_num), hBridge _ hs', hAfter _ hs']

theorem gaussian_density_lower (V : ℝ≥0) (H z : ℝ)
    (hz : z ∈ Icc (leftRail H) (rightRail H)) :
    gaussianPDFReal 0 V (railBound H) ≤ gaussianPDFReal 0 V z := by
  have hBound : |z| ≤ railBound H := rail_abs H z hz
  have hS : z ^ 2 ≤ railBound H ^ 2 := by
    rw [← sq_abs z]
    exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hBound)).2 hBound
  simp only [gaussianPDFReal_def, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hDen : (0 : ℝ) ≤ 2 * (V : ℝ) := by positivity
  exact div_le_div_of_nonneg_right (neg_le_neg hS) hDen

private def massSlope (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..2, overlap s * intensity h z s

private theorem continuous_massSlope (h : ℝ → ℝ) (hh : Continuous h) : Continuous (massSlope h) := by
  have hJoint : Continuous (Function.uncurry (fun z s => overlap s * intensity h z s)) :=
    (continuous_overlap.comp continuous_snd).mul
      (Real.continuous_exp.comp ((hh.comp continuous_snd).add (continuous_fst.mul (continuous_overlap.comp continuous_snd))))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJoint 0 2

private theorem derivative_intensity (h : ℝ → ℝ) (s z : ℝ) :
    HasDerivAt (fun θ => intensity h θ s) (overlap s * intensity h z s) z := by
  have h := ((((hasDerivAt_id z).mul_const (overlap s)).const_add (h s)).exp)
  simpa only [intensity, id_eq, one_mul, mul_one, mul_comm] using h

private theorem roof_derivative (h : ℝ → ℝ) (hh : Continuous h) (H : ℝ)
    (hb : ∀ s ∈ Icc (0 : ℝ) 2, |h s| ≤ H) (z : ℝ) : HasDerivAt (roof h) (massSlope h z) z := by
  let μ := volume.restrict (Ioc (0 : ℝ) 2)
  let J := Ioo (z - 1) (z + 1)
  let C := Real.exp (H + (|z| + 1))
  have hJ : J ∈ 𝓝 z := Ioo_mem_nhds (by linarith) (by linarith)
  have hFint : Integrable (intensity h z) μ :=
    ((continuous_intensity h hh z).intervalIntegrable 0 2).1
  have hFS (θ : ℝ) : Continuous (fun s => overlap s * intensity h θ s) :=
    continuous_overlap.mul (continuous_intensity h hh θ)
  have hBound : ∀ᵐ s ∂μ, ∀ θ ∈ J, ‖overlap s * intensity h θ s‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 2) measurableSet_Ioc] with s hs
    intro θ hθ
    have hs' : s ∈ Icc (0 : ℝ) 2 := ⟨hs.1.le, hs.2⟩
    have hO := overlap_range s hs'
    have hθb : |θ| ≤ |z| + 1 := by
      have h1 : |θ - z| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      calc
        |θ| = |θ - z + z| := by rw [sub_add_cancel]
        _ ≤ |θ - z| + |z| := abs_add_le _ _
        _ ≤ _ := by linarith
    have hMul : θ * overlap s ≤ |z| + 1 := by
      calc
        _ ≤ |θ| * overlap s := mul_le_mul_of_nonneg_right (le_abs_self _) hO.1
        _ ≤ |θ| := mul_le_of_le_one_right (abs_nonneg _) hO.2
        _ ≤ _ := hθb
    have hI : 0 ≤ intensity h θ s := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hO.1 hI)]
    calc
      _ ≤ intensity h θ s := mul_le_of_le_one_left (Real.exp_pos _).le hO.2
      _ ≤ _ := Real.exp_le_exp.mpr (add_le_add ((le_abs_self _).trans (hb s hs')) hMul)
  have hDeriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := intensity h) (F' := fun θ s => overlap s * intensity h θ s) (bound := fun _ => C) hJ
    (Eventually.of_forall fun θ => (continuous_intensity h hh θ).aestronglyMeasurable) hFint
    (hFS z).aestronglyMeasurable hBound (integrable_const _)
    (Eventually.of_forall fun s θ _ => derivative_intensity h s θ)).2
  have h0 : (0 : ℝ) ≤ 2 := by norm_num
  change HasDerivAt (fun θ => ∫ s in (0 : ℝ)..2, intensity h θ s)
    (∫ s in (0 : ℝ)..2, overlap s * intensity h z s) z
  simp only [intervalIntegral.integral_of_le h0]
  exact hDeriv

private theorem slope_nonneg (h : ℝ → ℝ) (z : ℝ) : 0 ≤ massSlope h z := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro s hs
  exact mul_nonneg (overlap_range s hs).1 (Real.exp_pos _).le

private theorem slope_le (h : ℝ → ℝ) (hh : Continuous h) (H z : ℝ)
    (hb : ∀ s ∈ Icc (0 : ℝ) 2, |h s| ≤ H) (hz : z ∈ Icc (leftRail H) (rightRail H)) :
    massSlope h z ≤ roofLipschitz H := by
  calc
    _ ≤ ∫ _ in (0 : ℝ)..2, Real.exp (H + railBound H) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_overlap.mul (continuous_intensity h hh z)).intervalIntegrable _ _) intervalIntegrable_const
      intro s hs
      have hO := overlap_range s hs
      have hz' : z * overlap s ≤ railBound H := by
        calc
          _ ≤ |z| * overlap s := mul_le_mul_of_nonneg_right (le_abs_self _) hO.1
          _ ≤ |z| := mul_le_of_le_one_right (abs_nonneg _) hO.2
          _ ≤ _ := rail_abs H z hz
      calc
        _ ≤ intensity h z s := mul_le_of_le_one_left (Real.exp_pos _).le hO.2
        _ ≤ _ := Real.exp_le_exp.mpr (add_le_add ((le_abs_self _).trans (hb s hs)) hz')
    _ = _ := by rw [intervalIntegral.integral_const]; simp [roofLipschitz]

private theorem gaussian_roof_borel (V : ℝ≥0) (hV : 0 < V) (h : ℝ → ℝ) (hh : Continuous h)
    (H : ℝ) (hH : 0 ≤ H) (hb : ∀ s ∈ Icc (0 : ℝ) 2, |h s| ≤ H) (S : Set ℝ) (hS : MeasurableSet S) :
    gaussianPDFReal 0 V (railBound H) / roofLipschitz H * volume.real (S ∩ Ioc 1 2) ≤
      (gaussianReal 0 V).real (roof h ⁻¹' S) := by
  let a := leftRail H
  let b := rightRail H
  let F := roof h
  let F' := massSlope h
  let κ := gaussianPDFReal 0 V (railBound H) / roofLipschitz H
  let Q := S ∩ Ioc (1 : ℝ) 2
  let E := Ioc a b ∩ F ⁻¹' Q
  have hQ : MeasurableSet Q := hS.inter measurableSet_Ioc
  have hQE : MeasurableSet (F ⁻¹' Q) := (continuous_roof h hh).measurable hQ
  have hab : a ≤ b := by dsimp [a, b, leftRail, rightRail]; linarith [Real.exp_pos H]
  have hFab : F a ≤ F b := (roof_strictMono h hh).monotone hab
  have hQsub : Q ⊆ Ioc (F a) (F b) := by
    intro y hy
    exact ⟨(roof_left h hh H hb).trans_lt (by linarith [hy.2.1]), hy.2.2.trans (roof_right h hh H hH hb)⟩
  have hOut : (∫ y in F a..F b, Q.indicator (fun _ : ℝ => (1 : ℝ)) y) = volume.real Q := by
    rw [intervalIntegral.integral_of_le hFab, setIntegral_indicator hQ, inter_eq_right.mpr hQsub]
    simp
  have hCoV := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := a) (b := b) (f := F) (f' := F')
    (g := Q.indicator (fun _ : ℝ => (1 : ℝ))) (continuous_roof h hh).continuousOn
    (fun z _ => roof_derivative h hh H hb z) (fun z _ => slope_nonneg h z)
  have hEqF : (fun z => (Q.indicator (fun _ : ℝ => (1 : ℝ)) ∘ F) z * F' z) =
      (F ⁻¹' Q).indicator F' := by
    funext z
    by_cases hz : F z ∈ Q <;> simp [hz]
  rw [hOut, hEqF, intervalIntegral.integral_of_le hab, setIntegral_indicator hQE] at hCoV
  have hL : 0 < roofLipschitz H := by unfold roofLipschitz; positivity
  have hδ := gaussianPDFReal_pos 0 V (railBound H) hV.ne'
  have hPos : 0 ≤ κ := div_nonneg hδ.le hL.le
  have hIntegrable : IntegrableOn F' E := (continuous_massSlope h hh).integrableOn_Icc.mono_set
    (inter_subset_left.trans Ioc_subset_Icc_self)
  have hPDF : Integrable (gaussianPDFReal 0 V) := integrable_gaussianPDFReal _ _
  have hCompare (z : ℝ) (hz : z ∈ E) : κ * F' z ≤ gaussianPDFReal 0 V z := by
    have hzRail : z ∈ Icc a b := ⟨hz.1.1.le, hz.1.2⟩
    calc
      _ ≤ κ * roofLipschitz H := mul_le_mul_of_nonneg_left (slope_le h hh H z hb hzRail) hPos
      _ = gaussianPDFReal 0 V (railBound H) := div_mul_cancel₀ _ hL.ne'
      _ ≤ _ := gaussian_density_lower V H z hzRail
  have hES : E ⊆ F ⁻¹' S := fun _ hz => hz.2.1
  calc
    _ = ∫ z in E, κ * F' z := by rw [integral_const_mul, hCoV]
    _ ≤ ∫ z in E, gaussianPDFReal 0 V z := setIntegral_mono_on (hIntegrable.const_mul _)
      hPDF.integrableOn (measurableSet_Ioc.inter hQE) hCompare
    _ ≤ ∫ z in F ⁻¹' S, gaussianPDFReal 0 V z :=
      setIntegral_mono_set hPDF.integrableOn (Eventually.of_forall (gaussianPDFReal_nonneg _ _)) hES.eventuallyLE
    _ = _ := by
      rw [Measure.real_def, gaussianReal_apply_eq_integral _ hV.ne',
        ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]

/-- Borel-set minorization for the common two-block mass component. -/
theorem gaussian_block_borel_minorization (V : ℝ≥0) (hV : 0 < V) (K : ℝ) (hK : 0 ≤ K) :
    ∃ η : ℝ, 0 < η ∧ ∀ (before bridge after : ℝ → ℝ),
      Continuous before → Continuous bridge → Continuous after → bridge 0 = 0 → after 0 = 0 →
      (∀ s ∈ Icc (0 : ℝ) 1, |before s| ≤ K) →
      (∀ s ∈ Icc (0 : ℝ) 1, |bridge s| ≤ K) →
      (∀ s ∈ Icc (0 : ℝ) 1, |after s| ≤ K) →
      ∀ S : Set ℝ, MeasurableSet S → η * volume.real (S ∩ Ioc (1 : ℝ) 2) ≤
        (gaussianReal 0 V).real (blockMass before bridge after ⁻¹' S) := by
  let H := 3 * K
  let δ := gaussianPDFReal 0 V (railBound H)
  have hδ : 0 < δ := gaussianPDFReal_pos _ _ _ hV.ne'
  have hLip : 0 < roofLipschitz H := by unfold roofLipschitz; positivity
  refine ⟨δ / roofLipschitz H, div_pos hδ hLip, ?_⟩
  intro before bridge after hc₁ hc₂ hc₃ hz₀ hy₀ h₁ h₂ h₃ S hS
  have hCont := continuous_blockBase before bridge after hc₁ hc₂ hc₃ hz₀ hy₀
  have hm := gaussian_roof_borel V hV (blockBase before bridge after) hCont H
    (by dsimp [H]; positivity) (blockBase_bound before bridge after K hK h₁ h₂ h₃) S hS
  have hEq : blockMass before bridge after = roof (blockBase before bridge after) :=
    funext (block_mass_eq_roof before bridge after hz₀)
  rw [hEq]
  exact hm

/-- Independent middle bridges and next even blocks give a product component in the
joint distribution of the added mass and the new latent state. -/
theorem gaussian_joint_minorization {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (νY : Measure Y) [IsFiniteMeasure νY] (νZ : Measure Z) [IsFiniteMeasure νZ]
    (SY : Set Y) (hSY : MeasurableSet SY) (SZ : Set Z) (hSZ : MeasurableSet SZ)
    (V : ℝ≥0) (hV : 0 < V) (K : ℝ) (hK : 0 ≤ K)
    (before : ℝ → ℝ) (bridge : Z → ℝ → ℝ) (after : Y → ℝ → ℝ)
    (hBefore : Continuous before) (hBeforeBound : ∀ s ∈ Icc (0 : ℝ) 1, |before s| ≤ K)
    (hBridge : ∀ z ∈ SZ, Continuous (bridge z) ∧ bridge z 0 = 0 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, |bridge z s| ≤ K)
    (hAfter : ∀ y ∈ SY, Continuous (after y) ∧ after y 0 = 0 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, |after y s| ≤ K)
    (hMeas : Measurable (massAndNext before bridge after)) :
    ∃ η : ℝ≥0∞, 0 < η ∧ η ≠ ∞ ∧ ∀ S : Set (Y × ℝ), MeasurableSet S →
      η * νZ SZ * ((νY.restrict SY).prod (volume.restrict (Ioc (1 : ℝ) 2))) S ≤
        (νY.prod (νZ.prod (gaussianReal 0 V))) ((massAndNext before bridge after) ⁻¹' S) := by
  obtain ⟨δ, hδ, hAll⟩ := gaussian_block_borel_minorization V hV K hK
  let η := ENNReal.ofReal δ
  let G := gaussianReal 0 V
  let W := volume.restrict (Ioc (1 : ℝ) 2)
  let F := massAndNext before bridge after
  have hη : 0 < η := ENNReal.ofReal_pos.mpr hδ
  have hηf : η ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨η, hη, hηf, fun S hS => ?_⟩
  have hWhole : MeasurableSet (F ⁻¹' S) := hMeas hS
  have hInner (y : Y) (hy : y ∈ SY) :
      η * νZ SZ * W (Prod.mk y ⁻¹' S) ≤ (νZ.prod G) (Prod.mk y ⁻¹' (F ⁻¹' S)) := by
    let Q := Prod.mk y ⁻¹' S
    let P := Prod.mk y ⁻¹' (F ⁻¹' S)
    have hQ : MeasurableSet Q := measurable_prodMk_left hS
    have hP : MeasurableSet P := measurable_prodMk_left hWhole
    have hPoint (z : Z) (hz : z ∈ SZ) : η * W Q ≤ G (Prod.mk z ⁻¹' P) := by
      have hY := hAfter y hy
      have hZ := hBridge z hz
      have h := hAll before (bridge z) (after y) hBefore hZ.1 hY.1 hZ.2.1 hY.2.1
        hBeforeBound hZ.2.2 hY.2.2 Q hQ
      have hFin : volume (Q ∩ Ioc (1 : ℝ) 2) ≠ ∞ :=
        ((measure_mono inter_subset_right).trans_lt (measure_Ioc_lt_top (μ := volume))).ne
      have hGFin : G (blockMass before (bridge z) (after y) ⁻¹' Q) ≠ ∞ := measure_ne_top _ _
      have h' := ENNReal.ofReal_le_ofReal h
      rw [ENNReal.ofReal_mul hδ.le, Measure.real_def, Measure.real_def,
        ENNReal.ofReal_toReal hFin, ENNReal.ofReal_toReal hGFin] at h'
      rw [show W Q = volume (Q ∩ Ioc (1 : ℝ) 2) from Measure.restrict_apply hQ]
      exact h'
    calc
      _ = ∫⁻ _ in SZ, η * W Q ∂νZ := by rw [setLIntegral_const]; ac_rfl
      _ ≤ ∫⁻ z in SZ, G (Prod.mk z ⁻¹' P) ∂νZ := by
        apply lintegral_mono_ae
        exact (ae_restrict_mem hSZ).mono hPoint
      _ ≤ ∫⁻ z, G (Prod.mk z ⁻¹' P) ∂νZ := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := (Measure.prod_apply hP).symm
  change (η * νZ SZ) * ((νY.restrict SY).prod W) S ≤ (νY.prod (νZ.prod G)) (F ⁻¹' S)
  rw [Measure.prod_apply hS, Measure.prod_apply hWhole,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hηf (measure_ne_top _ _))]
  calc
    _ ≤ ∫⁻ y in SY, (νZ.prod G) (Prod.mk y ⁻¹' (F ⁻¹' S)) ∂νY := by
      apply lintegral_mono_ae
      exact (ae_restrict_mem hSY).mono hInner
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem regenerated_measurable (R : Ω → ℝ) (hR : Measurable R) (c : ℝ) :
    MeasurableSet (regenerated R c) := hR measurableSet_Iic

private theorem profile_integral_limit (μ : Measure Ω) [IsFiniteMeasure μ]
    (R : Ω → ℝ) (hR : Measurable R) (f : ℝ → ℝ) (hf : Measurable f)
    (hBound : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (p : ℝ) (hLimit : Tendsto f atTop (𝓝 p)) :
    Tendsto (fun c => ∫ ω, restartedProfile f R c ω ∂μ) atTop (𝓝 (μ.real univ * p)) := by
  have hm (c : ℝ) : Measurable (restartedProfile f R c) :=
    (hf.comp (measurable_const.sub hR)).indicator (regenerated_measurable R hR c)
  have hNorm (c : ℝ) (ω : Ω) : ‖restartedProfile f R c ω‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs]
    by_cases h : ω ∈ regenerated R c
    · unfold restartedProfile
      rw [indicator_of_mem h, abs_of_nonneg (hBound _).1]
      exact (hBound _).2
    · simp [restartedProfile, indicator_of_notMem h]
  have hConv (ω : Ω) : Tendsto (fun c => restartedProfile f R c ω) atTop (𝓝 p) := by
    have hShift : Tendsto (fun c : ℝ => c - R ω) atTop atTop := by
      simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-R ω) tendsto_id
    refine (hLimit.comp hShift).congr' ?_
    filter_upwards [eventually_ge_atTop (R ω)] with c hc
    exact (indicator_of_mem hc _).symm
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := fun c ω => restartedProfile f R c ω) (f := fun _ => p) (fun _ => 1)
    (Eventually.of_forall fun c => (hm c).aestronglyMeasurable)
    (Eventually.of_forall fun c => Eventually.of_forall (hNorm c)) (integrable_const _)
    (Eventually.of_forall hConv)
  simpa only [integral_const, smul_eq_mul] using h

theorem before_regeneration_probability_vanishes (μ : Measure Ω) [IsFiniteMeasure μ]
    (R : Ω → ℝ) (hR : Measurable R) :
    Tendsto (fun c => μ.real (regenerated R c)ᶜ) atTop (𝓝 0) := by
  let g := fun c : ℝ => (regenerated R c)ᶜ.indicator (fun _ : Ω => (1 : ℝ))
  have hm (c : ℝ) : MeasurableSet (regenerated R c)ᶜ := (regenerated_measurable R hR c).compl
  have hNorm (c : ℝ) (ω : Ω) : ‖g c ω‖ ≤ (1 : ℝ) := by
    by_cases h : ω ∈ (regenerated R c)ᶜ <;> simp [g, h]
  have hConv (ω : Ω) : Tendsto (fun c => g c ω) atTop (𝓝 (0 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (R ω)] with c hc
    have h : ω ∈ regenerated R c := hc
    simp [g, h]
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := g) (f := fun _ => 0) (fun _ => 1)
    (Eventually.of_forall fun c => (measurable_const.indicator (hm c)).aestronglyMeasurable)
    (Eventually.of_forall fun c => Eventually.of_forall (hNorm c)) (integrable_const _)
    (Eventually.of_forall hConv)
  have hEq : (fun c => ∫ ω, g c ω ∂μ) = fun c => μ.real (regenerated R c)ᶜ := by
    funext c
    exact integral_indicator_one (hm c)
  rw [hEq] at h
  simpa only [integral_zero] using h

private theorem event_limit_after_restart (μ : Measure Ω) [IsFiniteMeasure μ]
    (R : Ω → ℝ) (hR : Measurable R) (f : ℝ → ℝ) (hf : Measurable f)
    (hBound : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (p : ℝ) (hLimit : Tendsto f atTop (𝓝 p))
    (S : Set Ω) (event : ℝ → Set Ω)
    (hRestart : ∀ c, μ.real (event c ∩ regenerated R c) = ∫ ω in S, restartedProfile f R c ω ∂μ) :
    Tendsto (fun c => μ.real (event c)) atTop (𝓝 (μ.real S * p)) := by
  have hLow : Tendsto (fun c => μ.real (event c ∩ regenerated R c)) atTop (𝓝 (μ.real S * p)) := by
    simp_rw [hRestart]
    simpa only [measureReal_restrict_apply_univ] using
      profile_integral_limit (μ.restrict S) R hR f hf hBound p hLimit
  have hUpper := hLow.add (before_regeneration_probability_vanishes μ R hR)
  rw [add_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hLow hUpper
    (fun c => measureReal_mono inter_subset_left (measure_ne_top _ _)) ?_
  intro c
  have hsub : event c ⊆ (event c ∩ regenerated R c) ∪ (regenerated R c)ᶜ := by
    intro ω hω
    by_cases h : ω ∈ regenerated R c
    · exact .inl ⟨hω, h⟩
    · exact .inr h
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

/-- A bounded renewal profile with a level limit decorrelates from all earlier events
that can be tested at the regeneration cut. -/
theorem restarted_events_decorrelate (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : Ω → ℝ) (hR : Measurable R) (f : ℝ → ℝ) (hf : Measurable f)
    (hBound : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (p : ℝ) (hLimit : Tendsto f atTop (𝓝 p))
    (A : Set Ω) (B : ℝ → Set Ω)
    (hRestartB : ∀ c, μ.real (B c ∩ regenerated R c) = ∫ ω, restartedProfile f R c ω ∂μ)
    (hRestartAB : ∀ c, μ.real ((A ∩ B c) ∩ regenerated R c) = ∫ ω in A, restartedProfile f R c ω ∂μ) :
    Tendsto (fun c => |μ.real (A ∩ B c) - μ.real A * μ.real (B c)|) atTop (𝓝 0) := by
  have hB : Tendsto (fun c => μ.real (B c)) atTop (𝓝 p) := by
    have h := event_limit_after_restart μ R hR f hf hBound p hLimit univ B
      (fun c => by rw [Measure.restrict_univ]; exact hRestartB c)
    simpa only [probReal_univ, one_mul] using h
  have hA := event_limit_after_restart μ R hR f hf hBound p hLimit A (fun c => A ∩ B c) hRestartAB
  have h := (hA.sub (hB.const_mul (μ.real A))).abs
  simpa only [sub_self, abs_zero] using h

/-- A short physical gap implies a large amount of mass in one fixed random window. -/
theorem large_level_short_physical_gap (μ : Measure Ω) [IsFiniteMeasure μ]
    (clock inverse : Ω → ℝ → ℝ) (b L : ℝ)
    (hMono : ∀ ω, StrictMono (clock ω)) (hInverse : ∀ ω c, clock ω (inverse ω c) = c)
    (hMass : Measurable (fun ω => clock ω (inverse ω b + L) - b)) :
    Tendsto (fun c => μ.real {ω | inverse ω c ≤ inverse ω b + L}) atTop (𝓝 0) := by
  let R := fun ω => clock ω (inverse ω b + L) - b
  have hShift : Tendsto (fun c : ℝ => c - b - 1) atTop atTop := by
    simpa only [sub_eq_add_neg, add_assoc, id_eq] using
      tendsto_atTop_add_const_right atTop (-b + -1) tendsto_id
  have hBad := (before_regeneration_probability_vanishes μ R hMass).comp hShift
  refine squeeze_zero (fun _ => measureReal_nonneg) ?_ hBad
  intro c
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω h
  have hraw := (hMono ω).monotone h
  rw [hInverse ω c] at hraw
  change ¬R ω ≤ c - b - 1
  dsimp [R]
  linarith

end

end BrownianClock

theorem OMA.solution : type_of% @OMA.S_mo_361618.main := by
  refine ⟨BrownianClock.block_mass_eq_roof, fun V hV K hK => BrownianClock.gaussian_block_borel_minorization V hV K hK,
    ?_, ?_, ?_⟩
  · intro Y Z _ _ νY _ νZ _ SY hSY SZ hSZ V hV K hK before bridge after hBefore hBeforeBound hBridge hAfter hMeas
    exact BrownianClock.gaussian_joint_minorization νY νZ SY hSY SZ hSZ V hV K hK before bridge after
      hBefore hBeforeBound hBridge hAfter hMeas
  · intro Ω _ μ _ clock inverse b L hMono hInverse hMass
    exact BrownianClock.large_level_short_physical_gap μ clock inverse b L hMono hInverse hMass
  · intro Ω _ μ _ R hR f hf hBound p hLimit A B hB hAB
    exact BrownianClock.restarted_events_decorrelate μ R hR f hf hBound p hLimit A B hB hAB
