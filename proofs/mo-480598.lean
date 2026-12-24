import OMAStatements.S_mo_480598
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open OMA.S_mo_480598

namespace OMA.P_mo_480598

noncomputable def coeff (s : ℝ) (n : ℕ) : ℝ :=
  (∏ k ∈ Finset.range n, ((1 / s + (k : ℝ)) * (1 - 1 / s + (k : ℝ)))) /
    ((n.factorial : ℝ) ^ 2)

lemma hyp2F1_eq_tsum (s α : ℝ) :
    hyp2F1 s α = ∑' n : ℕ, coeff s n * α ^ n := rfl

lemma coeff_zero (s : ℝ) : coeff s 0 = 1 := by
  simp [coeff]

lemma coeff_succ (s : ℝ) (n : ℕ) :
    coeff s (n + 1) =
      coeff s n * ((1 / s + (n : ℝ)) * (1 - 1 / s + (n : ℝ))) / (((n : ℝ) + 1) ^ 2) := by
  simp only [coeff, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have hfac : ((n.factorial : ℝ) ^ 2) ≠ 0 := by positivity
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

lemma coeff_pos {s : ℝ} (hs : 1 < s) (n : ℕ) : 0 < coeff s n := by
  unfold coeff
  refine div_pos (Finset.prod_pos ?_) (by positivity)
  intro k _
  have h1 : 0 < 1 / s := by positivity
  have h2 : 0 < 1 - 1 / s := sub_pos.mpr ((div_lt_one (by linarith)).mpr hs)
  positivity

lemma coeff_le_one {s : ℝ} (hs : 1 < s) (n : ℕ) : coeff s n ≤ 1 := by
  induction n with
  | zero => simp [coeff_zero]
  | succ n ih =>
    rw [coeff_succ]
    have hnum_le : (1 / s + (n : ℝ)) * (1 - 1 / s + (n : ℝ)) ≤ ((n : ℝ) + 1) ^ 2 := by
      have hsq : 0 ≤ (1 / s - 1 / 2) ^ 2 := sq_nonneg _
      nlinarith
    have hnum_nonneg : 0 ≤ (1 / s + (n : ℝ)) * (1 - 1 / s + (n : ℝ)) := by
      have h1 : 0 < 1 / s := by positivity
      have h2 : 0 < 1 - 1 / s := sub_pos.mpr ((div_lt_one (by linarith)).mpr hs)
      positivity
    rw [div_le_one (by positivity)]
    nlinarith [coeff_pos hs n]

lemma summable_hyp2F1 {s α : ℝ} (hs : 1 < s) (hα : |α| < 1) :
    Summable (fun n : ℕ => coeff s n * α ^ n) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg α) hα) ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (coeff_pos hs n)]
  calc
    coeff s n * |α| ^ n ≤ 1 * |α| ^ n := by
      gcongr
      exact coeff_le_one hs n
    _ = |α| ^ n := one_mul _

lemma one_le_hyp2F1 {s α : ℝ} (hs : 1 < s) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    1 ≤ hyp2F1 s α := by
  rw [hyp2F1_eq_tsum]
  have hsum := summable_hyp2F1 hs (abs_lt.mpr ⟨by linarith, hα1⟩)
  have h0 : coeff s 0 * α ^ 0 = 1 := by simp [coeff_zero]
  rw [← h0]
  refine hsum.le_tsum 0 (fun n _ => ?_)
  exact mul_nonneg (coeff_pos hs n).le (pow_nonneg hα0 n)

lemma hyp2F1_strictMonoOn {s : ℝ} (hs : 1 < s) :
    StrictMonoOn (hyp2F1 s) (Set.Ico (0 : ℝ) 1) := by
  intro a ha b hb hab
  simp only [Set.mem_Ico] at ha hb
  rw [hyp2F1_eq_tsum, hyp2F1_eq_tsum]
  have hsa := summable_hyp2F1 hs (abs_lt.mpr ⟨by linarith, ha.2⟩)
  have hsb := summable_hyp2F1 hs (abs_lt.mpr ⟨by linarith, hb.2⟩)
  refine hsa.tsum_lt_tsum (i := 1) (fun n => ?_) ?_ hsb
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1 hab.le n) (coeff_pos hs n).le
  · simp only [pow_one]
    exact mul_lt_mul_of_pos_left hab (coeff_pos hs 1)

lemma multiplier_props {s : ℝ} (hs : 1 < s) :
    (∀ α ∈ Set.Ioo (0 : ℝ) 1,
      1 ≤ hyp2F1 s α ∧ 0 < multiplier s α ∧ multiplier s (1 - α) = (multiplier s α)⁻¹) ∧
    multiplier s (1 / 2) = 1 ∧
    StrictMonoOn (multiplier s) (Set.Ioo (0 : ℝ) 1) ∧
    (∀ α₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ α₂ ∈ Set.Ioo (0 : ℝ) 1,
      4 * α₁ * (1 - α₁) = 4 * α₂ * (1 - α₂) →
        multiplier s α₁ = multiplier s α₂ ∨ multiplier s α₁ = (multiplier s α₂)⁻¹) := by
  have hmain1 : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      1 ≤ hyp2F1 s α ∧ 0 < multiplier s α ∧ multiplier s (1 - α) = (multiplier s α)⁻¹ := by
    intro α hα
    have hα' : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
    have hF1 : 1 ≤ hyp2F1 s α := one_le_hyp2F1 hs hα.1.le hα.2
    have hF2 : 1 ≤ hyp2F1 s (1 - α) := one_le_hyp2F1 hs hα'.1.le hα'.2
    refine ⟨hF1, div_pos (by linarith) (by linarith), ?_⟩
    simp only [multiplier, sub_sub_cancel, inv_div]
  refine ⟨hmain1, ?_, ?_, ?_⟩
  · have hpos : 0 < hyp2F1 s (1 / 2) := by
      linarith [(hmain1 (1 / 2) (by norm_num)).1]
    simp only [multiplier, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_self hpos.ne']
  · intro a ha b hb hab
    have hmono := hyp2F1_strictMonoOn hs
    have hF_ab : hyp2F1 s a < hyp2F1 s b :=
      hmono ⟨ha.1.le, ha.2⟩ ⟨hb.1.le, hb.2⟩ hab
    have hF_rev : hyp2F1 s (1 - b) < hyp2F1 s (1 - a) :=
      hmono ⟨by linarith [hb.2], by linarith [hb.1]⟩
        ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
    have hFb1 : 0 < hyp2F1 s (1 - b) := by
      linarith [(hmain1 (1 - b) ⟨by linarith [hb.2], by linarith [hb.1]⟩).1]
    have hFa1 : 0 < hyp2F1 s (1 - a) := by
      linarith [(hmain1 (1 - a) ⟨by linarith [ha.2], by linarith [ha.1]⟩).1]
    simp only [multiplier]
    calc
      hyp2F1 s a / hyp2F1 s (1 - a) < hyp2F1 s b / hyp2F1 s (1 - a) :=
        div_lt_div_of_pos_right hF_ab hFa1
      _ < hyp2F1 s b / hyp2F1 s (1 - b) :=
        div_lt_div_of_pos_left (by linarith [(hmain1 b hb).1]) hFb1 hF_rev
  · intro α₁ h₁ α₂ h₂ heq
    have hprod : (α₁ - α₂) * (α₁ + α₂ - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h | h
    · left; rw [sub_eq_zero.mp h]
    · right
      have h12 : α₁ = 1 - α₂ := by linarith
      rw [h12, (hmain1 α₂ h₂).2.2]

noncomputable def hyp2F1' (s α : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1) * coeff s (n + 1) * α ^ n

noncomputable def hyp2F1'' (s α : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 2) * ((n : ℝ) + 1) * coeff s (n + 2) * α ^ n

lemma summable_hyp2F1' {s α : ℝ} (hs : 1 < s) (hα : |α| < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * coeff s (n + 1) * α ^ n) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * |α| ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (r := |α|) (by simpa using hα)
  have h0 : Summable (fun n : ℕ => |α| ^ n) :=
    summable_geometric_of_lt_one (abs_nonneg α) hα
  have hbound : Summable (fun n : ℕ => ((n : ℝ) + 1) * |α| ^ n) := by
    simpa [add_mul, pow_one] using h1.add h0
  refine Summable.of_norm_bounded hbound (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), abs_of_pos (coeff_pos hs (n + 1))]
  calc
    ((n : ℝ) + 1) * coeff s (n + 1) * |α| ^ n
      ≤ ((n : ℝ) + 1) * 1 * |α| ^ n := by
          gcongr
          exact coeff_le_one hs (n + 1)
    _ = ((n : ℝ) + 1) * |α| ^ n := by ring

lemma summable_hyp2F1'' {s α : ℝ} (hs : 1 < s) (hα : |α| < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 2) * ((n : ℝ) + 1) * coeff s (n + 2) * α ^ n) := by
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 (r := |α|) (by simpa using hα)
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := |α|) (by simpa using hα)
  have h0 := summable_geometric_of_lt_one (abs_nonneg α) hα
  have hbound : Summable (fun n : ℕ => ((n : ℝ) + 2) * ((n : ℝ) + 1) * |α| ^ n) := by
    have : (fun n : ℕ => ((n : ℝ) + 2) * ((n : ℝ) + 1) * |α| ^ n) =
        fun n : ℕ => ((n : ℝ) ^ 2 * |α| ^ n + 3 * ((n : ℝ) ^ 1 * |α| ^ n)) + 2 * |α| ^ n := by
      ext n; ring
    rw [this]
    exact (h2.add (h1.mul_left 3)).add (h0.mul_left 2)
  refine Summable.of_norm_bounded hbound (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 2) * ((n : ℝ) + 1)),
    abs_of_pos (coeff_pos hs (n + 2))]
  calc
    ((n : ℝ) + 2) * ((n : ℝ) + 1) * coeff s (n + 2) * |α| ^ n
      ≤ ((n : ℝ) + 2) * ((n : ℝ) + 1) * 1 * |α| ^ n := by
          gcongr
          exact coeff_le_one hs (n + 2)
    _ = ((n : ℝ) + 2) * ((n : ℝ) + 1) * |α| ^ n := by ring

lemma hasDerivAt_hyp2F1 {s α : ℝ} (hs : 1 < s) (hα : α ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (hyp2F1 s) (hyp2F1' s α) α := by
  have hα_abs : |α| < 1 := abs_lt.mpr hα
  obtain ⟨r, hαr_abs, hr1⟩ : ∃ r : ℝ, |α| < r ∧ r < 1 :=
    ⟨(|α| + 1) / 2, by linarith, by linarith⟩
  have hr0 : 0 < r := (abs_nonneg α).trans_lt hαr_abs
  have hαr : α ∈ Set.Ioo (-r) r := abs_lt.mp hαr_abs
  have hu : Summable (fun n : ℕ => ((n : ℝ) + 1) * coeff s (n + 1) * r ^ n) :=
    summable_hyp2F1' hs (by rw [abs_of_pos hr0]; exact hr1)
  have hy0 : (0 : ℝ) ∈ Set.Ioo (-r) r := by rw [Set.mem_Ioo, ← abs_lt, abs_zero]; exact hr0
  have hg0 : Summable (fun n : ℕ => coeff s (n + 1) * (0 : ℝ) ^ (n + 1)) := by
    simp [summable_zero]
  have htsum := hasDerivAt_tsum_of_isPreconnected
    (g := fun n : ℕ => fun y : ℝ => coeff s (n + 1) * y ^ (n + 1))
    (g' := fun n : ℕ => fun y : ℝ => ((n : ℝ) + 1) * coeff s (n + 1) * y ^ n)
    hu isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => ((hasDerivAt_pow (n + 1) y).const_mul (coeff s (n + 1))).congr_deriv (by
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]; ring))
    (fun n y hy => by
      have hyr : |y| < r := abs_lt.mpr hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
        abs_of_pos (coeff_pos hs (n + 1))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hyr.le n)
        (mul_nonneg (by positivity) (coeff_pos hs (n + 1)).le))
    hy0 hg0 hαr
  have hderiv :
      HasDerivAt (fun y => 1 + ∑' n : ℕ, coeff s (n + 1) * y ^ (n + 1)) (hyp2F1' s α) α := by
    simpa [hyp2F1'] using htsum.const_add (1 : ℝ)
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hαr] with y hy
  have hy_abs : |y| < 1 := (abs_lt.mpr hy).trans hr1
  rw [hyp2F1_eq_tsum, (summable_hyp2F1 hs hy_abs).tsum_eq_zero_add]
  simp [coeff_zero]

lemma hasDerivAt_hyp2F1' {s α : ℝ} (hs : 1 < s) (hα : α ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (hyp2F1' s) (hyp2F1'' s α) α := by
  have hα_abs : |α| < 1 := abs_lt.mpr hα
  obtain ⟨r, hαr_abs, hr1⟩ : ∃ r : ℝ, |α| < r ∧ r < 1 :=
    ⟨(|α| + 1) / 2, by linarith, by linarith⟩
  have hr0 : 0 < r := (abs_nonneg α).trans_lt hαr_abs
  have hαr : α ∈ Set.Ioo (-r) r := abs_lt.mp hαr_abs
  have hu : Summable (fun n : ℕ => ((n : ℝ) + 2) * ((n : ℝ) + 1) * coeff s (n + 2) * r ^ n) :=
    summable_hyp2F1'' hs (by rw [abs_of_pos hr0]; exact hr1)
  have hy0 : (0 : ℝ) ∈ Set.Ioo (-r) r := by rw [Set.mem_Ioo, ← abs_lt, abs_zero]; exact hr0
  have hg0 : Summable (fun n : ℕ => ((n : ℝ) + 2) * coeff s (n + 2) * (0 : ℝ) ^ (n + 1)) := by
    simp [summable_zero]
  have htsum := hasDerivAt_tsum_of_isPreconnected
    (g := fun n : ℕ => fun y : ℝ => ((n : ℝ) + 2) * coeff s (n + 2) * y ^ (n + 1))
    (g' := fun n : ℕ => fun y : ℝ => ((n : ℝ) + 2) * ((n : ℝ) + 1) * coeff s (n + 2) * y ^ n)
    hu isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => ((hasDerivAt_pow (n + 1) y).const_mul (((n : ℝ) + 2) * coeff s (n + 2))).congr_deriv
      (by simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]; ring))
    (fun n y hy => by
      have hyr : |y| < r := abs_lt.mpr hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 2) * ((n : ℝ) + 1)),
        abs_of_pos (coeff_pos hs (n + 2))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hyr.le n)
        (mul_nonneg (by positivity) (coeff_pos hs (n + 2)).le))
    hy0 hg0 hαr
  have hderiv :
      HasDerivAt
        (fun y => coeff s 1 + ∑' n : ℕ, ((n : ℝ) + 2) * coeff s (n + 2) * y ^ (n + 1))
        (hyp2F1'' s α) α := by
    simpa [hyp2F1''] using htsum.const_add (coeff s 1)
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hαr] with y hy
  have hy_abs : |y| < 1 := (abs_lt.mpr hy).trans hr1
  rw [hyp2F1', (summable_hyp2F1' hs hy_abs).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_mul, pow_zero, mul_one, Nat.cast_add, Nat.cast_one]
  congr 2
  ext n
  ring

lemma deriv_hyp2F1_eq {s α : ℝ} (hs : 1 < s) (hα : α ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (hyp2F1 s) α = hyp2F1' s α :=
  (hasDerivAt_hyp2F1 hs hα).deriv

lemma deriv_deriv_hyp2F1_eq {s α : ℝ} (hs : 1 < s) (hα : α ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (deriv (hyp2F1 s)) α = hyp2F1'' s α := by
  have hev : deriv (hyp2F1 s) =ᶠ[nhds α] hyp2F1' s := by
    filter_upwards [isOpen_Ioo.mem_nhds hα] with y hy
    exact deriv_hyp2F1_eq hs hy
  rw [hev.deriv_eq, (hasDerivAt_hyp2F1' hs hα).deriv]

lemma hyp2F1_ode_raw {s α : ℝ} (hs : 1 < s) (hα : |α| < 1) :
    α * (1 - α) * hyp2F1'' s α + (1 - 2 * α) * hyp2F1' s α -
      (1 / s) * (1 - 1 / s) * hyp2F1 s α = 0 := by
  have hs0 := summable_hyp2F1 hs hα
  have hs1 := summable_hyp2F1' hs hα
  have hs2 := summable_hyp2F1'' hs hα
  have h_a_d2 :
      α * hyp2F1'' s α = ∑' n : ℕ, ((n : ℝ) + 1) * (n : ℝ) * coeff s (n + 1) * α ^ n := by
    have hs_shift : Summable (fun n : ℕ => ((n : ℝ) + 1) * (n : ℝ) * coeff s (n + 1) * α ^ n) := by
      rw [← summable_nat_add_iff 1]
      have : (fun n : ℕ => (((n + 1 : ℕ) : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) * coeff s (n + 2) *
          α ^ (n + 1)) =
          fun n : ℕ => α * (((n : ℝ) + 2) * ((n : ℝ) + 1) * coeff s (n + 2) * α ^ n) := by
        ext n; push_cast; ring
      rw [this]
      exact hs2.mul_left α
    rw [hs_shift.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, pow_zero, zero_add, Nat.cast_add, Nat.cast_one,
      hyp2F1'', ← hs2.tsum_mul_left]
    congr 1; ext n; ring
  have h_a2_d2 :
      α ^ 2 * hyp2F1'' s α =
        ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * coeff s n * α ^ n := by
    have hs_shift : Summable (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * coeff s n * α ^ n) := by
      rw [← summable_nat_add_iff 2]
      have : (fun n : ℕ => ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * coeff s (n + 2) *
          α ^ (n + 2)) =
          fun n : ℕ => α ^ 2 * (((n : ℝ) + 2) * ((n : ℝ) + 1) * coeff s (n + 2) * α ^ n) := by
        ext n; push_cast; ring
      rw [this]
      exact hs2.mul_left (α ^ 2)
    rw [hs_shift.tsum_eq_zero_add,
      (by rw [← summable_nat_add_iff 1] at hs_shift; exact hs_shift :
        Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * coeff s (n + 1) *
          α ^ (n + 1))).tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, pow_zero, zero_add, Nat.cast_one, sub_self, mul_zero,
      hyp2F1'', ← hs2.tsum_mul_left]
    congr 1; ext n; push_cast; ring
  have h_a_d1 :
      2 * α * hyp2F1' s α = ∑' n : ℕ, 2 * (n : ℝ) * coeff s n * α ^ n := by
    have hs_shift : Summable (fun n : ℕ => 2 * (n : ℝ) * coeff s n * α ^ n) := by
      rw [← summable_nat_add_iff 1]
      have : (fun n : ℕ => 2 * ((n + 1 : ℕ) : ℝ) * coeff s (n + 1) * α ^ (n + 1)) =
          fun n : ℕ => (2 * α) * (((n : ℝ) + 1) * coeff s (n + 1) * α ^ n) := by
        ext n; push_cast; ring
      rw [this]
      exact hs1.mul_left (2 * α)
    rw [hs_shift.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, pow_zero, zero_add, hyp2F1',
      ← hs1.tsum_mul_left]
    congr 1; ext n; push_cast; ring
  have h_ab_F :
      (1 / s) * (1 - 1 / s) * hyp2F1 s α =
        ∑' n : ℕ, (1 / s) * (1 - 1 / s) * coeff s n * α ^ n := by
    rw [hyp2F1_eq_tsum, ← hs0.tsum_mul_left]
    congr 1; ext n; ring
  have hs_a_d2 : Summable (fun n : ℕ => ((n : ℝ) + 1) * (n : ℝ) * coeff s (n + 1) * α ^ n) := by
    rw [← summable_nat_add_iff 1]
    have : (fun n : ℕ => (((n + 1 : ℕ) : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) * coeff s (n + 2) *
        α ^ (n + 1)) =
        fun n : ℕ => α * (((n : ℝ) + 2) * ((n : ℝ) + 1) * coeff s (n + 2) * α ^ n) := by
      ext n; push_cast; ring
    rw [this]
    exact hs2.mul_left α
  have hs_a2_d2 : Summable (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * coeff s n * α ^ n) := by
    rw [← summable_nat_add_iff 2]
    have : (fun n : ℕ => ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * coeff s (n + 2) *
        α ^ (n + 2)) =
        fun n : ℕ => α ^ 2 * (((n : ℝ) + 2) * ((n : ℝ) + 1) * coeff s (n + 2) * α ^ n) := by
      ext n; push_cast; ring
    rw [this]
    exact hs2.mul_left (α ^ 2)
  have hs_a_d1 : Summable (fun n : ℕ => 2 * (n : ℝ) * coeff s n * α ^ n) := by
    rw [← summable_nat_add_iff 1]
    have : (fun n : ℕ => 2 * ((n + 1 : ℕ) : ℝ) * coeff s (n + 1) * α ^ (n + 1)) =
        fun n : ℕ => (2 * α) * (((n : ℝ) + 1) * coeff s (n + 1) * α ^ n) := by
      ext n; push_cast; ring
    rw [this]
    exact hs1.mul_left (2 * α)
  have hs_ab_F : Summable (fun n : ℕ => (1 / s) * (1 - 1 / s) * coeff s n * α ^ n) := by
    have : (fun n : ℕ => (1 / s) * (1 - 1 / s) * coeff s n * α ^ n) =
        fun n : ℕ => ((1 / s) * (1 - 1 / s)) * (coeff s n * α ^ n) := by
      ext n; ring
    rw [this]
    exact hs0.mul_left _
  calc
    α * (1 - α) * hyp2F1'' s α + (1 - 2 * α) * hyp2F1' s α -
        (1 / s) * (1 - 1 / s) * hyp2F1 s α
      = (α * hyp2F1'' s α - α ^ 2 * hyp2F1'' s α) + (hyp2F1' s α - 2 * α * hyp2F1' s α) -
          (1 / s) * (1 - 1 / s) * hyp2F1 s α := by ring
    _ = ((∑' n : ℕ, ((n : ℝ) + 1) * (n : ℝ) * coeff s (n + 1) * α ^ n) -
          (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * coeff s n * α ^ n)) +
          ((∑' n : ℕ, ((n : ℝ) + 1) * coeff s (n + 1) * α ^ n) -
            (∑' n : ℕ, 2 * (n : ℝ) * coeff s n * α ^ n)) -
          (∑' n : ℕ, (1 / s) * (1 - 1 / s) * coeff s n * α ^ n) := by
        rw [h_a_d2, h_a2_d2, h_a_d1, h_ab_F]; rfl
    _ = ∑' n : ℕ,
          ((((n : ℝ) + 1) * (n : ℝ) * coeff s (n + 1) * α ^ n -
            (n : ℝ) * ((n : ℝ) - 1) * coeff s n * α ^ n) +
           (((n : ℝ) + 1) * coeff s (n + 1) * α ^ n -
            2 * (n : ℝ) * coeff s n * α ^ n) -
           (1 / s) * (1 - 1 / s) * coeff s n * α ^ n) := by
        rw [← hs_a_d2.tsum_sub hs_a2_d2, ← hs1.tsum_sub hs_a_d1,
          ← (hs_a_d2.sub hs_a2_d2).tsum_add (hs1.sub hs_a_d1),
          ← ((hs_a_d2.sub hs_a2_d2).add (hs1.sub hs_a_d1)).tsum_sub hs_ab_F]
    _ = ∑' _ : ℕ, (0 : ℝ) := by
        congr 1; ext n
        have hc := coeff_succ s n
        have hn1 : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
        have hmul : ((n : ℝ) + 1) ^ 2 * coeff s (n + 1) =
            coeff s n * ((1 / s + (n : ℝ)) * (1 - 1 / s + (n : ℝ))) := by
          rw [hc]; field_simp
        linear_combination hmul * α ^ n
    _ = 0 := tsum_zero

lemma hyp2F1_ode {s α : ℝ} (hs : 1 < s) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    α * (1 - α) * deriv (deriv (hyp2F1 s)) α + (1 - 2 * α) * deriv (hyp2F1 s) α -
      (1 / s) * (1 - 1 / s) * hyp2F1 s α = 0 := by
  have hI : α ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
  rw [deriv_hyp2F1_eq hs hI, deriv_deriv_hyp2F1_eq hs hI]
  exact hyp2F1_ode_raw hs (abs_lt.mpr hI)

lemma wronskian_const {s : ℝ} (hs : 1 < s) :
    ∃ W : ℝ, ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      α * (1 - α) *
        (deriv (hyp2F1 s) α * hyp2F1 s (1 - α) +
          hyp2F1 s α * deriv (hyp2F1 s) (1 - α)) = W := by
  let Wfn : ℝ → ℝ := fun α =>
    α * (1 - α) *
      (deriv (hyp2F1 s) α * hyp2F1 s (1 - α) + hyp2F1 s α * deriv (hyp2F1 s) (1 - α))
  let Wsm : ℝ → ℝ := fun α =>
    α * (1 - α) *
      (hyp2F1' s α * hyp2F1 s (1 - α) + hyp2F1 s α * hyp2F1' s (1 - α))
  have hsm : ∀ α ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Wsm 0 α := by
    intro α hα
    have hI : α ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
    have hI' : 1 - α ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
    have hF := hasDerivAt_hyp2F1 hs hI
    have hF' := hasDerivAt_hyp2F1' hs hI
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) α := by
      have hd := (hasDerivAt_id α).const_sub (1 : ℝ)
      simpa using hd
    have hG : HasDerivAt (fun x => hyp2F1 s (1 - x)) (hyp2F1' s (1 - α) * (-1)) α :=
      (hasDerivAt_hyp2F1 hs hI').comp α hsub
    have hG' : HasDerivAt (fun x => hyp2F1' s (1 - x)) (hyp2F1'' s (1 - α) * (-1)) α :=
      (hasDerivAt_hyp2F1' hs hI').comp α hsub
    have hpoly : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 * (1 - α) + α * (-1)) α :=
      (hasDerivAt_id α).mul hsub
    have hinner := (hF'.mul hG).add (hF.mul hG')
    have hW := hpoly.mul hinner
    have hode1 := hyp2F1_ode_raw hs (abs_lt.mpr hI)
    have hode2 := hyp2F1_ode_raw hs (abs_lt.mpr hI')
    refine hW.congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply]
    linear_combination (hyp2F1 s (1 - α)) * hode1 - (hyp2F1 s α) * hode2
  have hWfn_deriv : ∀ α ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Wfn 0 α := by
    intro α hα
    refine (hsm α hα).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hα] with x hx
    have hxI : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hxI' : 1 - x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simp only [Wfn, Wsm, deriv_hyp2F1_eq hs hxI, deriv_hyp2F1_eq hs hxI']
  exact isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun α hα => (hWfn_deriv α hα).differentiableAt.differentiableWithinAt)
    (fun α hα => (hWfn_deriv α hα).deriv)

lemma agmStep_one_ordered {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (agmStep (a, b)).2 ∧ (agmStep (a, b)).2 ≤ (agmStep (a, b)).1 := by
  simp only [agmStep]
  refine ⟨Real.sqrt_pos.mpr (mul_pos ha hb), ?_⟩
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_nonneg (a - b)]

lemma agmStep_iter_ordered {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    0 < (agmStep^[k + 1] (a, b)).2 ∧
      (agmStep^[k + 1] (a, b)).2 ≤ (agmStep^[k + 1] (a, b)).1 := by
  induction k with
  | zero => simpa using agmStep_one_ordered ha hb
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact agmStep_one_ordered (ih.1.trans_le ih.2) ih.1

lemma agmStep_iter_monotone {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Antitone (fun k : ℕ => (agmStep^[k + 1] (a, b)).1) ∧
      Monotone (fun k : ℕ => (agmStep^[k + 1] (a, b)).2) := by
  refine ⟨antitone_nat_of_succ_le (fun k => ?_), monotone_nat_of_le_succ (fun k => ?_)⟩
  · have h := agmStep_iter_ordered ha hb k
    rw [Function.iterate_succ_apply']
    simp only [agmStep]
    linarith [h.2]
  · have h := agmStep_iter_ordered ha hb k
    conv_rhs => rw [Function.iterate_succ_apply']
    simp only [agmStep]
    rw [Real.le_sqrt (h.1.le) (mul_nonneg (h.1.le.trans h.2) h.1.le)]
    nlinarith [h.1, h.2]

lemma agmStep_iter_gap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    (agmStep^[k + 1] (a, b)).1 - (agmStep^[k + 1] (a, b)).2 ≤
      ((agmStep^[1] (a, b)).1 - (agmStep^[1] (a, b)).2) / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := agmStep_iter_ordered ha hb k
    have hle_sqrt : (agmStep^[k + 1] (a, b)).2 ≤
        Real.sqrt ((agmStep^[k + 1] (a, b)).1 * (agmStep^[k + 1] (a, b)).2) := by
      rw [Real.le_sqrt hk.1.le (mul_nonneg (hk.1.le.trans hk.2) hk.1.le)]
      nlinarith [hk.1, hk.2]
    have hstep_eq : agmStep^[k + 1 + 1] (a, b) = agmStep (agmStep^[k + 1] (a, b)) :=
      Function.iterate_succ_apply' agmStep (k + 1) (a, b)
    rw [hstep_eq]
    simp only [agmStep]
    have hstep : ((agmStep^[k + 1] (a, b)).1 + (agmStep^[k + 1] (a, b)).2) / 2 -
        Real.sqrt ((agmStep^[k + 1] (a, b)).1 * (agmStep^[k + 1] (a, b)).2) ≤
        ((agmStep^[k + 1] (a, b)).1 - (agmStep^[k + 1] (a, b)).2) / 2 := by
      linarith
    calc
      ((agmStep^[k + 1] (a, b)).1 + (agmStep^[k + 1] (a, b)).2) / 2 -
          Real.sqrt ((agmStep^[k + 1] (a, b)).1 * (agmStep^[k + 1] (a, b)).2)
        ≤ ((agmStep^[k + 1] (a, b)).1 - (agmStep^[k + 1] (a, b)).2) / 2 := hstep
      _ ≤ (((agmStep^[1] (a, b)).1 - (agmStep^[1] (a, b)).2) / 2 ^ k) / 2 := by linarith
      _ = ((agmStep^[1] (a, b)).1 - (agmStep^[1] (a, b)).2) / 2 ^ (k + 1) := by
          rw [pow_succ, div_div]

noncomputable def agmVal (a b : ℝ) : ℝ :=
  ⨅ k : ℕ, (agmStep^[k + 1] (a, b)).1

lemma agmVal_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < agmVal a b := by
  have h1 := agmStep_iter_ordered ha hb 0
  have hle : (agmStep^[1] (a, b)).2 ≤ agmVal a b := by
    refine le_ciInf fun k => ?_
    exact (agmStep_iter_monotone ha hb).2 (Nat.zero_le k) |>.trans (agmStep_iter_ordered ha hb k).2
  exact h1.1.trans_le hle

lemma tendsto_agmStep_fst {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto (fun k => (agmStep^[k] (a, b)).1) Filter.atTop (nhds (agmVal a b)) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine tendsto_atTop_ciInf (agmStep_iter_monotone ha hb).1 ?_
  refine ⟨0, fun _ hk => ?_⟩
  rcases hk with ⟨k, rfl⟩
  exact ((agmStep_iter_ordered ha hb k).1.trans_le (agmStep_iter_ordered ha hb k).2).le

lemma tendsto_agmStep_snd {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto (fun k => (agmStep^[k] (a, b)).2) Filter.atTop (nhds (agmVal a b)) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hf := tendsto_agmStep_fst ha hb
  rw [← Filter.tendsto_add_atTop_iff_nat 1] at hf
  have hdiff :
      Filter.Tendsto (fun k => (agmStep^[k + 1] (a, b)).1 - (agmStep^[k + 1] (a, b)).2)
        Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun k => sub_nonneg.mpr (agmStep_iter_ordered ha hb k).2)
      (agmStep_iter_gap ha hb) ?_
    have hgeom : Filter.Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [div_eq_mul_inv, inv_pow] using hgeom.const_mul ((agmStep^[1] (a, b)).1 - (agmStep^[1] (a, b)).2)
  simpa using hf.sub hdiff

lemma agmVal_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    agmVal a b = agmVal ((a + b) / 2) (Real.sqrt (a * b)) := by
  have h1 := tendsto_agmStep_fst ha hb
  rw [← Filter.tendsto_add_atTop_iff_nat 1] at h1
  have h2 := tendsto_agmStep_fst (by linarith : 0 < (a + b) / 2) (Real.sqrt_pos.mpr (mul_pos ha hb))
  have heq : (fun k => (agmStep^[k + 1] (a, b)).1) =
      fun k => (agmStep^[k] ((a + b) / 2, Real.sqrt (a * b))).1 := by
    ext k
    rw [Function.iterate_succ_apply]
    rfl
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

lemma agmStep_mul {c a b : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    agmStep^[k] (c * a, c * b) = (c * (agmStep^[k] (a, b)).1, c * (agmStep^[k] (a, b)).2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp only [agmStep]
    ext <;> dsimp
    · ring
    · rw [show c * (agmStep^[k] (a, b)).1 * (c * (agmStep^[k] (a, b)).2) =
          c ^ 2 * ((agmStep^[k] (a, b)).1 * (agmStep^[k] (a, b)).2) by ring,
        Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

lemma agmVal_mul {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    agmVal (c * a) (c * b) = c * agmVal a b := by
  have h1 := tendsto_agmStep_fst (mul_pos hc ha) (mul_pos hc hb)
  have h2 := (tendsto_agmStep_fst ha hb).const_mul c
  have heq : (fun k => (agmStep^[k] (c * a, c * b)).1) =
      fun k => c * (agmStep^[k] (a, b)).1 := by
    ext k
    rw [agmStep_mul hc.le k]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

noncomputable def ellInt (a b : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi / 2,
    (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))⁻¹

noncomputable def ellIntIoi (a b : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), (Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)))⁻¹

lemma ellInt_eq_ellIntIoi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellInt a b = ellIntIoi a b := by
  rw [ellInt, intervalIntegral.integral_of_le (by positivity), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  let f : ℝ → ℝ := fun θ => b * Real.tan θ
  let f' : ℝ → ℝ := fun θ => b / Real.cos θ ^ 2
  let g : ℝ → ℝ := fun t => (Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)))⁻¹
  have himg : f '' Set.Ioo 0 (Real.pi / 2) = Set.Ioi 0 := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi, f]
    constructor
    · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
      have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ1⟩
      rw [Real.tan_eq_sin_div_cos]
      positivity
    · intro ht
      refine ⟨Real.arctan (t / b), ?_, ?_⟩
      · exact ⟨Real.arctan_pos.mpr (div_pos ht hb), Real.arctan_lt_pi_div_two _⟩
      · rw [Real.tan_arctan]; field_simp
  have hinj : Set.InjOn f (Set.Ioo 0 (Real.pi / 2)) := by
    intro θ₁ h₁ θ₂ h₂ heq
    have htan : Real.tan θ₁ = Real.tan θ₂ := by
      dsimp [f] at heq
      exact mul_left_cancel₀ hb.ne' heq
    have h1' : -(Real.pi / 2) < θ₁ := by linarith [Real.pi_pos, h₁.1]
    have h2' : -(Real.pi / 2) < θ₂ := by linarith [Real.pi_pos, h₂.1]
    have key := congr_arg Real.arctan htan
    rwa [Real.arctan_tan h1' h₁.2, Real.arctan_tan h2' h₂.2] at key
  have hderiv : ∀ θ ∈ Set.Ioo 0 (Real.pi / 2),
      HasDerivWithinAt f (f' θ) (Set.Ioo 0 (Real.pi / 2)) θ := by
    intro θ hθ
    have hcos : Real.cos θ ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩).ne'
    exact (((Real.hasDerivAt_tan hcos).const_mul b).congr_deriv (by ring)).hasDerivWithinAt
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj g
  rw [himg] at hchg
  change _ = ∫ t in Set.Ioi (0 : ℝ), g t
  rw [hchg]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hf'_pos : 0 < f' θ := by dsimp [f']; positivity
  rw [smul_eq_mul, abs_of_pos hf'_pos]
  dsimp [f, f', g]
  have h1 : (b * Real.tan θ) ^ 2 + b ^ 2 = b ^ 2 / Real.cos θ ^ 2 := by
    calc
      (b * Real.tan θ) ^ 2 + b ^ 2 =
          b ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) / Real.cos θ ^ 2 := by
        rw [Real.tan_eq_sin_div_cos]
        field_simp
      _ = b ^ 2 / Real.cos θ ^ 2 := by
        rw [Real.sin_sq_add_cos_sq, mul_one]
  have h2 : (b * Real.tan θ) ^ 2 + a ^ 2 =
      (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) / Real.cos θ ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    ring
  rw [h1, h2]
  have hrad : (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) / Real.cos θ ^ 2 *
      (b ^ 2 / Real.cos θ ^ 2) =
      (b / Real.cos θ ^ 2) ^ 2 * (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) := by
    ring
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hf'_pos.le]
  have hsqrt_pos : 0 < Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) := by
    refine Real.sqrt_pos.mpr ?_
    have : 0 < a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_pos_of_pos ha, sq_pos_of_pos hb, sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
    exact this
  dsimp [f']
  field_simp

lemma ellIntIoi_agmStep {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellIntIoi ((a + b) / 2) (Real.sqrt (a * b)) = ellIntIoi a b := by
  let a₁ : ℝ := (a + b) / 2
  let b₁ : ℝ := Real.sqrt (a * b)
  have ha₁ : 0 < a₁ := by dsimp [a₁]; linarith
  have hb₁ : 0 < b₁ := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hb₁_sq : b₁ ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
  let g : ℝ → ℝ := fun u => (Real.sqrt ((u ^ 2 + a₁ ^ 2) * (u ^ 2 + b₁ ^ 2)))⁻¹
  have hg_cont : Continuous g := by
    refine Continuous.inv₀ (Continuous.sqrt (by fun_prop)) (fun u => ?_)
    refine (Real.sqrt_pos.mpr ?_).ne'
    positivity
  have hg_int : MeasureTheory.Integrable g := by
    let c : ℝ := min a₁ b₁
    have hc : 0 < c := lt_min ha₁ hb₁
    have hca : c ^ 2 ≤ a₁ ^ 2 := by nlinarith [min_le_left a₁ b₁]
    have hcb : c ^ 2 ≤ b₁ ^ 2 := by nlinarith [min_le_right a₁ b₁]
    have hdom_int : MeasureTheory.Integrable (fun u : ℝ => c⁻¹ ^ 2 * (1 + (u / c) ^ 2)⁻¹) :=
      (integrable_inv_one_add_sq.comp_div hc.ne').const_mul (c⁻¹ ^ 2)
    refine MeasureTheory.Integrable.mono' hdom_int hg_cont.aestronglyMeasurable ?_
    filter_upwards with u
    have hpos : 0 < (u ^ 2 + a₁ ^ 2) * (u ^ 2 + b₁ ^ 2) := by positivity
    have hg_nonneg : 0 ≤ g u := by dsimp [g]; positivity
    rw [Real.norm_of_nonneg hg_nonneg]
    have hprod : (u ^ 2 + c ^ 2) ^ 2 ≤ (u ^ 2 + a₁ ^ 2) * (u ^ 2 + b₁ ^ 2) := by
      have h1 : u ^ 2 + c ^ 2 ≤ u ^ 2 + a₁ ^ 2 := by linarith
      have h2 : u ^ 2 + c ^ 2 ≤ u ^ 2 + b₁ ^ 2 := by linarith
      nlinarith [sq_nonneg u, sq_nonneg c]
    have hsqrt : u ^ 2 + c ^ 2 ≤ Real.sqrt ((u ^ 2 + a₁ ^ 2) * (u ^ 2 + b₁ ^ 2)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ u ^ 2 + c ^ 2)]
      exact Real.sqrt_le_sqrt hprod
    have hinv : g u ≤ (u ^ 2 + c ^ 2)⁻¹ :=
      inv_anti₀ (by positivity : 0 < u ^ 2 + c ^ 2) hsqrt
    have heq : (u ^ 2 + c ^ 2)⁻¹ = c⁻¹ ^ 2 * (1 + (u / c) ^ 2)⁻¹ := by
      field_simp
      ring
    linarith
  have hsplit : ∫ u : ℝ, g u = 2 * ∫ u in Set.Ioi (0 : ℝ), g u := by
    have hs1 := intervalIntegral.integral_Iic_add_Ioi (μ := MeasureTheory.volume)
      (f := g) (b := 0) hg_int.integrableOn hg_int.integrableOn
    rw [MeasureTheory.integral_Iic_eq_integral_Iio] at hs1
    have hneg_img : (fun x : ℝ => -x) '' Set.Ioi 0 = Set.Iio 0 := by
      ext x; simp [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
    have hneg_inj : Set.InjOn (fun x : ℝ => -x) (Set.Ioi 0) := fun _ _ _ _ h => neg_inj.mp h
    have hneg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun y : ℝ => -y) (-1) (Set.Ioi 0) x :=
      fun x _ => (hasDerivAt_id x).neg.hasDerivWithinAt
    have hneg_chg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hneg_deriv hneg_inj g
    rw [hneg_img] at hneg_chg
    have heven : ∫ x in Set.Ioi (0 : ℝ), |(-1 : ℝ)| • g (-x) = ∫ x in Set.Ioi (0 : ℝ), g x := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
      simp [g]
    rw [heven] at hneg_chg
    linarith
  let u : ℝ → ℝ := fun t => (t - a * b / t) / 2
  let u' : ℝ → ℝ := fun t => (1 + a * b / t ^ 2) / 2
  have hu_img : u '' Set.Ioi 0 = Set.univ := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_univ, iff_true, u]
    let s : ℝ := Real.sqrt (y ^ 2 + a * b)
    have hs_sq : s ^ 2 = y ^ 2 + a * b := Real.sq_sqrt (by positivity)
    have hys : |y| < s := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith [mul_pos ha hb])
    have ht : 0 < y + s := by
      linarith [neg_abs_le y]
    refine ⟨y + s, ht, ?_⟩
    field_simp
    linear_combination hs_sq
  have hu_inj : Set.InjOn u (Set.Ioi 0) := by
    intro t₁ ht₁ t₂ ht₂ heq
    dsimp [u] at heq
    have h1 : 0 < t₁ := ht₁
    have h2 : 0 < t₂ := ht₂
    have hmul : (t₁ - t₂) * (t₁ * t₂ + a * b) = 0 := by
      field_simp at heq
      linear_combination heq
    rcases mul_eq_zero.mp hmul with h | h
    · exact sub_eq_zero.mp h
    · exfalso; nlinarith [mul_pos ha hb]
  have hu_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt u (u' t) (Set.Ioi 0) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hd1 : HasDerivAt (fun x : ℝ => x - a * b / x) (1 + a * b / t ^ 2) t := by
      have hd_inv : HasDerivAt (fun x : ℝ => a * b / x) (-(a * b / t ^ 2)) t := by
        have hd := (hasDerivAt_inv ht0).const_mul (a * b)
        have hfn : (fun x : ℝ => a * b * x⁻¹) = fun x : ℝ => a * b / x := by
          ext x; rw [div_eq_mul_inv]
        rw [hfn] at hd
        exact hd.congr_deriv (by ring)
      have hsub := (hasDerivAt_id t).sub hd_inv
      rwa [sub_neg_eq_add] at hsub
    exact (hd1.div_const 2).hasDerivWithinAt
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hu_deriv hu_inj g
  rw [hu_img, MeasureTheory.Measure.restrict_univ] at hchg
  have hint_eq : ∫ t in Set.Ioi (0 : ℝ), |u' t| • g (u t) = 2 * ellIntIoi a b := by
    rw [ellIntIoi, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hu'_pos : 0 < u' t := by dsimp [u']; positivity
    rw [smul_eq_mul, abs_of_pos hu'_pos]
    dsimp [u, u', g]
    have ha1_eq : ((t - a * b / t) / 2) ^ 2 + a₁ ^ 2 =
        (t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) / (4 * t ^ 2) := by
      dsimp [a₁]; field_simp; ring
    have hb1_eq : ((t - a * b / t) / 2) ^ 2 + b₁ ^ 2 =
        (t ^ 2 + a * b) ^ 2 / (4 * t ^ 2) := by
      rw [hb₁_sq]; field_simp; ring
    rw [ha1_eq, hb1_eq]
    have hprod_eq : (t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) / (4 * t ^ 2) *
        ((t ^ 2 + a * b) ^ 2 / (4 * t ^ 2)) =
        ((t ^ 2 + a * b) / (4 * t ^ 2)) ^ 2 * ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) := by
      ring
    rw [hprod_eq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity : 0 ≤ (t ^ 2 + a * b) / (4 * t ^ 2))]
    have hsqrt_pos : 0 < Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) := by
      refine Real.sqrt_pos.mpr (by positivity)
    field_simp
    ring
  rw [hint_eq] at hchg
  have hfinal : 2 * ellIntIoi a₁ b₁ = 2 * ellIntIoi a b := by
    calc
      2 * ellIntIoi a₁ b₁ = ∫ u : ℝ, g u := hsplit.symm
      _ = 2 * ellIntIoi a b := hchg
  linarith

lemma ellInt_agmStep_iter {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    ellInt (agmStep^[k] (a, b)).1 (agmStep^[k] (a, b)).2 = ellInt a b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hpos : 0 < (agmStep^[k] (a, b)).1 ∧ 0 < (agmStep^[k] (a, b)).2 := by
      cases k with
      | zero => exact ⟨ha, hb⟩
      | succ m =>
        have h := agmStep_iter_ordered ha hb m
        exact ⟨h.1.trans_le h.2, h.1⟩
    rw [Function.iterate_succ_apply']
    simp only [agmStep]
    rw [ellInt_eq_ellIntIoi (by linarith [hpos.1, hpos.2]) (Real.sqrt_pos.mpr (mul_pos hpos.1 hpos.2)),
      ellIntIoi_agmStep hpos.1 hpos.2, ← ellInt_eq_ellIntIoi hpos.1 hpos.2, ih]

lemma ellInt_eq_pi_div_two_mul_agm_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellInt a b = (Real.pi / 2) * (agmVal a b)⁻¹ := by
  have hlo : ∀ k : ℕ,
      (Real.pi / 2) * ((agmStep^[k + 1] (a, b)).1)⁻¹ ≤ ellInt a b := by
    intro k
    have hk := agmStep_iter_ordered ha hb k
    have h1_pos : 0 < (agmStep^[k + 1] (a, b)).1 := hk.1.trans_le hk.2
    rw [← ellInt_agmStep_iter ha hb (k + 1)]
    have hconst : (Real.pi / 2) * ((agmStep^[k + 1] (a, b)).1)⁻¹ =
        ∫ _ in (0 : ℝ)..Real.pi / 2, ((agmStep^[k + 1] (a, b)).1)⁻¹ := by
      simp [intervalIntegral.integral_const, mul_comm]
    rw [hconst, ellInt]
    have hquad_pos : ∀ θ : ℝ,
        0 < (agmStep^[k + 1] (a, b)).1 ^ 2 * Real.cos θ ^ 2 +
          (agmStep^[k + 1] (a, b)).2 ^ 2 * Real.sin θ ^ 2 := by
      intro θ
      have hsq2 : 0 < (agmStep^[k + 1] (a, b)).2 ^ 2 := sq_pos_of_pos hk.1
      have hmin : (agmStep^[k + 1] (a, b)).2 ^ 2 ≤ (agmStep^[k + 1] (a, b)).1 ^ 2 :=
        by nlinarith [hk.1, hk.2]
      have hcos : 0 ≤ Real.cos θ ^ 2 := sq_nonneg _
      have hsin : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
      nlinarith [hsq2, hmin, hcos, hsin, Real.sin_sq_add_cos_sq θ]
    refine intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const ?_ ?_
    · refine ContinuousOn.intervalIntegrable ?_
      refine Continuous.continuousOn ?_
      refine Continuous.inv₀ (Continuous.sqrt (by fun_prop)) (fun θ => ?_)
      exact (Real.sqrt_pos.mpr (hquad_pos θ)).ne'
    · intro θ _
      refine inv_anti₀ (Real.sqrt_pos.mpr (hquad_pos θ)) ?_
      rw [Real.sqrt_le_left h1_pos.le]
      have := Real.sin_sq_add_cos_sq θ
      have hsq : (agmStep^[k + 1] (a, b)).2 ^ 2 ≤ (agmStep^[k + 1] (a, b)).1 ^ 2 := by
        nlinarith [hk.1, hk.2]
      nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
  have hhi : ∀ k : ℕ,
      ellInt a b ≤ (Real.pi / 2) * ((agmStep^[k + 1] (a, b)).2)⁻¹ := by
    intro k
    have hk := agmStep_iter_ordered ha hb k
    have h1_pos : 0 < (agmStep^[k + 1] (a, b)).1 := hk.1.trans_le hk.2
    rw [← ellInt_agmStep_iter ha hb (k + 1)]
    have hconst : (Real.pi / 2) * ((agmStep^[k + 1] (a, b)).2)⁻¹ =
        ∫ _ in (0 : ℝ)..Real.pi / 2, ((agmStep^[k + 1] (a, b)).2)⁻¹ := by
      simp [intervalIntegral.integral_const, mul_comm]
    rw [hconst, ellInt]
    have hquad_pos : ∀ θ : ℝ,
        0 < (agmStep^[k + 1] (a, b)).1 ^ 2 * Real.cos θ ^ 2 +
          (agmStep^[k + 1] (a, b)).2 ^ 2 * Real.sin θ ^ 2 := by
      intro θ
      have hsq2 : 0 < (agmStep^[k + 1] (a, b)).2 ^ 2 := sq_pos_of_pos hk.1
      have hmin : (agmStep^[k + 1] (a, b)).2 ^ 2 ≤ (agmStep^[k + 1] (a, b)).1 ^ 2 :=
        by nlinarith [hk.1, hk.2]
      have hcos : 0 ≤ Real.cos θ ^ 2 := sq_nonneg _
      have hsin : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
      nlinarith [hsq2, hmin, hcos, hsin, Real.sin_sq_add_cos_sq θ]
    refine intervalIntegral.integral_mono_on (by positivity) ?_ intervalIntegrable_const ?_
    · refine ContinuousOn.intervalIntegrable ?_
      refine Continuous.continuousOn ?_
      refine Continuous.inv₀ (Continuous.sqrt (by fun_prop)) (fun θ => ?_)
      exact (Real.sqrt_pos.mpr (hquad_pos θ)).ne'
    · intro θ _
      refine inv_anti₀ hk.1 ?_
      rw [Real.le_sqrt (hk.1.le) (by positivity)]
      have := Real.sin_sq_add_cos_sq θ
      have hsq : (agmStep^[k + 1] (a, b)).2 ^ 2 ≤ (agmStep^[k + 1] (a, b)).1 ^ 2 := by
        nlinarith [hk.1, hk.2]
      nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
  have hMpos := (agmVal_pos ha hb).ne'
  have ht1 := ((tendsto_agmStep_fst ha hb).comp (Filter.tendsto_add_atTop_nat 1)).inv₀ hMpos
    |>.const_mul (Real.pi / 2)
  have ht2 := ((tendsto_agmStep_snd ha hb).comp (Filter.tendsto_add_atTop_nat 1)).inv₀ hMpos
    |>.const_mul (Real.pi / 2)
  have hle1 : (Real.pi / 2) * (agmVal a b)⁻¹ ≤ ellInt a b :=
    le_of_tendsto ht1 (Filter.Eventually.of_forall hlo)
  have hle2 : ellInt a b ≤ (Real.pi / 2) * (agmVal a b)⁻¹ :=
    ge_of_tendsto ht2 (Filter.Eventually.of_forall hhi)
  linarith

lemma half_pochhammer_eq_prod (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2 : ℝ) =
      ∏ k ∈ Finset.range n, ((1 / 2 : ℝ) + (k : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]

lemma coeff_two_eq (n : ℕ) :
    coeff 2 n = ((∏ k ∈ Finset.range n, ((1 / 2 : ℝ) + (k : ℝ))) / (n.factorial : ℝ)) ^ 2 := by
  have h1 : coeff 2 n = (∏ k ∈ Finset.range n, ((1 / 2 : ℝ) + (k : ℝ)) ^ 2) / (n.factorial : ℝ) ^ 2 := by
    simp only [coeff]
    congr 1
    refine Finset.prod_congr rfl (fun k _ => ?_)
    norm_num
    ring
  rw [h1, div_pow, Finset.prod_pow]

lemma integral_sin_pow_half_pi (n : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ ^ (2 * n)) =
      (Real.pi / 2) * ((∏ k ∈ Finset.range n, ((1 / 2 : ℝ) + (k : ℝ))) / (n.factorial : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, integral_sin_pow]
    simp only [Real.sin_zero, Real.cos_pi_div_two, zero_pow (by lia : 2 * n + 1 ≠ 0),
      zero_mul, mul_zero, sub_self, zero_div, zero_add]
    rw [ih, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

lemma ellInt_one_sqrt_one_sub_eq {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ellInt 1 (Real.sqrt (1 - α)) = (Real.pi / 2) * hyp2F1 2 α := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hsqrt_sq : (Real.sqrt (1 - α)) ^ 2 = 1 - α := Real.sq_sqrt h1α.le
  have h_integrand : ∀ θ : ℝ,
      (Real.sqrt (1 ^ 2 * Real.cos θ ^ 2 + (Real.sqrt (1 - α)) ^ 2 * Real.sin θ ^ 2))⁻¹ =
        (1 + (-α * Real.sin θ ^ 2)) ^ (-1 / 2 : ℝ) := by
    intro θ
    rw [one_pow, one_mul, hsqrt_sq]
    have hbase : Real.cos θ ^ 2 + (1 - α) * Real.sin θ ^ 2 = 1 + (-α * Real.sin θ ^ 2) := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hpos : 0 < 1 + (-α * Real.sin θ ^ 2) := by
      have : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      nlinarith [hα.1, hα.2]
    rw [hbase, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, show -(1 / 2 : ℝ) = -1 / 2 by ring]
  have hseries := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (-1 / 2 : ℝ))
  have hbin : ∀ θ : ℝ,
      HasSum (fun n : ℕ =>
        ((∏ k ∈ Finset.range n, ((1 / 2 : ℝ) + (k : ℝ))) / (n.factorial : ℝ)) *
          (α * Real.sin θ ^ 2) ^ n)
        ((1 + (-α * Real.sin θ ^ 2)) ^ (-1 / 2 : ℝ)) := by
    intro θ
    have hx : -α * Real.sin θ ^ 2 ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos hα.1, abs_of_nonneg (sq_nonneg (Real.sin θ))]
      have : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
      have : α * Real.sin θ ^ 2 < 1 := by nlinarith [hα.1, hα.2]
      exact ENNReal.ofReal_lt_one.mpr this
    have hs := hseries.hasSum hx
    convert hs using 1
    congr 1
    ext n
    rw [binomialSeries_eq_ordinaryHypergeometricSeries (b := (1 : ℝ)) (by norm_cast; simp),
      show -(-1 / 2 : ℝ) = 1 / 2 by ring,
      FormalMultilinearSeries.compContinuousLinearMap_apply]
    have hcomp : (⇑(-ContinuousLinearMap.id ℝ ℝ) ∘ fun _ : Fin n => -α * Real.sin θ ^ 2) =
        fun _ : Fin n => α * Real.sin θ ^ 2 := by
      ext _; simp
    rw [hcomp, ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]
    have hpoch1 : (ascPochhammer ℝ n).eval (1 : ℝ) ≠ 0 := by
      clear hcomp
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [ascPochhammer_succ_eval]
        exact mul_ne_zero ihm (by positivity)
    rw [half_pochhammer_eq_prod]
    field_simp [hpoch1]
    ring
  let μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 2))
  let F : ℕ → ℝ → ℝ := fun n θ =>
    ((∏ k ∈ Finset.range n, ((1 / 2 : ℝ) + (k : ℝ))) / (n.factorial : ℝ)) * (α * Real.sin θ ^ 2) ^ n
  have hF_int : ∀ n : ℕ, MeasureTheory.Integrable (F n) μ := by
    intro n
    refine Continuous.integrableOn_Ioc (by fun_prop)
  have hhalf_le : ∀ n : ℕ,
      (∏ k ∈ Finset.range n, ((1 / 2 : ℝ) + (k : ℝ))) / (n.factorial : ℝ) ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hnonneg : 0 ≤ (∏ k ∈ Finset.range n, ((1 / 2 : ℝ) + (k : ℝ))) / (n.factorial : ℝ) := by
        refine div_nonneg (Finset.prod_nonneg (fun k _ => by positivity)) (by positivity)
      have hstep : (1 / 2 + (n : ℝ)) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have hfac_ne : (n.factorial : ℝ) ≠ 0 := by positivity
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      calc
        ((∏ k ∈ Finset.range n, ((1 / 2 : ℝ) + (k : ℝ))) * (1 / 2 + (n : ℝ))) /
            (((n : ℝ) + 1) * (n.factorial : ℝ))
          = ((∏ k ∈ Finset.range n, ((1 / 2 : ℝ) + (k : ℝ))) / (n.factorial : ℝ)) *
              ((1 / 2 + (n : ℝ)) / ((n : ℝ) + 1)) := by field_simp
        _ ≤ 1 * 1 := mul_le_mul ih hstep (by positivity) zero_le_one
        _ = 1 := one_mul 1
  have hF_sum : Summable (fun n : ℕ => ∫ θ, ‖F n θ‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun n => MeasureTheory.integral_nonneg (fun _ => norm_nonneg _))
      (fun n => ?_) ((summable_geometric_of_lt_one hα.1.le hα.2).mul_left (Real.pi / 2))
    have hbound : ∀ θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2), ‖F n θ‖ ≤ α ^ n := by
      intro θ _
      have hFn_nonneg : 0 ≤ F n θ := by
        dsimp [F]
        refine mul_nonneg (div_nonneg (Finset.prod_nonneg (fun k _ => by positivity))
          (by positivity)) (pow_nonneg (mul_nonneg hα.1.le (sq_nonneg _)) n)
      rw [Real.norm_of_nonneg hFn_nonneg]
      dsimp [F]
      have hsin1 : (α * Real.sin θ ^ 2) ^ n ≤ α ^ n := by
        refine pow_le_pow_left₀ (mul_nonneg hα.1.le (sq_nonneg _)) ?_ n
        nlinarith [hα.1, Real.sin_sq_le_one θ]
      calc
        ((∏ k ∈ Finset.range n, ((1 / 2 : ℝ) + (k : ℝ))) / (n.factorial : ℝ)) * (α * Real.sin θ ^ 2) ^ n
          ≤ 1 * α ^ n :=
            mul_le_mul (hhalf_le n) hsin1 (pow_nonneg (mul_nonneg hα.1.le (sq_nonneg _)) n)
              zero_le_one
        _ = α ^ n := one_mul _
    calc
      ∫ θ, ‖F n θ‖ ∂μ ≤ ∫ _ : ℝ, α ^ n ∂μ := by
        refine MeasureTheory.setIntegral_mono_on (hF_int n).norm
          (continuous_const.integrableOn_Ioc) measurableSet_Ioc hbound
      _ = (Real.pi / 2) * α ^ n := by
        rw [MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.Measure.real_def,
          MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi / 2)]
  have hint_tsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have h_ell_eq : ellInt 1 (Real.sqrt (1 - α)) = ∫ θ, (∑' n : ℕ, F n θ) ∂μ := by
    rw [ellInt, intervalIntegral.integral_of_le (by positivity)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun θ _ => ?_)
    rw [h_integrand θ, (hbin θ).tsum_eq]
  rw [h_ell_eq, ← hint_tsum]
  have hterm : ∀ n : ℕ, (∫ θ, F n θ ∂μ) = (Real.pi / 2) * (coeff 2 n * α ^ n) := by
    intro n
    have hpull : ∫ θ, F n θ ∂μ =
        ((∏ k ∈ Finset.range n, ((1 / 2 : ℝ) + (k : ℝ))) / (n.factorial : ℝ)) * α ^ n *
          ∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ ^ (2 * n) := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      simp only [F, mul_pow, ← pow_mul, mul_comm n 2]
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun θ _ => ?_)
      ring
    rw [hpull, integral_sin_pow_half_pi, coeff_two_eq]
    ring
  simp_rw [hterm]
  have hsum2 : Summable (fun n : ℕ => coeff 2 n * α ^ n) :=
    summable_hyp2F1 (by norm_num : (1 : ℝ) < 2) (abs_lt.mpr ⟨by linarith [hα.1], hα.2⟩)
  rw [hsum2.tsum_mul_left]
  rfl

lemma hyp2F1_two_eq_agm_inv {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    hyp2F1 2 α = (agmVal 1 (Real.sqrt (1 - α)))⁻¹ := by
  have h1 := ellInt_one_sqrt_one_sub_eq hα
  have h2 := ellInt_eq_pi_div_two_mul_agm_inv one_pos (Real.sqrt_pos.mpr (sub_pos.mpr hα.2))
  have hpi : Real.pi / 2 ≠ 0 := by positivity
  exact mul_left_cancel₀ hpi (h1.symm.trans h2)

lemma landen_law {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    multiplier 2 (4 * t / (1 + t) ^ 2) = 2 * multiplier 2 (t ^ 2) := by
  have h1t : 0 < 1 + t := by linarith [ht.1]
  have h1mt : 0 < 1 - t := by linarith [ht.2]
  have hα_pos : 0 < 4 * t / (1 + t) ^ 2 := div_pos (mul_pos (by norm_num) ht.1) (pow_pos h1t 2)
  have hα_lt : 4 * t / (1 + t) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [sq_pos_of_pos h1mt]
  have hα : 4 * t / (1 + t) ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα_pos, hα_lt⟩
  have ht2 : t ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos ht.1, by nlinarith [ht.1, ht.2]⟩
  have h1mα : 1 - 4 * t / (1 + t) ^ 2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have h1mt2 : 1 - t ^ 2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [ht2.2], by linarith [ht2.1]⟩
  have hF1 : hyp2F1 2 (4 * t / (1 + t) ^ 2) =
      (agmVal 1 (Real.sqrt (1 - 4 * t / (1 + t) ^ 2)))⁻¹ :=
    hyp2F1_two_eq_agm_inv hα
  have hF2 : hyp2F1 2 (1 - 4 * t / (1 + t) ^ 2) =
      (agmVal 1 (Real.sqrt (4 * t / (1 + t) ^ 2)))⁻¹ := by
    simpa [sub_sub_cancel] using hyp2F1_two_eq_agm_inv h1mα
  have hG1 : hyp2F1 2 (t ^ 2) = (agmVal 1 (Real.sqrt (1 - t ^ 2)))⁻¹ :=
    hyp2F1_two_eq_agm_inv ht2
  have hG2 : hyp2F1 2 (1 - t ^ 2) = (agmVal 1 (Real.sqrt (t ^ 2)))⁻¹ := by
    simpa [sub_sub_cancel] using hyp2F1_two_eq_agm_inv h1mt2
  have hsqrt_1mα : Real.sqrt (1 - 4 * t / (1 + t) ^ 2) = (1 - t) / (1 + t) := by
    have heq : 1 - 4 * t / (1 + t) ^ 2 = ((1 - t) / (1 + t)) ^ 2 := by
      field_simp; ring
    rw [heq, Real.sqrt_sq (by positivity)]
  have hsqrt_α : Real.sqrt (4 * t / (1 + t) ^ 2) = 2 * Real.sqrt t / (1 + t) := by
    have heq : 4 * t / (1 + t) ^ 2 = (2 * Real.sqrt t / (1 + t)) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt ht.1.le]
      ring
    rw [heq, Real.sqrt_sq (by positivity)]
  have hagm1 : agmVal 1 ((1 - t) / (1 + t)) =
      (1 + t)⁻¹ * agmVal 1 (Real.sqrt (1 - t ^ 2)) := by
    have hmul := agmVal_mul h1t one_pos (div_pos h1mt h1t)
    have hstep := agmVal_step h1t h1mt
    have heq1 : (1 + t) * ((1 - t) / (1 + t)) = 1 - t := by field_simp
    have heq2 : ((1 + t) + (1 - t)) / 2 = 1 := by ring
    have heq3 : (1 + t) * (1 - t) = 1 - t ^ 2 := by ring
    rw [mul_one, heq1] at hmul
    rw [heq2, heq3] at hstep
    rw [hstep] at hmul
    exact (eq_inv_mul_iff_mul_eq₀ h1t.ne').mpr hmul.symm
  have hagm2 : agmVal 1 (2 * Real.sqrt t / (1 + t)) =
      2 * (1 + t)⁻¹ * agmVal 1 (Real.sqrt (t ^ 2)) := by
    have hmul := agmVal_mul h1t one_pos
      (div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.sqrt_pos.mpr ht.1)) h1t)
    have heq1 : (1 + t) * (2 * Real.sqrt t / (1 + t)) = 2 * Real.sqrt t := by field_simp
    rw [mul_one, heq1] at hmul
    have hmul2 := agmVal_mul (by norm_num : (0 : ℝ) < 2)
      (div_pos h1t two_pos) (Real.sqrt_pos.mpr ht.1)
    have heq2 : 2 * ((1 + t) / 2) = 1 + t := by ring
    have hstep := agmVal_step one_pos ht.1
    rw [one_mul] at hstep
    rw [heq2, ← hstep] at hmul2
    have hsq : Real.sqrt (t ^ 2) = t := Real.sqrt_sq ht.1.le
    rw [hsq]
    have hcomb : (1 + t) * agmVal 1 (2 * Real.sqrt t / (1 + t)) = 2 * agmVal 1 t :=
      hmul.symm.trans hmul2
    have hres := (eq_inv_mul_iff_mul_eq₀ h1t.ne').mpr hcomb
    linarith
  simp only [multiplier, hF1, hF2, hG1, hG2, hsqrt_1mα, hsqrt_α, hagm1, hagm2]
  have h1t_ne : (1 + t)⁻¹ ≠ 0 := inv_ne_zero h1t.ne'
  have ha1_ne : agmVal 1 (Real.sqrt (1 - t ^ 2)) ≠ 0 :=
    (agmVal_pos one_pos (Real.sqrt_pos.mpr h1mt2.1)).ne'
  have ha2_ne : agmVal 1 (Real.sqrt (t ^ 2)) ≠ 0 :=
    (agmVal_pos one_pos (Real.sqrt_pos.mpr ht2.1)).ne'
  field_simp

lemma singular_val_one :
    multiplier 2 ((Real.sqrt 2 - 1) ^ 2) = (Real.sqrt 2)⁻¹ := by
  let t : ℝ := Real.sqrt 2 - 1
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht_pos : 0 < t := by
    dsimp [t]
    nlinarith [Real.sqrt_nonneg 2]
  have ht_lt : t < 1 := by
    dsimp [t]
    nlinarith [Real.sqrt_nonneg 2]
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht_pos, ht_lt⟩
  have hlan := landen_law ht
  have heq : 4 * t / (1 + t) ^ 2 = 1 - t ^ 2 := by
    dsimp [t]
    have h1t : 1 + (Real.sqrt 2 - 1) = Real.sqrt 2 := by ring
    rw [h1t, hsq2]
    field_simp
    nlinarith [hsq2]
  rw [heq] at hlan
  have hm_props := multiplier_props (by norm_num : (1 : ℝ) < 2)
  have ht2 : t ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos ht_pos, by nlinarith⟩
  have hm_pos : 0 < multiplier 2 (t ^ 2) := (hm_props.1 (t ^ 2) ht2).2.1
  have hm_dual : multiplier 2 (1 - t ^ 2) = (multiplier 2 (t ^ 2))⁻¹ :=
    (hm_props.1 (t ^ 2) ht2).2.2
  rw [hm_dual] at hlan
  have hsq_eq : (multiplier 2 (t ^ 2)) ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
    have h1 : (multiplier 2 (t ^ 2)) ^ 2 = 1 / 2 := by
      have hmul := congr_arg (· * multiplier 2 (t ^ 2)) hlan
      rw [inv_mul_cancel₀ hm_pos.ne'] at hmul
      linarith
    rw [h1, inv_pow, hsq2]
    norm_num
  exact (sq_eq_sq₀ hm_pos.le (by positivity)).mp hsq_eq

lemma singular_val_two :
    multiplier 2 ((Real.sqrt 2 - 1) ^ 4) = 1 / 2 := by
  let t : ℝ := (Real.sqrt 2 - 1) ^ 2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht_pos : 0 < t := by
    dsimp [t]
    refine sq_pos_of_pos ?_
    nlinarith [Real.sqrt_nonneg 2]
  have ht_lt : t < 1 := by
    dsimp [t]
    have h1 : Real.sqrt 2 - 1 < 1 := by nlinarith [Real.sqrt_nonneg 2]
    have h0 : 0 < Real.sqrt 2 - 1 := by nlinarith [Real.sqrt_nonneg 2]
    nlinarith
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht_pos, ht_lt⟩
  have hlan := landen_law ht
  have heq : 4 * t / (1 + t) ^ 2 = 1 / 2 := by
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have h1t : (1 + t) ^ 2 = 8 * t := by
      dsimp [t]
      nlinarith [hsq2]
    rw [h1t]
    field_simp
    norm_num
  rw [heq] at hlan
  have hm_half : multiplier 2 (1 / 2) = 1 := (multiplier_props (by norm_num : (1 : ℝ) < 2)).2.1
  rw [hm_half] at hlan
  have hpow4 : t ^ 2 = (Real.sqrt 2 - 1) ^ 4 := by
    dsimp [t]; ring
  rw [hpow4] at hlan
  linarith

end OMA.P_mo_480598

theorem OMA.solution : type_of% @OMA.S_mo_480598.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Real.sin_pi_div_six]; norm_num
    · rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    · rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    · rw [Real.sin_pi_div_two]; norm_num
  · intro s hs
    have mp := OMA.P_mo_480598.multiplier_props hs
    refine ⟨mp.1, mp.2.1, mp.2.2.1, mp.2.2.2, ?_, ?_⟩
    · intro α hα
      exact OMA.P_mo_480598.hyp2F1_ode hs hα
    · exact OMA.P_mo_480598.wronskian_const hs
  · refine ⟨?_, ?_, ?_, OMA.P_mo_480598.singular_val_one, OMA.P_mo_480598.singular_val_two⟩
    · intro a b ha hb
      exact ⟨OMA.P_mo_480598.agmVal a b, OMA.P_mo_480598.agmVal_pos ha hb,
        OMA.P_mo_480598.tendsto_agmStep_fst ha hb, OMA.P_mo_480598.tendsto_agmStep_snd ha hb⟩
    · intro α hα M₁ M₂ hM₁ hM₂
      have ht1 := OMA.P_mo_480598.tendsto_agmStep_fst one_pos (Real.sqrt_pos.mpr (sub_pos.mpr hα.2))
      have ht2 := OMA.P_mo_480598.tendsto_agmStep_fst one_pos (Real.sqrt_pos.mpr hα.1)
      have heq1 : M₁ = OMA.P_mo_480598.agmVal 1 (Real.sqrt (1 - α)) :=
        tendsto_nhds_unique hM₁ ht1
      have heq2 : M₂ = OMA.P_mo_480598.agmVal 1 (Real.sqrt α) :=
        tendsto_nhds_unique hM₂ ht2
      have hF1 := OMA.P_mo_480598.hyp2F1_two_eq_agm_inv hα
      have hα' : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
      have hF2 : hyp2F1 2 (1 - α) = (OMA.P_mo_480598.agmVal 1 (Real.sqrt α))⁻¹ := by
        simpa [sub_sub_cancel] using OMA.P_mo_480598.hyp2F1_two_eq_agm_inv hα'
      refine ⟨?_, ?_⟩
      · rw [heq1, hF1]
      · simp only [multiplier, hF1, hF2, heq1, heq2]
        field_simp
    · intro t ht
      exact OMA.P_mo_480598.landen_law ht

