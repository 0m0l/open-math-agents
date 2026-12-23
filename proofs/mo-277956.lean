import OMAStatements.S_mo_277956
import Mathlib

open Set MeasureTheory

namespace OMA.S_mo_277956.Pf

noncomputable def f (t : ℝ) : ℝ := Real.exp (-t) / t

theorem f_cont : ContinuousOn f (Ioi 0) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  unfold f
  exact ((Real.continuous_exp.comp continuous_neg).continuousAt).div continuousAt_id
    (ne_of_gt ht)

theorem hint (a : ℝ) (ha : 0 < a) : IntegrableOn f (Ioi a) := by
  have hb : IntegrableOn (fun t : ℝ => Real.exp (-t) / a) (Ioi a) :=
    (integrableOn_exp_neg_Ioi a).div_const a
  refine hb.mono' ?_ ?_
  · exact (f_cont.mono (Ioi_subset_Ioi ha.le)).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall ?_)
    intro t ht
    have ht0 : 0 < t := ha.trans ht
    unfold f
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le ht0.le)]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le ha (le_of_lt ht)

theorem E1_eq (y : ℝ) : E1 y = ∫ t in Ioi y, f t := rfl

theorem repr (y : ℝ) (hy : 0 < y) : E1 y = (∫ t in y..1, f t) + E1 1 := by
  rw [E1_eq, E1_eq]
  exact (intervalIntegral.integral_interval_add_Ioi (hint y hy) (hint 1 one_pos)).symm

theorem deriv_E1 (y : ℝ) (hy : 0 < y) : HasDerivAt E1 (-(Real.exp (-y) / y)) y := by
  have hcont : ContinuousOn f (uIcc y 1) :=
    f_cont.mono (fun t ht => lt_of_lt_of_le (lt_min hy one_pos) ht.1)
  have hd : HasDerivAt (fun u => ∫ t in u..1, f t) (-f y) y :=
    intervalIntegral.integral_hasDerivAt_left (hcont.intervalIntegrable)
      (f_cont.stronglyMeasurableAtFilter isOpen_Ioi y hy)
      (f_cont.continuousAt (Ioi_mem_nhds hy))
  have h2 := hd.add_const (E1 1)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hy] with u hu using repr u hu

theorem bound (y : ℝ) (hy : 0 < y) : E1 y ≤ Real.exp (-y) / y := by
  rw [E1_eq]
  have hb : IntegrableOn (fun t : ℝ => Real.exp (-t) / y) (Ioi y) :=
    (integrableOn_exp_neg_Ioi y).div_const y
  calc (∫ t in Ioi y, f t) ≤ ∫ t in Ioi y, Real.exp (-t) / y := by
        refine setIntegral_mono_on (hint y hy) hb measurableSet_Ioi ?_
        intro t ht
        unfold f
        exact div_le_div_of_nonneg_left (Real.exp_pos _).le hy (le_of_lt ht)
    _ = Real.exp (-y) / y := by rw [integral_div, integral_exp_neg_Ioi]

/-- h = E1 - exp(-x) -/
noncomputable def h (y : ℝ) : ℝ := E1 y - Real.exp (-y)

theorem deriv_h (y : ℝ) (hy : 0 < y) :
    HasDerivAt h (-(Real.exp (-y) / y) + Real.exp (-y)) y := by
  have h1 := deriv_E1 y hy
  have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-y)) y := by
    have := (hasDerivAt_neg y).exp
    rwa [mul_neg_one] at this
  show HasDerivAt (fun y => E1 y - Real.exp (-y)) _ y
  exact (h1.sub h2).congr_deriv (by ring)

theorem h_neg_of_gt_one (y : ℝ) (hy : 1 < y) : h y < 0 := by
  have hb := bound y (by linarith)
  have : Real.exp (-y) / y < Real.exp (-y) := by
    rw [div_lt_iff₀ (by linarith)]
    have := Real.exp_pos (-y)
    nlinarith
  unfold h; linarith

theorem h_anti : StrictAntiOn h (Ioc 0 1) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 1) ?_ ?_ ?_
    (f' := fun y => -(Real.exp (-y) / y) + Real.exp (-y))
  · intro y hy
    exact (deriv_h y hy.1).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ioc] at hy
    exact (deriv_h y hy.1).hasDerivWithinAt
  · intro y hy
    rw [interior_Ioc] at hy
    have he := Real.exp_pos (-y)
    have : Real.exp (-y) < Real.exp (-y) / y := by
      rw [lt_div_iff₀ hy.1]
      nlinarith [hy.2]
    linarith

theorem root_le_one (x : ℝ) (hx : 0 < x) (hr : E1 x = Real.exp (-x)) : x ≤ 1 := by
  by_contra hc
  push Not at hc
  have := h_neg_of_gt_one x hc
  unfold h at this
  linarith

/-- phi = x * E1 x -/
theorem deriv_phi (y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun x => x * E1 x) (h y) y := by
  have := (hasDerivAt_id' y).mul (deriv_E1 y hy)
  refine this.congr_deriv ?_
  unfold h
  field_simp
  ring

end OMA.S_mo_277956.Pf

open OMA.S_mo_277956 OMA.S_mo_277956.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_277956.main := by
  have hzero : ∀ x₀, 0 < x₀ → E1 x₀ = Real.exp (-x₀) → h x₀ = 0 := by
    intro x₀ _ hr; unfold h; rw [hr]; ring
  refine ⟨?_, ?_⟩
  · intro x₀ hx₀ hr x hx
    have h1 := root_le_one x₀ hx₀ hr
    have hz := hzero x₀ hx₀ hr
    have hcont : ContinuousOn (fun x => x * E1 x) (Ioi 0) := fun y hy =>
      (deriv_phi y hy).continuousAt.continuousWithinAt
    rcases le_total x x₀ with hle | hle
    · have hmono : MonotoneOn (fun x => x * E1 x) (Ioc 0 x₀) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 x₀)
          (hcont.mono Ioc_subset_Ioi_self) ?_ ?_ (f' := h)
        · intro y hy
          rw [interior_Ioc] at hy
          exact (deriv_phi y hy.1).hasDerivWithinAt
        · intro y hy
          rw [interior_Ioc] at hy
          have := h_anti ⟨hy.1, by linarith [hy.2]⟩ ⟨hx₀, h1⟩ hy.2
          linarith
      exact hmono ⟨hx, hle⟩ ⟨hx₀, le_rfl⟩ hle
    · have hanti : AntitoneOn (fun x => x * E1 x) (Ici x₀) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici x₀)
          (hcont.mono (Ici_subset_Ioi.mpr hx₀)) ?_ ?_ (f' := h)
        · intro y hy
          rw [interior_Ici] at hy
          exact (deriv_phi y (hx₀.trans hy)).hasDerivWithinAt
        · intro y hy
          rw [interior_Ici] at hy
          rcases le_or_gt y 1 with hy1 | hy1
          · have := h_anti ⟨hx₀, h1⟩ ⟨hx₀.trans hy, hy1⟩ hy
            linarith
          · exact (h_neg_of_gt_one y hy1).le
      exact hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hle) hle
  · intro x₀ x₁ hx₀ hx₁ hr₀ hr₁
    have h0 := hzero x₀ hx₀ hr₀
    have h1 := hzero x₁ hx₁ hr₁
    exact h_anti.injOn ⟨hx₀, root_le_one x₀ hx₀ hr₀⟩ ⟨hx₁, root_le_one x₁ hx₁ hr₁⟩ (h0.trans h1.symm)
