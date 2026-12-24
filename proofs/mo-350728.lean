import OMAStatements.S_mo_350728
import Mathlib

open OMA.S_mo_350728
open MeasureTheory Set Filter
open scoped ENNReal

namespace Mo350728Proof

noncomputable def bump : ℝ → ℝ :=
  (Ioc (0 : ℝ) 1).indicator (fun x : ℝ => x ^ (-(3 / 4) : ℝ))

def flip (x : ℝ) : ℝ := -10 - x

noncomputable def mirror (x : ℝ) : ℝ := bump (flip x)

noncomputable def f (x : ℝ) : ℝ := bump x + mirror x

noncomputable def g (x : ℝ) : ℝ := bump x - mirror x

lemma flip_flip (x : ℝ) : flip (flip x) = x := by
  unfold flip
  ring

lemma bump_zero {x : ℝ} (hx : x ∉ Ioc (0 : ℝ) 1) : bump x = 0 :=
  indicator_of_notMem hx _

lemma bump_nonneg (x : ℝ) : 0 ≤ bump x := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [bump, indicator_of_mem hx]
    exact Real.rpow_nonneg hx.1.le _
  · rw [bump_zero hx]

lemma bump_ge_one {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : 1 ≤ bump x := by
  rw [bump, indicator_of_mem hx]
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2 (by norm_num)

lemma mirror_nonneg (x : ℝ) : 0 ≤ mirror x := bump_nonneg _

lemma mirror_zero {x : ℝ} (hx : -10 ≤ x) : mirror x = 0 := by
  apply bump_zero
  intro h
  have hh : 0 < flip x := h.1
  unfold flip at hh
  linarith

lemma bump_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : bump x = 0 :=
  bump_zero (fun h => (not_lt_of_ge hx) h.1)

lemma bump_tail {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    (∫ t in Icc (0 : ℝ) x, bump t) = 4 * (bump x * x) := by
  rw [integral_Icc_eq_integral_Ioc]
  calc
    (∫ t in Ioc (0 : ℝ) x, bump t) =
        ∫ t in Ioc (0 : ℝ) x, t ^ (-(3 / 4) : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      exact indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht.1, ht.2.trans hx.2⟩) _
    _ = ∫ t in (0 : ℝ)..x, t ^ (-(3 / 4) : ℝ) :=
      (intervalIntegral.integral_of_le hx.1.le).symm
    _ = 4 * (bump x * x) := by
      rw [integral_rpow (Or.inl (by norm_num)), bump, indicator_of_mem hx,
        Real.zero_rpow (by norm_num : -(3 / 4 : ℝ) + 1 ≠ 0), sub_zero,
        show (-(3 / 4 : ℝ) + 1) = (-(3 / 4 : ℝ)) + (1 : ℝ) by rfl,
        Real.rpow_add hx.1, Real.rpow_one]
      ring

lemma bump_mass : (∫ t, bump t) = 4 := by
  rw [show (∫ t, bump t) = ∫ t in Ioc (0 : ℝ) 1, bump t by
    unfold bump
    rw [integral_indicator measurableSet_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    exact (indicator_of_mem ht (fun x : ℝ => x ^ (-(3 / 4) : ℝ))).symm]
  rw [← integral_Icc_eq_integral_Ioc]
  rw [bump_tail (by norm_num : (1 : ℝ) ∈ Ioc 0 1)]
  norm_num [bump]

lemma bump_integrable : Integrable bump volume := by
  by_contra h
  have he := integral_undef h
  rw [bump_mass] at he
  norm_num at he

lemma flip_preserving : MeasurePreserving flip volume volume :=
  Measure.measurePreserving_sub_left volume (-10)

lemma mirror_integrable : Integrable mirror volume :=
  flip_preserving.integrable_comp_of_integrable bump_integrable

lemma mirror_mass : (∫ t, mirror t) = 4 := by
  let e : ℝ ≃ᵐ ℝ :=
    { toFun := flip
      invFun := flip
      left_inv := flip_flip
      right_inv := flip_flip
      measurable_toFun := flip_preserving.measurable
      measurable_invFun := flip_preserving.measurable }
  exact (flip_preserving.integral_comp e.measurableEmbedding bump).trans bump_mass

lemma f_integrable : Integrable f volume := bump_integrable.add mirror_integrable

lemma g_integrable : Integrable g volume := bump_integrable.sub mirror_integrable

noncomputable def average (q : ℝ → ℝ) (x r : ℝ) : ℝ :=
  (∫ t in Icc (x - r) x, |q t - q x|) / r

lemma const_integrable (c a b : ℝ) :
    IntegrableOn (fun _ : ℝ => c) (Icc a b) volume :=
  integrableOn_const (hs := by simp [Real.volume_Icc])

lemma diff_integrable {q : ℝ → ℝ} (hq : Integrable q volume) (c a b : ℝ) :
    IntegrableOn (fun t => |q t - c|) (Icc a b) volume :=
  (hq.integrableOn.sub (const_integrable c a b)).abs

lemma const_integral (c a b : ℝ) (hab : a ≤ b) :
    (∫ _ in Icc a b, c) = (b - a) * c := by
  rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]

lemma small_average {x r : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (hr : r ≤ 8) :
    average f x r = average g x r := by
  unfold average
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hmx : mirror x = 0 := mirror_zero (by linarith [hx.1])
  have hmt : mirror t = 0 := mirror_zero (by linarith [hx.1, ht.1])
  simp [f, g, hmx, hmt]

lemma lower_average {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    3 * bump x ≤ average f x x := by
  unfold average
  rw [sub_self]
  apply (le_div_iff₀ hx.1).2
  have he : (∫ t in Icc (0 : ℝ) x, bump t - bump x) = 3 * bump x * x := by
    rw [integral_sub bump_integrable.integrableOn (const_integrable (bump x) 0 x),
      bump_tail hx, const_integral _ _ _ hx.1.le]
    ring
  rw [← he]
  apply integral_mono_ae (bump_integrable.integrableOn.sub (const_integrable (bump x) 0 x))
    (diff_integrable f_integrable (f x) 0 x)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := x))]
    with t ht
  have hmx : mirror x = 0 := mirror_zero (by linarith [hx.1])
  have hmt : mirror t = 0 := mirror_zero (by linarith [ht.1])
  simpa [f, hmx, hmt] using (le_abs_self (bump t - bump x))

lemma large_average {q : ℝ → ℝ} (hq : Integrable q volume)
    (hbound : ∀ t, |q t| ≤ bump t + mirror t) {x r : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) (hqx : q x = bump x) (hr : 8 < r) :
    average q x r ≤ 2 * bump x := by
  have hrp : 0 < r := by linarith
  have hi : Integrable (fun t => bump t + mirror t) volume :=
    bump_integrable.add mirror_integrable
  have he : (∫ t, bump t + mirror t) = 8 := by
    rw [integral_add bump_integrable mirror_integrable, bump_mass, mirror_mass]
    norm_num
  have hc := const_integrable (bump x) (x - r) x
  have hm : (∫ t in Icc (x - r) x, bump t + mirror t) ≤ 8 := by
    rw [← he]
    exact integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun t => add_nonneg (bump_nonneg t) (mirror_nonneg t)) hi
  have hb : (∫ t in Icc (x - r) x, |q t - q x|) ≤
      ∫ t in Icc (x - r) x, (bump t + mirror t) + bump x := by
    apply integral_mono (diff_integrable hq (q x) (x - r) x)
      (hi.integrableOn.add hc)
    intro t
    calc
      |q t - q x| ≤ |q t - 0| + |0 - q x| := abs_sub_le _ _ _
      _ ≤ (bump t + mirror t) + bump x := by
        simpa [hqx, abs_of_nonneg (bump_nonneg x)] using
          add_le_add_right (hbound t) (bump x)
  rw [integral_add hi.integrableOn hc, const_integral _ _ _ (by linarith : x - r ≤ x)] at hb
  unfold average
  apply (div_le_iff₀ hrp).2
  nlinarith [mul_nonneg (sub_nonneg.mpr (bump_ge_one hx)) hrp.le]

lemma f_bound (t : ℝ) : |f t| ≤ bump t + mirror t := by
  rw [f, abs_of_nonneg (add_nonneg (bump_nonneg t) (mirror_nonneg t))]

lemma g_bound (t : ℝ) : |g t| ≤ bump t + mirror t := by
  simpa [g, abs_of_nonneg (bump_nonneg t), abs_of_nonneg (mirror_nonneg t)] using
    (abs_sub_le (bump t) (0 : ℝ) (mirror t))

lemma other_average {x r : ℝ} (hx : x ∉ Ioc (0 : ℝ) 1) :
    average f x r = average g x r := by
  unfold average
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hbx := bump_zero hx
  by_cases hx0 : x ≤ 0
  · have hbt := bump_zero_of_nonpos (ht.2.trans hx0)
    simp only [f, g, hbt, hbx, zero_add, zero_sub]
    rw [show -mirror t - -mirror x = -(mirror t - mirror x) by ring, abs_neg]
  · have hmx : mirror x = 0 := mirror_zero (by linarith)
    by_cases ht0 : t ≤ 0
    · simp [f, g, hbx, hmx, bump_zero_of_nonpos ht0]
    · have hmt : mirror t = 0 := mirror_zero (by linarith)
      simp [f, g, hbx, hmx, hmt]

lemma radius_congr {u v : ℝ → ℝ} (ε : ℝ) (h : ∀ r, 0 ≤ r → u r = v r) :
    admissibleRadius u ε = admissibleRadius v ε := by
  have hs : {d : ℝ | 0 ≤ d ∧ ∀ r ∈ Icc 0 d, u r ≤ ε} =
      {d : ℝ | 0 ≤ d ∧ ∀ r ∈ Icc 0 d, v r ≤ ε} := by
    ext d
    constructor
    · rintro ⟨hd, hdu⟩
      exact ⟨hd, fun r hr => (h r hr.1) ▸ hdu r hr⟩
    · rintro ⟨hd, hdv⟩
      exact ⟨hd, fun r hr => (h r hr.1).symm ▸ hdv r hr⟩
  unfold admissibleRadius
  rw [hs]

lemma left_equal (x ε : ℝ) : leftModulus f x ε = leftModulus g x ε := by
  change admissibleRadius (average f x) ε = admissibleRadius (average g x) ε
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · have hmx : mirror x = 0 := mirror_zero (by linarith [hx.1])
    have hfx : f x = bump x := by simp [f, hmx]
    have hgx : g x = bump x := by simp [g, hmx]
    have hstop : average f x x = average g x x :=
      small_average hx (by linarith [hx.2])
    have hlarge (r : ℝ) (hr : 8 < r) :
        average f x r ≤ average f x x ∧ average g x r ≤ average f x x := by
      have hfa := large_average f_integrable f_bound hx hfx hr
      have hga := large_average g_integrable g_bound hx hgx hr
      have hl := lower_average hx
      have hn := bump_nonneg x
      exact ⟨by linarith, by linarith⟩
    have hs : {d : ℝ | 0 ≤ d ∧ ∀ r ∈ Icc 0 d, average f x r ≤ ε} =
        {d : ℝ | 0 ≤ d ∧ ∀ r ∈ Icc 0 d, average g x r ≤ ε} := by
      ext d
      constructor
      · rintro ⟨hd, hdf⟩
        refine ⟨hd, fun r hr => ?_⟩
        by_cases h : r ≤ 8
        · rw [← small_average hx h]
          exact hdf r hr
        · have hxd : x ∈ Icc 0 d := ⟨hx.1.le, by linarith [hx.2, hr.2]⟩
          exact (hlarge r (lt_of_not_ge h)).2.trans (hdf x hxd)
      · rintro ⟨hd, hdg⟩
        refine ⟨hd, fun r hr => ?_⟩
        by_cases h : r ≤ 8
        · rw [small_average hx h]
          exact hdg r hr
        · have hxd : x ∈ Icc 0 d := ⟨hx.1.le, by linarith [hx.2, hr.2]⟩
          exact (hlarge r (lt_of_not_ge h)).1.trans (hstop.le.trans (hdg x hxd))
    unfold admissibleRadius
    rw [hs]
  · exact radius_congr ε (fun _ _ => other_average hx)

lemma reflect_set_integral (u : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in Icc a b, u (flip t)) = ∫ t in Icc (flip b) (flip a), u t := by
  calc
    (∫ t in Icc a b, u (flip t)) = ∫ t in a..b, u ((-10 : ℝ) - t) := by
      rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
      rfl
    _ = ∫ t in flip b..flip a, u t :=
      intervalIntegral.integral_comp_sub_left u (-10)
    _ = ∫ t in Icc (flip b) (flip a), u t := by
      rw [intervalIntegral.integral_of_le (by unfold flip; linarith : flip b ≤ flip a),
        integral_Icc_eq_integral_Ioc]

lemma reflect_modulus (q : ℝ → ℝ)
    (hq : ∀ t x, |q (flip t) - q (flip x)| = |q t - q x|) (x ε : ℝ) :
    rightModulus q x ε = leftModulus q (flip x) ε := by
  unfold rightModulus leftModulus
  apply radius_congr ε
  intro r hr
  have he := reflect_set_integral (fun t => |q t - q (flip x)|)
    (a := x) (b := x + r) (by linarith)
  have hh : flip (x + r) = flip x - r := by unfold flip; ring
  simpa only [hq, hh] using congrArg (fun z : ℝ => z / r) he

lemma f_flip (t : ℝ) : f (flip t) = f t := by
  simp [f, mirror, flip_flip, add_comm]

lemma g_flip (t : ℝ) : g (flip t) = -g t := by
  simp only [g, mirror, flip_flip]
  ring

lemma right_equal (x ε : ℝ) : rightModulus f x ε = rightModulus g x ε := by
  rw [reflect_modulus f (fun t y => by rw [f_flip, f_flip]),
    reflect_modulus g (fun t y => by
      rw [g_flip, g_flip, show -g t - -g y = -(g t - g y) by ring, abs_neg])]
  exact left_equal (flip x) ε

lemma ae_witness {P : ℝ → Prop} (hP : ∀ᵐ x ∂volume, P x)
    {a b : ℝ} (hab : a < b) : ∃ x ∈ Ioo a b, P x := by
  by_contra hn
  have hs : Ioo a b ⊆ {x | ¬ P x} := fun x hx hp => hn ⟨x, hx, hp⟩
  have he := measure_mono_null hs (ae_iff.mp hP)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at he
  linarith

lemma value_right {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    f x = bump x ∧ g x = bump x ∧ 0 < bump x := by
  have hm : mirror x = 0 := mirror_zero (by linarith [hx.1])
  have hb := bump_ge_one (show x ∈ Ioc (0 : ℝ) 1 from ⟨hx.1, hx.2.le⟩)
  exact ⟨by simp [f, hm], by simp [g, hm], by linarith⟩

lemma value_left {x : ℝ} (hx : x ∈ Ioo (-11 : ℝ) (-10)) :
    f x = mirror x ∧ g x = -mirror x ∧ 0 < mirror x := by
  have hb : bump x = 0 := bump_zero_of_nonpos (by linarith [hx.2])
  have hm : 1 ≤ mirror x := by
    apply bump_ge_one
    unfold flip
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  exact ⟨by simp [f, hb], by simp [g, hb], by linarith⟩

end Mo350728Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350728.main) := by
  open Mo350728Proof in
  intro H
  obtain ⟨c, hc | hc⟩ := H f g f_integrable.locallyIntegrable g_integrable.locallyIntegrable
    (Eventually.of_forall fun x ε _ => ⟨left_equal x ε, right_equal x ε⟩)
  · obtain ⟨x, hx, hxc⟩ := ae_witness hc (show (0 : ℝ) < 1 by norm_num)
    obtain ⟨y, hy, hyc⟩ := ae_witness hc (show (-11 : ℝ) < -10 by norm_num)
    obtain ⟨hxf, hxg, _⟩ := value_right hx
    obtain ⟨hyf, hyg, hyp⟩ := value_left hy
    rw [hxf, hxg] at hxc
    rw [hyf, hyg] at hyc
    linarith
  · obtain ⟨x, hx, hxc⟩ := ae_witness hc (show (0 : ℝ) < 1 by norm_num)
    obtain ⟨y, hy, hyc⟩ := ae_witness hc (show (-11 : ℝ) < -10 by norm_num)
    obtain ⟨hxf, hxg, hxp⟩ := value_right hx
    obtain ⟨hyf, hyg, _⟩ := value_left hy
    rw [hxf, hxg] at hxc
    rw [hyf, hyg] at hyc
    linarith
